import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @0xQueenQ

open Finset ArithmeticFunction
open scoped BigOperators

private theorem cardFactors_product_of_primes {T : Finset ℕ} {primeOf : ℕ → ℕ}
    (h : ∀ p ∈ T, (primeOf p).Prime) :
    cardFactors (∏ p ∈ T, primeOf p) = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hpPrime := h p (Finset.mem_insert_self p T)
    have htPrime q (hq : q ∈ T) := h q (Finset.mem_insert_of_mem hq)
    have hnonzero : (∏ q ∈ T, primeOf q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (htPrime q hq).ne_zero)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      cardFactors_mul hpPrime.ne_zero hnonzero, cardFactors_apply_prime hpPrime, ih htPrime]
    exact Nat.add_comm 1 _

/-- A terminal successor with an odd factor contributes a prime to the fixed odd core. -/
private theorem nonmersenne_terminal_bound (c a u : ℕ) (S : Finset ℕ)
    (hc : c ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (eqn : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => (S.filter (fun r => r ∣ 1 + p)).card = 0 ∧
      ordCompl[2] (1 + p) ≠ 1)).card ≤ cardFactors c := by
  classical
  let T := S.filter (fun p => (S.filter (fun r => r ∣ 1 + p)).card = 0 ∧
    ordCompl[2] (1 + p) ≠ 1)
  let primeOf (p : ℕ) := (ordCompl[2] (1 + p)).minFac
  have pr p (hp : p ∈ T) : (primeOf p).Prime :=
    Nat.minFac_prime (Finset.mem_filter.mp hp).2.2
  have divOdd p : primeOf p ∣ ordCompl[2] (1 + p) := Nat.minFac_dvd _
  have divides p : primeOf p ∣ 1 + p := (divOdd p).trans (Nat.ordCompl_dvd _ _)
  have primeNe2 p : primeOf p ≠ 2 := by
    intro h
    apply Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0)
    exact h ▸ divOdd p
  have notInS p (hp : p ∈ T) : primeOf p ∉ S := by
    intro member
    have hz := (Finset.mem_filter.mp hp).2.1
    have has : primeOf p ∈ S.filter (fun r => r ∣ 1 + p) :=
      Finset.mem_filter.mpr ⟨member, divides p⟩
    have pos := Finset.card_pos.mpr ⟨primeOf p, has⟩
    omega
  let Q := ∏ p ∈ T, primeOf p
  have qDvd : Q ∣ (2^(a+1) * (∏ p ∈ S, p)) * c := by
    have hT : T ⊆ S := Finset.filter_subset _ _
    have h1 : Q ∣ ∏ p ∈ T, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => divides p)
    have h2 : (∏ p ∈ T, (1 + p)) ∣ ∏ p ∈ S, (1 + p) := Finset.prod_dvd_prod_of_subset T S _ hT
    have h3 : Q ∣ u * ∏ p ∈ S, (1 + p) := (h1.trans h2).mul_left u
    rw [eqn] at h3
    convert h3 using 1
    rw [pow_succ]
    ac_rfl
  have cop : Nat.Coprime Q (2^(a+1) * ∏ p ∈ S, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes (pr p hp) Nat.prime_two).mpr (primeNe2 p)).pow_right _
    · apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes (pr p hp) (hS r hr)).mpr
        (fun e => notInS p hp (e ▸ hr))
  obtain ⟨d, hd⟩ := cop.dvd_of_dvd_mul_left qDvd
  have qNonzero : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (pr p hp).ne_zero)
  have hdNonzero : d ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hd
    exact hc hd
  change T.card ≤ cardFactors c
  rw [hd, cardFactors_mul qNonzero hdNonzero, cardFactors_product_of_primes pr]
  exact Nat.le_add_right _ _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc hpowerful a S
  dsimp only
  intro ha hcard hRange hS equation
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  exact nonmersenne_terminal_bound c a _ S hc0 (fun p hp => (hS p hp).1) equation
