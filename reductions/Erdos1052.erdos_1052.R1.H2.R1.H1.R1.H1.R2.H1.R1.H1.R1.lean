import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1
-- Credit: @0xQueenQ

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
private theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)


def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 2 % 4 ≠ 2 → n.factorization 3 % 4 = 0 →
    5 ∣ n ∨ 7 ∣ n

def H2 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 2 % 4 ≠ 2 → n.factorization 3 % 2 = 1 →
    n.factorization 3 % 6 ≠ 3 → 5 ∣ n ∨ 7 ∣ n

private theorem periodicSeed (b q k r e : ℕ) (cycle : b^k % q = 1 % q)
    (hr : q ∣ b^r+1) (he : e%k=r) : q ∣ b^e+1 := by
  have periodic : b^k ≡ 1 [MOD q] := cycle
  have reduced : b^e ≡ b^r [MOD q] := by
    conv_lhs => rw [← Nat.mod_add_div e k, he, pow_add, pow_mul]
    simpa using (periodic.pow (e/k)).mul_left (b^r)
  exact ((reduced.add_right 1).dvd_iff (dvd_refl q)).mpr hr

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro evenBranch oddBranch n hn hS
  obtain ⟨h3, simple⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨by decide, h3, hn.2.ne'⟩) (by decide) simple
  have hcore : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, binary, _, _, _, _, repeated, _⟩ := facts hP hcore balance
  by_cases ha : n.factorization 2 % 4 = 2
  · exact Or.inl (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (binary 5 (by decide) (by decide) (by decide)
        (periodicSeed 2 5 4 2 _ (by decide) (by decide) ha))).1))
  by_cases hb : n.factorization 3 % 4 = 2
  · exact Or.inl (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (repeated 5 (by decide) (by decide) (by decide)
        (by simpa only [Nat.add_comm] using periodicSeed 3 5 4 2 _ (by decide) (by decide) hb))).1))
  by_cases hc : n.factorization 3 % 6 = 3
  · exact Or.inr (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (repeated 7 (by decide) (by decide) (by decide)
        (by simpa only [Nat.add_comm] using periodicSeed 3 7 6 3 _ (by decide) (by decide) hc))).1))
  by_cases h : n.factorization 3 % 4 = 0
  · exact evenBranch n hn hS ha h
  exact oddBranch n hn hS ha (by omega) hc

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1
