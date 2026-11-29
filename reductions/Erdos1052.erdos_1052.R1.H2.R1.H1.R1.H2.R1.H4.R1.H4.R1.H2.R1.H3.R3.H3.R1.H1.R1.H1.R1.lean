import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H1
-- Credit: @0xQueenQ

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1

set_option exponentiation.threshold 40000
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

private theorem primeDivisorFromPeriodicResidue (base p period r e : ℕ) 
    (cycle : base^period % p = 1 % p)
    (atResidue : p ∣ base^r+1)
    (sameResidue : e%period=r) : p ∣ base^e+1 := by
  have periodic : base^period ≡ 1 [MOD p] := cycle
  have reduced : base^e ≡ base^r [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div e period, sameResidue, pow_add, pow_mul]
    simpa using (periodic.pow (e/period)).mul_left (base^r)
  exact ((reduced.add_right 1).dvd_iff (dvd_refl p)).mpr atResidue


/-- Low valuations of the exponent of 257 are eliminated by explicit supplier chains. -/
theorem core257LowValuations (P : Finset ℕ) (e : ℕ)
    (seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (noSquare : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q*q ∣ p+1) :
    e%64 ≠ 32 ∧ e%128 ≠ 64 ∧ e%256 ≠ 128 ∧ e%512 ≠ 256 ∧
      (19 ∉ P → e%1024 ≠ 512) := by
  have fromSeed q k r (hq : q.Prime) (h2 : q ≠ 2) (h257 : q ≠ 257)
      (cycle : 257^k%q = 1%q) (hd : q ∣ 257^r+1) (he : e%k=r) : q ∈ P := by
    apply seed q hq h2 h257
    rw [Nat.add_comm]
    exact primeDivisorFromPeriodicResidue 257 q k r e cycle hd he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have a := fromSeed 80897 64 32 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 97 (by decide) (by decide) (by decide) 80897 a (by decide)
    exact noSquare 7 (by decide) (by decide) (by decide) 97 b (by decide)
  · intro h
    have a := fromSeed 769 128 64 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 5 (by decide) (by decide) (by decide) 769 a (by decide)
    have c := closed 11 (by decide) (by decide) (by decide) 769 a (by decide)
    exact (by decide : (5 : ℕ) ≠ 11) (unique 3 (by decide) (by decide) (by decide) 5 b 11 c (by decide) (by decide))
  · intro h
    have a := fromSeed 7681 256 128 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 23 (by decide) (by decide) (by decide) 7681 a (by decide)
    have c := closed 167 (by decide) (by decide) (by decide) 7681 a (by decide)
    exact (by decide : (23 : ℕ) ≠ 167) (unique 3 (by decide) (by decide) (by decide) 23 b 167 c (by decide) (by decide))
  · intro h
    have a := fromSeed 25601 512 256 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 251 (by decide) (by decide) (by decide) 25601 a (by decide)
    exact noSquare 3 (by decide) (by decide) (by decide) 251 b (by decide)
  · intro h19 h
    have a := fromSeed 40961 1024 512 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 6827 (by norm_num) (by decide) (by decide) 40961 a (by decide)
    have c := closed 569 (by norm_num) (by decide) (by decide) 6827 b (by decide)
    exact h19 (closed 19 (by decide) (by decide) (by decide) 569 c (by decide))


private theorem core257HigherGaps (P : Finset ℕ) (e : ℕ)
    (seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (noSquare : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q*q ∣ p+1) :
    e%4096 ≠ 2048 ∧ e%8192 ≠ 4096 ∧ e%16384 ≠ 8192 ∧ e%32768 ≠ 16384 := by
  have fromSeed q k r (hq : q.Prime) (h2 : q ≠ 2) (h257 : q ≠ 257)
      (cycle : 257^k%q = 1%q) (hd : q ∣ 257^r+1) (he : e%k=r) : q ∈ P := by
    apply seed q hq h2 h257
    rw [Nat.add_comm]
    exact primeDivisorFromPeriodicResidue 257 q k r e cycle hd he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have a := fromSeed 114689 4096 2048 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 5 (by decide) (by decide) (by decide) 114689 a (by decide)
    exact (by decide : (114689 : ℕ) ≠ 5)
      (unique 3 (by decide) (by decide) (by decide) 114689 a 5 b (by decide) (by decide))
  · intro h
    have a := fromSeed 319489 8192 4096 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 5 (by decide) (by decide) (by decide) 319489 a (by decide)
    have c := closed 743 (by norm_num) (by decide) (by decide) 319489 a (by decide)
    exact (by decide : (743 : ℕ) ≠ 5)
      (unique 3 (by decide) (by decide) (by decide) 743 c 5 b (by decide) (by decide))
  · intro h
    have a := fromSeed 124665857 16384 8192 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    exact noSquare 3 (by decide) (by decide) (by decide) 124665857 a (by decide)
  · intro h
    have a := fromSeed 163841 32768 16384 (by norm_num) (by decide) (by decide) (by decide) (by decide) h
    have b := closed 47 (by decide) (by decide) (by decide) 163841 a (by decide)
    exact (by decide : (163841 : ℕ) ≠ 47)
      (unique 3 (by decide) (by decide) (by decide) 163841 a 47 b (by decide) (by decide))

private theorem gapClasses (e : ℕ) (h0 : e%32=0) (g5 : e%64≠32) (g6 : e%128≠64)
    (g7 : e%256≠128) (g8 : e%512≠256) (g9 : e%1024≠512)
    (g11 : e%4096≠2048) (g12 : e%8192≠4096) (g13 : e%16384≠8192)
    (g14 : e%32768≠16384) : e%2048=1024 ∨ e%32768=0 := by
  have h5 : e%64=0 := by omega
  have h6 : e%128=0 := by omega
  have h7 : e%256=0 := by omega
  have h8 : e%512=0 := by omega
  have h9 : e%1024=0 := by omega
  by_cases h10 : e%2048=1024
  · exact Or.inl h10
  right
  have h10' : e%2048=0 := by omega
  have h11 : e%4096=0 := by omega
  have h12 : e%8192=0 := by omega
  have h13 : e%16384=0 := by omega
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) → padicValNat 2 n % 16 = 8 → 24 ≤ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n → 61 ∣ n → padicValNat 2 n % 32 = 8 →
    n.factorization 257 % 2048 = 1024 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) → padicValNat 2 n % 16 = 8 → 24 ≤ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n → 61 ∣ n → padicValNat 2 n % 32 = 8 →
    n.factorization 257 % 32768 = 0 → padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1.H1 := by
  rintro ⟨A, boundTen⟩ ⟨B, boundHigher⟩
  refine ⟨max A B, ?_⟩
  intro n hn hS he ha h24 h3 h5 h7 h13 h19 h31 h61 h32
  obtain ⟨h257, simple⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨by norm_num, h257, hn.2.ne'⟩) (by decide) simple
  have hcore : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨closed, _, unique, _, _, noSquare, seed, _⟩ := facts hP hcore balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  let e := n.factorization 257
  have notCore {q : ℕ} (hq : q ≠ 257) : q ∉ ({257} : Finset ℕ) :=
    fun h => hq (Finset.mem_singleton.mp h)
  have hseed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P :=
    fun q hq h2 hc hd => seed q hq h2 (notCore hc) hd
  have hclosed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P :=
    fun q hq h2 hc => closed q hq h2 (notCore hc)
  have hunique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p=r :=
    fun q hq h2 hc => unique q hq h2 (notCore hc)
  have hsquare : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q*q ∣ p+1 :=
    fun q hq h2 hc => noSquare q hq h2 (notCore hc)
  have h19' : 19 ∉ P := fun h =>
    h19 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  obtain ⟨g5,g6,g7,g8,g9⟩ := core257LowValuations P e hseed hclosed hunique hsquare
  obtain ⟨g11,g12,g13,g14⟩ := core257HigherGaps P e hseed hclosed hunique hsquare
  rcases gapClasses e he g5 g6 g7 g8 (g9 h19') g11 g12 g13 g14 with ten | higher
  · exact (boundTen n hn hS ha h24 h3 h5 h7 h13 h19 h31 h61 h32 ten).trans (Nat.le_max_left _ _)
  · exact (boundHigher n hn hS ha h24 h3 h5 h7 h13 h19 h31 h61 h32 higher).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1
