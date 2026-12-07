/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.NumberTheory.RidoutPadicRoth
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality

/-!
# Compositeness criteria for prime-index Lucas terms

For coprime, nondegenerate Lucas parameters, an admissible prime `p` satisfies `5 ≤ p`
and `gcd(p, PQD) = 1`, where `D = P² - 4Q`. If `Q` is a square and `D > 0`, the term
`|U_p|` is greater than one, composite, and has two distinct prime factors.

For prime `2p + 1` with both Jacobi symbols equal to one, and prime `2p - 1` with the
symbols of `D` and `Q` equal to minus one and one respectively, the module proves divisibility
and positive-discriminant bounds with the stated exceptions. For `D < 0`, the companion
identity `V_n² - D U_n² = 4Q^n` makes `|V_{2k+1}| / Q^k` a close approximation to `√(4Q)`.
Ridout's theorem handles the irrational case; an elementary rational-gap estimate and
exponential growth handle the rational case, including square `Q`. Together they give an
eventual bound along odd indices.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 5.1 (i)–(iii).
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

private theorem dvd_lucasU_of_half_index (L : LucasSequenceParams) (r k : ℕ)
    (hr : r.Prime) (hr2 : r ≠ 2) (hQ : jacobiSym L.q r = 1)
    (hk : 2 * (k : ℤ) = r - jacobiSym (L.p ^ 2 - 4 * L.q) r)
    (hD : jacobiSym (L.p ^ 2 - 4 * L.q) r = 1 ∨
      jacobiSym (L.p ^ 2 - 4 * L.q) r = -1) : r ∣ (lucasU L k).natAbs := by
  have : Fact r.Prime := ⟨hr⟩
  let K := AlgebraicClosure (ZMod r)
  let ι := algebraMap (ZMod r) K
  have hι (z : ℤ) : ι (z : ZMod r) = (z : K) := map_intCast ι z
  have hcard (z : ℤ) : (z : K) ^ r = z := by
    rw [← hι, ← map_pow, ZMod.pow_card]
  have heuler (z : ℤ) : (z : K) ^ (r / 2) = (jacobiSym z r : K) := by
    rw [← hι, ← hι, ← map_pow, ← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym]
  have hQK : (L.q : K) ≠ 0 := by
    intro hz
    have hzero : (L.q : ZMod r) = 0 := ι.injective (by rw [hι, hz, map_zero])
    have := (legendreSym.eq_zero_iff r L.q).mpr hzero
    rw [jacobiSym.legendreSym.to_jacobiSym, hQ] at this
    norm_num at this
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    have hz' : (2 : ZMod r) = 0 := ι.injective (by rw [map_ofNat ι 2, hz, map_zero])
    have hdvd := (ZMod.natCast_eq_zero_iff 2 r).mp hz'
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdvd)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((L.p : K) ^ 2 - 4 * L.q) (by norm_num : 0 < (2 : ℕ))
  have hwcast : w ^ 2 = ((L.p ^ 2 - 4 * L.q : ℤ) : K) := by
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using hw
  let α : K := ((L.p : K) + w) / 2
  let β : K := ((L.p : K) - w) / 2
  have hsum : α + β = L.p := by dsimp [α, β]; field_simp; ring
  have hprod : α * β = L.q := by
    dsimp [α, β]
    field_simp
    linear_combination -hw
  have hα : α ≠ 0 := fun hz => hQK (by rw [← hprod, hz, zero_mul])
  have hodd := hr.odd_of_ne_two hr2
  have hre : r = 2 * (r / 2) + 1 := by have := Nat.odd_iff.mp hodd; omega
  have hwp : w ^ r = (jacobiSym (L.p ^ 2 - 4 * L.q) r : K) * w := by
    calc
      w ^ r = w ^ (2 * (r / 2) + 1) := congrArg (w ^ ·) hre
      _ = _ := by rw [pow_succ, pow_mul, hwcast, heuler]
  have hαr : α ^ r = ((L.p : K) +
      (jacobiSym (L.p ^ 2 - 4 * L.q) r : K) * w) / 2 := by
    dsimp only [α]
    rw [div_pow, add_pow_char, hcard, hwp]
    rw [show (2 : K) ^ r = 2 from by simpa only [Int.cast_ofNat] using hcard 2]
  have hequal : α ^ k = β ^ k := by
    rcases hD with hD | hD
    · rw [hD] at hk hαr
      have hk' : k = r / 2 := by omega
      have hαr' : α ^ r = α := by simpa only [Int.cast_one, one_mul] using hαr
      have hA : α ^ k * α ^ k = 1 := by
        apply mul_left_cancel₀ hα
        rw [mul_one, ← mul_assoc, ← pow_succ', ← pow_add]
        rw [show k + 1 + k = r by omega, hαr']
      have hB : α ^ k * β ^ k = 1 := by
        rw [← mul_pow, hprod, hk', heuler, hQ, Int.cast_one]
      exact mul_left_cancel₀ (pow_ne_zero _ hα) (hA.trans hB.symm)
    · rw [hD] at hk hαr
      have hk' : k = r / 2 + 1 := by omega
      have hαr' : α ^ r = β := by
        simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] using hαr
      have hA : α ^ k * α ^ k = L.q := by
        rw [← pow_add, show k + k = r + 1 by omega, pow_succ, hαr', mul_comm, hprod]
      have hB : α ^ k * β ^ k = L.q := by
        rw [← mul_pow, hprod, hk', pow_succ, heuler, hQ, Int.cast_one, one_mul]
      exact mul_left_cancel₀ (pow_ne_zero _ hα) (hA.trans hB.symm)
  have hne : α ≠ β := by
    intro hab
    have hwzero : w = 0 := by
      have h := congrArg (fun z : K => z * 2) hab
      dsimp only [α, β] at h
      field_simp at h
      apply mul_left_cancel₀ h2
      linear_combination h
    have hzero : ((L.p ^ 2 - 4 * L.q : ℤ) : ZMod r) = 0 :=
      ι.injective (by rw [hι, ← hwcast, hwzero, zero_pow two_ne_zero, map_zero])
    have hsym := (legendreSym.eq_zero_iff r (L.p ^ 2 - 4 * L.q)).mpr hzero
    rw [jacobiSym.legendreSym.to_jacobiSym] at hsym
    rcases hD with hD | hD <;> omega
  have hcast : (lucasU L k : K) = 0 := by
    rw [((lucas_binet_formulas_of_field L α β hsum hprod).1 hne k).1,
      hequal, sub_self, zero_div]
  have hz : (lucasU L k : ZMod r) = 0 := ι.injective (by rw [hι, hcast, map_zero])
  exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

private theorem coprime_lucasU_succ_q (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (n : ℕ) : IsCoprime (lucasU L (n + 1)) L.q := by
  induction n with
  | zero => exact isCoprime_one_left
  | succ n ih =>
    rw [lucasU_add_two, IsCoprime.sub_mul_left_left_iff]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcop).mul_left ih

private theorem square_q_factors (L : LucasSequenceParams) (s : ℤ)
    (hs : 1 ≤ s) (hQ : L.q = s ^ 2) (hP : 2 * s < L.p) (k : ℕ) :
    0 ≤ lucasU L k ∧ lucasU L k + 1 ≤ lucasU L (k + 1) - s * lucasU L k := by
  induction k with
  | zero => simp [lucasU]
  | succ k ih =>
    have hpos : 0 < lucasU L (k + 1) := by
      nlinarith [mul_nonneg (by omega : 0 ≤ s) ih.1]
    refine ⟨hpos.le, ?_⟩
    rw [lucasU_add_two, hQ]
    have hgap : 1 ≤ lucasU L (k + 1) - s * lucasU L k := by omega
    nlinarith [mul_nonneg (by omega : 0 ≤ L.p - 2 * s - 1) hpos.le,
      mul_nonneg (by omega : 0 ≤ s) (by omega :
        0 ≤ lucasU L (k + 1) - s * lucasU L k - 1)]

private theorem square_q_odd_composite (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpD : Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (s : ℤ) (hs : 1 ≤ s) (hQ : L.q = s ^ 2) (hP : 2 * s < L.p) :
    1 < (lucasU L p).natAbs ∧ ¬ (lucasU L p).natAbs.Prime ∧
      2 ≤ (lucasU L p).natAbs.primeFactors.card := by
  have hpodd := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hpodd
  have hk2 : 2 ≤ k := by omega
  let a := lucasU L (k + 1) - s * lucasU L k
  let b := lucasU L (k + 1) + s * lucasU L k
  have hUkpos : 0 < lucasU L k := by
    have h := (square_q_factors L s hs hQ hP (k - 1)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    nlinarith [mul_nonneg (by omega : 0 ≤ s) (square_q_factors L s hs hQ hP (k - 1)).1]
  have ha : 1 < a := by have := (square_q_factors L s hs hQ hP k).2; dsimp [a]; omega
  have hb : 1 < b := by
    have := (square_q_factors L s hs hQ hP k).2
    dsimp [b]
    nlinarith [mul_pos (by omega : 0 < s) hUkpos]
  have hfactor : lucasU L p = a * b := by
    have h := two_mul_lucasU_add L (k + 1) k
    rw [lucasV_eq_two_mul_lucasU_add_one_sub,
      lucasV_eq_two_mul_lucasU_add_one_sub,
      lucasU_add_two, hQ] at h
    have hindex : k + 1 + k = p := by omega
    rw [hindex] at h
    dsimp [a, b]
    nlinarith only [h]
  have han : 1 < a.natAbs := by omega
  have hbn : 1 < b.natAbs := by omega
  have hnonzero : (lucasU L p).natAbs ≠ 0 := by rw [hfactor, Int.natAbs_mul]; positivity
  have hodd : Odd (lucasU L p) :=
    (odd_lucasU_coprime_discr L hcop (by omega) p (by exact ⟨k, hk⟩) hpD
      (fun _ _ => by intro h; have := (Nat.dvd_prime hp).mp h; omega)).1
  obtain ⟨ℓ, hℓ, hℓa⟩ := Nat.exists_prime_and_dvd (by omega : a.natAbs ≠ 1)
  obtain ⟨m, hm, hmb⟩ := Nat.exists_prime_and_dvd (by omega : b.natAbs ≠ 1)
  have hℓU : ℓ ∣ (lucasU L p).natAbs := by
    rw [hfactor, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left hℓa _
  have hmU : m ∣ (lucasU L p).natAbs := by
    rw [hfactor, Int.natAbs_mul]
    exact dvd_mul_of_dvd_right hmb _
  have hne : ℓ ≠ m := by
    intro heq
    have hℓb : ℓ ∣ b.natAbs := heq ▸ hmb
    have hℓ2 : ℓ ≠ 2 := by
      intro heq
      have h₂ : (2 : ℤ) ∣ lucasU L p := by
        have hd : (2 : ℕ) ∣ (lucasU L p).natAbs := heq ▸ hℓU
        exact_mod_cast Int.natCast_dvd.mpr hd
      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h₂)
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have h2 : (2 : ZMod ℓ) ≠ 0 := by
      intro hzero
      exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 ℓ).mp hzero))
    have ha0 : (a : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hℓa)
    have hb0 : (b : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hℓb)
    dsimp [a, b] at ha0 hb0
    push_cast at ha0 hb0
    have hU0 : (lucasU L (k + 1) : ZMod ℓ) = 0 := by
      apply (mul_eq_zero.mp (show (2 : ZMod ℓ) * lucasU L (k + 1) = 0 by
        linear_combination ha0 + hb0)).resolve_left h2
    have hcu0 : (s : ZMod ℓ) * lucasU L k = 0 := by
      linear_combination hU0 - ha0
    have hq0 : (L.q : ZMod ℓ) = 0 := by
      rcases mul_eq_zero.mp hcu0 with hs0 | hu0
      · simp [hQ, hs0]
      · have h := congrArg (fun z : ℤ => (z : ZMod ℓ)) (lucasU_cassini L k)
        push_cast at h
        rw [hU0, hu0, zero_pow two_ne_zero, zero_mul, sub_zero] at h
        exact (pow_eq_zero_iff (by omega : k ≠ 0)).mp h.symm
    have hu : IsUnit (ℓ : ℤ) := (coprime_lucasU_succ_q L hcop k).isUnit_of_dvd'
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hU0)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hq0)
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit hu
  refine ⟨?_, ?_, ?_⟩
  · rw [hfactor, Int.natAbs_mul]
    nlinarith
  · rw [hfactor, Int.natAbs_mul]
    exact Nat.not_prime_mul (by omega) (by omega)
  · have hsub : {ℓ, m} ⊆ (lucasU L p).natAbs.primeFactors := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hℓ, hℓU, hnonzero⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm, hmU, hnonzero⟩
    have hcard := Finset.card_le_card hsub
    simpa only [Finset.card_pair hne] using hcard

private theorem square_q_composite (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpD : Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (hQ : ∃ c : ℤ, L.q = c ^ 2) (hD : 0 < L.p ^ 2 - 4 * L.q) :
    1 < (lucasU L p).natAbs ∧ ¬ (lucasU L p).natAbs.Prime ∧
      2 ≤ (lucasU L p).natAbs.primeFactors.card := by
  obtain ⟨c, hc⟩ := hQ
  let s := |c|
  have hs : 1 ≤ s := by
    have hc0 : c ≠ 0 := fun hz => L.q_ne_zero (by simp [hc, hz])
    exact abs_pos.mpr hc0
  have hq : L.q = s ^ 2 := by dsimp [s]; rwa [sq_abs]
  by_cases hp0 : 0 < L.p
  · have hP : 2 * s < L.p :=
      lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith only [hD, hq])
    exact square_q_odd_composite L hcop p hp hp5 hpD s hs hq hP
  · let M : LucasSequenceParams := ⟨-L.p, L.q, L.q_ne_zero⟩
    have hmP : 2 * s < M.p := by dsimp [M]; nlinarith only [hD, hq, hs, hp0]
    have hmcp : Int.gcd M.p M.q = 1 := by simpa only [M, Int.neg_gcd] using hcop
    have hmD : Int.gcd p (M.p * M.q * (M.p ^ 2 - 4 * M.q)) = 1 := by
      simpa only [M, neg_sq, neg_mul, Int.gcd_neg] using hpD
    have h := square_q_odd_composite M hmcp p hp hp5 hmD s hs hq hmP
    have habs : (lucasU M p).natAbs = (lucasU L p).natAbs := by
      rw [(lucasU_lucasV_neg_p L p).1, Int.natAbs_mul, Int.natAbs_pow]
      simp
    simpa only [habs] using h

private theorem linear_bound_p_ge_two (L : LucasSequenceParams) (hP : 2 ≤ L.p)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (n : ℕ) (hn : 5 ≤ n) :
    2 * (n : ℤ) + 1 < lucasU L n := by
  have hpos := (lucas_abs_strictMono_of_discr_pos L (by omega) hD).2.2.1 (by omega)
  have hu (j : ℕ) : 0 ≤ lucasU L j := by
    by_cases hj : j = 0
    · simp [hj, lucasU]
    · exact (hpos.1 j (by omega)).le
  have hdouble (j : ℕ) : 2 * lucasU L j ≤ lucasU L (j + 1) := by
    induction j with
    | zero => simp [lucasU]
    | succ j ih =>
      rw [lucasU_add_two]
      by_cases hq : L.q ≤ 0
      · nlinarith [mul_nonneg (by omega : 0 ≤ L.p - 2) (hu (j + 1)),
          mul_nonneg (by omega : 0 ≤ -L.q) (hu j)]
      · by_cases hp : 4 ≤ L.p
        · have hv := hpos.2 (j + 1)
          rw [lucasV_eq_two_mul_lucasU_add_one_sub,
            lucasU_add_two] at hv
          nlinarith [mul_nonneg (by omega : 0 ≤ L.p - 4) (hu (j + 1))]
        · have hp3 : L.p = 3 := by nlinarith [sq_nonneg L.p]
          have hq2 : L.q ≤ 2 := by rw [hp3] at hD; omega
          rw [hp3]
          nlinarith [mul_nonneg (by omega : 0 ≤ 2 - L.q) (hu j)]
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := hdouble 1
    have h2 := hdouble 2
    have h3 := hdouble 3
    have h4 := hdouble 4
    simp only [lucasU_one] at h1
    norm_num at h1 h2 h3 h4 ⊢
    omega
  | succ n hn ih =>
    push_cast
    nlinarith only [ih, hdouble n]

private theorem linear_bound_one_q_le_neg_two (L : LucasSequenceParams) (hP : L.p = 1)
    (hQ : L.q ≤ -2) (n : ℕ) (hn : 6 ≤ n) : 2 * (n : ℤ) + 1 < lucasU L n := by
  have hD : 0 < L.p ^ 2 - 4 * L.q := by rw [hP]; omega
  have hu := (lucas_abs_strictMono_of_discr_pos L (by omega) hD).2.2.1 (by omega)
  induction n, hn using Nat.le_induction with
  | base => simp [lucasU, hP]; nlinarith [sq_nonneg (L.q + 2)]
  | succ n hn ih =>
    have hprev := hu.1 (n - 1) (by omega)
    have hrec := lucasU_add_two L (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show n - 1 + 2 = n + 1 by omega, hP,
      one_mul] at hrec
    push_cast
    nlinarith [mul_nonneg (by omega : 0 ≤ -L.q - 2) (by omega : 0 ≤ lucasU L (n - 1))]

private theorem linear_bound_fibonacci (n : ℕ) (hn : 11 ≤ n) :
    2 * n + 1 < Nat.fib n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hprev : 3 ≤ Nat.fib (n - 1) := (Nat.fib_mono (by omega : 4 ≤ n - 1))
    have hrec := Nat.fib_add_two (n := n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show n - 1 + 2 = n + 1 by omega] at hrec
    omega

private theorem linear_bound_pos (L : LucasSequenceParams) (hP : 1 ≤ L.p)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hbad : ¬ (p = 5 ∧ |L.p| = 1 ∧ (L.q = -1 ∨ L.q = -2)) ∧
      ¬ (p = 7 ∧ |L.p| = 1 ∧ L.q = -1)) : 2 * (p : ℤ) + 1 < lucasU L p := by
  by_cases hp2 : 2 ≤ L.p
  · exact linear_bound_p_ge_two L hp2 hD p hp5
  · have hP1 : L.p = 1 := by omega
    have hQ : L.q ≤ -1 := by rw [hP1] at hD; have := L.q_ne_zero; omega
    by_cases hp11 : 11 ≤ p
    · by_cases hQ1 : L.q = -1
      · have hparams : L = fibonacciLucasParams := by cases L; cases hP1; cases hQ1; rfl
        rw [hparams, lucasU_fibonacciLucasParams]
        exact_mod_cast linear_bound_fibonacci p hp11
      · exact linear_bound_one_q_le_neg_two L hP1 (by omega) p (by omega)
    · have hp57 : p = 5 ∨ p = 7 := by interval_cases p <;> norm_num at hp <;> omega
      rcases hp57 with rfl | rfl
      · have hQ3 : L.q ≤ -3 := by
          have h := hbad.1
          simp only [hP1, abs_one, true_and] at h
          omega
        simp [lucasU, hP1]
        nlinarith [sq_nonneg (L.q + 3)]
      · have hQ2 : L.q ≤ -2 := by
          have h := hbad.2
          simp only [hP1, abs_one, true_and] at h
          omega
        exact linear_bound_one_q_le_neg_two L hP1 hQ2 7 (by decide)

private theorem linear_bound (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hbad : ¬ (p = 5 ∧ |L.p| = 1 ∧ (L.q = -1 ∨ L.q = -2)) ∧
      ¬ (p = 7 ∧ |L.p| = 1 ∧ L.q = -1)) : 2 * p + 1 < (lucasU L p).natAbs := by
  by_cases hp0 : 0 < L.p
  · have h := linear_bound_pos L (by omega) hD p hp hp5 hbad
    omega
  · let M : LucasSequenceParams := ⟨-L.p, L.q, L.q_ne_zero⟩
    have hmP : 1 ≤ M.p := by dsimp [M]; omega
    have hmD : 0 < M.p ^ 2 - 4 * M.q := by simpa only [M, neg_sq] using hD
    have hmbad : ¬ (p = 5 ∧ |M.p| = 1 ∧ (M.q = -1 ∨ M.q = -2)) ∧
        ¬ (p = 7 ∧ |M.p| = 1 ∧ M.q = -1) := by simpa only [M, abs_neg] using hbad
    have h := linear_bound_pos M hmP hmD p hp hp5 hmbad
    have habs : (lucasU M p).natAbs = (lucasU L p).natAbs := by
      rw [(lucasU_lucasV_neg_p L p).1, Int.natAbs_mul, Int.natAbs_pow]
      simp
    omega

private theorem plus_criteria (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpD : Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (hr : (2 * p + 1).Prime) (hD : jacobiSym (L.p ^ 2 - 4 * L.q) (2 * p + 1) = 1)
    (hQ : jacobiSym L.q (2 * p + 1) = 1) :
    (2 * p + 1 < (lucasU L p).natAbs → 2 * p + 1 ∣ (lucasU L p).natAbs) ∧
      (0 < L.p ^ 2 - 4 * L.q → ¬ (p = 5 ∧ |L.p| = 1 ∧ L.q = -2) →
        2 * p + 1 < (lucasU L p).natAbs) := by
  constructor
  · intro _
    exact dvd_lucasU_of_half_index L (2 * p + 1) p hr (by omega) hQ
      (by rw [hD]; omega) (Or.inl hD)
  · intro hpos hex
    have hP : L.p ≠ 0 := by intro hz; simp [hz] at hpD; omega
    apply linear_bound L hP hpos p hp hp5
    constructor
    · rintro ⟨rfl, hP, hq | hq⟩
      · norm_num [hq] at hQ
      · exact hex ⟨rfl, hP, hq⟩
    · rintro ⟨rfl, _, _⟩
      norm_num at hr

private theorem minus_criteria (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpD : Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (hr : (2 * p - 1).Prime) (hD : jacobiSym (L.p ^ 2 - 4 * L.q) (2 * p - 1) = -1)
    (hQ : jacobiSym L.q (2 * p - 1) = 1) :
    (2 * p - 1 < (lucasU L p).natAbs → 2 * p - 1 ∣ (lucasU L p).natAbs) ∧
      (0 < L.p ^ 2 - 4 * L.q → ¬ (p = 7 ∧ |L.p| = 1 ∧ L.q = -1) →
        2 * p - 1 < (lucasU L p).natAbs) := by
  constructor
  · intro _
    exact dvd_lucasU_of_half_index L (2 * p - 1) p hr (by omega) hQ
      (by rw [hD]; omega) (Or.inr hD)
  · intro hpos hex
    have hP : L.p ≠ 0 := by intro hz; simp [hz] at hpD; omega
    apply lt_of_le_of_lt (by omega : 2 * p - 1 ≤ 2 * p + 1)
    apply linear_bound L hP hpos p hp hp5
    constructor
    · rintro ⟨rfl, _, _⟩
      norm_num at hr
    · exact hex

private theorem coprime_lucasV_succ_q (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (n : ℕ) : IsCoprime (lucasV L (n + 1)) L.q := by
  induction n with
  | zero => exact Int.isCoprime_iff_gcd_eq_one.mpr hcop
  | succ n ih =>
    change IsCoprime (L.p * lucasV L (n + 1) - L.q * lucasV L n) L.q
    rw [IsCoprime.sub_mul_left_left_iff]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcop).mul_left ih

private theorem complex_lucas_roots (L : LucasSequenceParams) :
    ∃ a b : ℂ, a + b = L.p ∧ a * b = L.q := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((L.p : ℂ) ^ 2 - 4 * L.q) (by norm_num : 0 < (2 : ℕ))
  refine ⟨((L.p : ℂ) + w) / 2, ((L.p : ℂ) - w) / 2, ?_, ?_⟩
  · ring
  · linear_combination -hw / 4

private theorem lucasU_ne_zero_of_nondegenerate (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (n : ℕ) (hn : n ≠ 0) :
    lucasU L n ≠ 0 := by
  obtain ⟨a, b, hab, hprod⟩ := complex_lucas_roots L
  have hq : (L.q : ℂ) ≠ 0 := by exact_mod_cast L.q_ne_zero
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp (hprod.trans_ne hq)).2
  have hne : a ≠ b := by
    intro h
    apply hL.2 a b hab hprod
    rw [h, div_self hb]
    exact IsOfFinOrder.one
  intro hz
  have h := ((lucas_binet_formulas_of_field L a b hab hprod).1 hne n).1
  rw [hz, Int.cast_zero] at h
  have heq : a ^ n = b ^ n :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hne))
  apply hL.2 a b hab hprod
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, by
    rw [div_pow, heq, div_self (pow_ne_zero _ hb)]⟩

private theorem two_le_q_of_discr_neg (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hD : L.p ^ 2 - 4 * L.q < 0) :
    2 ≤ L.q := by
  have hqpos : 0 < L.q := by nlinarith [sq_nonneg L.p]
  by_contra! hq2
  have hq : L.q = 1 := by omega
  have hp : -1 ≤ L.p ∧ L.p ≤ 1 := by rw [hq] at hD; constructor <;> nlinarith
  have hp3 : L.p = -1 ∨ L.p = 0 ∨ L.p = 1 := by omega
  obtain ⟨a, b, hab, hprod⟩ := complex_lucas_roots L
  rw [hq, Int.cast_one] at hprod
  have hb : b ≠ 0 := fun h => by rw [h, mul_zero] at hprod; exact zero_ne_one hprod
  apply hL.2 a b hab (by simpa only [hq, Int.cast_one] using hprod)
  rcases hp3 with hp | hp | hp
  · have hpoly : (a / b) ^ 2 + a / b + 1 = 0 := by
      rw [hp, Int.cast_neg, Int.cast_one] at hab
      field_simp
      linear_combination (a + b - 1) * hab - hprod
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, by
      linear_combination (a / b - 1) * hpoly⟩
  · have hz : a / b = -1 := by
      apply (div_eq_iff hb).mpr
      rw [hp, Int.cast_zero] at hab
      linear_combination hab
    rw [hz]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩
  · have hpoly : (a / b) ^ 2 + a / b + 1 = 0 := by
      rw [hp, Int.cast_one] at hab
      field_simp
      linear_combination (a + b + 1) * hab - hprod
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, by
      linear_combination (a / b - 1) * hpoly⟩

open scoped Classical in
private theorem exists_padic_prime_set (Q : ℕ) (hQ : 2 ≤ Q) :
    ∃ S : Finset Nat.Primes, (∀ ℓ ∈ S, ℓ.1 ∣ Q) ∧
      (∏ ℓ ∈ S, padicNorm ℓ.1 (Q : ℚ)) = (Q : ℚ)⁻¹ := by
  let e : Q.primeFactors ↪ Nat.Primes :=
    ⟨fun t => (⟨t.1, (Nat.mem_primeFactors.mp t.2).1⟩ : Nat.Primes),
    fun a b h => Subtype.ext (congrArg (fun t : Nat.Primes => t.1) h)⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hℓ
    exact (Nat.mem_primeFactors.mp t.2).2.1
  · rw [Finset.prod_map]
    have hnorm (t : Q.primeFactors) : padicNorm t.1 (Q : ℚ) =
        ((t.1 : ℚ) ^ Q.factorization t.1)⁻¹ := by
      rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast (by omega : Q ≠ 0)),
        padicValRat.of_nat, ← Nat.factorization_def Q (Nat.mem_primeFactors.mp t.2).1,
        zpow_neg, zpow_natCast]
    change (∏ t : Q.primeFactors, padicNorm t.1 (Q : ℚ)) = (Q : ℚ)⁻¹
    simp_rw [hnorm]
    rw [Finset.prod_inv_distrib]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_coe_pow_factorization (by omega : Q ≠ 0)).symm

private theorem eventual_pow_dominates (Q : ℕ) (hQ : 2 ≤ Q) (B : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B * (4 * (k : ℝ) + 3) ^ 4 < (Q : ℝ) ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ => max B 0 * 7 ^ 4 *
      ((k : ℝ) ^ 4 / (Q : ℝ) ^ k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt 4
      (show 1 < (Q : ℝ) by exact_mod_cast hQ)).const_mul (max B 0 * 7 ^ 4)
  have hevent := hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨max K 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hpow := hK k (by omega)
  have hQ0 : 0 < (Q : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < Q)) _
  have hbound : max B 0 * 7 ^ 4 * (k : ℝ) ^ 4 < (Q : ℝ) ^ k := by
    rw [← mul_div_assoc] at hpow
    simpa only [one_mul] using (div_lt_iff₀ hQ0).mp hpow
  calc
    B * (4 * (k : ℝ) + 3) ^ 4 ≤ max B 0 * (7 * (k : ℝ)) ^ 4 :=
      mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity) (le_max_right _ _)
    _ < (Q : ℝ) ^ k := by simpa only [mul_pow, mul_assoc] using hbound

private theorem lucas_approx_num_den (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (Q : ℕ) (hQ : 2 ≤ Q) (hQeq : (Q : ℤ) = L.q) (k : ℕ) :
    (((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k).num =
        ((lucasV L (2 * k + 1)).natAbs : ℤ) ∧
      (((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k).den = Q ^ k := by
  have hc : Nat.Coprime (lucasV L (2 * k + 1)).natAbs Q := by
    have h := Int.isCoprime_iff_gcd_eq_one.mp (coprime_lucasV_succ_q L hcop (2 * k))
    rw [Int.gcd_eq_natAbs_gcd_natAbs, ← hQeq, Int.natAbs_natCast] at h
    exact h
  have hb : 0 < (Q ^ k : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < Q) k
  have hc' : Nat.Coprime (((lucasV L (2 * k + 1)).natAbs : ℤ).natAbs)
      ((Q ^ k : ℤ).natAbs) := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hc.pow_right k
  constructor
  · simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using Rat.num_div_eq_of_coprime hb hc'
  · exact_mod_cast (show
      (((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k).den = (Q ^ k : ℤ) from by
        simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using
          Rat.den_div_eq_of_coprime hb hc')

private theorem lucas_approx_real (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hD : L.p ^ 2 - 4 * L.q < 0)
    (Q : ℕ) (hQ : 2 ≤ Q) (hQeq : (Q : ℤ) = L.q) (k : ℕ)
    (hsmall : (lucasU L (2 * k + 1)).natAbs ≤ 4 * k + 3) :
    let ξ := Real.sqrt (4 * (Q : ℝ))
    let q := (Q : ℝ) ^ k
    let r := ((lucasV L (2 * k + 1)).natAbs : ℝ) / q
    1 ≤ ξ ∧ 0 ≤ r ∧ r ≤ ξ ∧ ξ ≠ r ∧
      (ξ - r) * q ^ 2 ≤ (4 * L.q - L.p ^ 2 : ℤ) * (4 * (k : ℝ) + 3) ^ 2 ∧
      ((max (lucasV L (2 * k + 1)).natAbs (Q ^ k) : ℕ) : ℝ) ≤ (ξ + 1) * q := by
  dsimp only
  let ξ := Real.sqrt (4 * (Q : ℝ))
  let q := (Q : ℝ) ^ k
  let v := ((lucasV L (2 * k + 1)).natAbs : ℝ)
  let u := ((lucasU L (2 * k + 1)).natAbs : ℝ)
  let d := ((4 * L.q - L.p ^ 2 : ℤ) : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < 4 * L.q - L.p ^ 2)
  have hq : 0 < q := pow_pos (by exact_mod_cast (by omega : 0 < Q)) k
  have hξsq : ξ ^ 2 = 4 * Q := Real.sq_sqrt (by positivity)
  have hξ : 1 ≤ ξ := by
    dsimp [ξ]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by exact_mod_cast (by omega : 1 ≤ 4 * Q))
  have hidentity : v ^ 2 + d * u ^ 2 = ξ ^ 2 * q ^ 2 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (lucasV_sq_eq L (2 * k + 1))
    push_cast at h
    have hQreal : (L.q : ℝ) = Q := by exact_mod_cast hQeq.symm
    rw [hQreal, show (Q : ℝ) ^ (2 * k + 1) = (Q : ℝ) * ((Q : ℝ) ^ k) ^ 2 by
      rw [show 2 * k + 1 = k * 2 + 1 by omega, pow_succ, pow_mul]; ring] at h
    dsimp [v, u, d, q]
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs, hξsq]
    push_cast
    rw [hQreal]
    nlinarith only [h]
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 < u := by
    dsimp [u]
    exact_mod_cast (Int.natAbs_pos.mpr
      (lucasU_ne_zero_of_nondegenerate L hL (2 * k + 1) (by omega)))
  have hle : v ≤ ξ * q := by
    nlinarith [mul_nonneg hd.le (sq_nonneg u), mul_nonneg (by linarith : 0 ≤ ξ) hq.le]
  have hne : ξ ≠ v / q := by
    intro heq
    have hveq : v = ξ * q := (div_eq_iff hq.ne').mp heq.symm
    nlinarith [sq_pos_of_pos hu]
  have hsmallR : u ≤ 4 * (k : ℝ) + 3 := by dsimp [u]; exact_mod_cast hsmall
  have hbound : (ξ - v / q) * q ^ 2 ≤ d * (4 * (k : ℝ) + 3) ^ 2 := by
    have hgap : 0 ≤ ξ - v / q := sub_nonneg.mpr ((div_le_iff₀ hq).mpr hle)
    have hprod : (ξ - v / q) * (ξ + v / q) * q ^ 2 = d * u ^ 2 := by
      field_simp
      nlinarith only [hidentity]
    have hfactor : 1 ≤ ξ + v / q := by have := div_nonneg hv hq.le; linarith
    have hsq : u ^ 2 ≤ (4 * (k : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ hu.le hsmallR 2
    calc
      (ξ - v / q) * q ^ 2 ≤ (ξ - v / q) * q ^ 2 * (ξ + v / q) :=
        le_mul_of_one_le_right (mul_nonneg hgap (sq_nonneg q)) hfactor
      _ = d * u ^ 2 := by nlinarith only [hprod]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hd.le
  refine ⟨hξ, div_nonneg hv hq.le, (div_le_iff₀ hq).mpr hle, hne, hbound, ?_⟩
  rw [Nat.cast_max]
  apply max_le
  · change v ≤ (ξ + 1) * q
    nlinarith only [hle, hq]
  · rw [Nat.cast_pow]
    change q ≤ (ξ + 1) * q
    nlinarith only [hξ, hq]

private theorem approximation_padic_product (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (Q : ℕ) (hQ : 2 ≤ Q) (hQeq : (Q : ℤ) = L.q)
    (S : Finset Nat.Primes) (hS : ∀ ℓ ∈ S, ℓ.1 ∣ Q)
    (hSnorm : (∏ ℓ ∈ S, padicNorm ℓ.1 (Q : ℚ)) = (Q : ℚ)⁻¹) (k : ℕ) :
    let r := ((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k
    (∏ ℓ ∈ S, padicNorm ℓ.1 (r.num : ℚ) * padicNorm ℓ.1 (r.den : ℚ)) =
      ((Q : ℚ) ^ k)⁻¹ := by
  dsimp only
  obtain ⟨hnum, hden⟩ := lucas_approx_num_den L hcop Q hQ hQeq k
  have hnorm (ℓ : Nat.Primes) (hℓ : ℓ ∈ S) :
      padicNorm ℓ.1
          ((((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k).num : ℚ) = 1 := by
    have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
    rw [hnum, Int.cast_natCast]
    apply (padicNorm.nat_eq_one_iff _).mpr
    intro hdvd
    have hdq : (ℓ.1 : ℤ) ∣ L.q := by
      rw [← hQeq]
      exact Int.natCast_dvd_natCast.mpr (hS ℓ hℓ)
    have hu := (coprime_lucasV_succ_q L hcop (2 * k)).isUnit_of_dvd'
      (Int.natCast_dvd.mpr hdvd) hdq
    exact (Nat.prime_iff_prime_int.mp ℓ.2).not_isUnit hu
  calc
    _ = ∏ ℓ ∈ S, padicNorm ℓ.1 (Q : ℚ) ^ k := by
      apply Finset.prod_congr rfl
      intro ℓ hℓ
      have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
      rw [hnorm ℓ hℓ, one_mul, hden, Nat.cast_pow]
      exact IsAbsoluteValue.abv_pow (padicNorm ℓ.1) (Q : ℚ) k
    _ = ((Q : ℚ) ^ k)⁻¹ := by rw [Finset.prod_pow, hSnorm, inv_pow]

private theorem rpow_five_halves_bound (H C q : ℝ) (hH : 0 ≤ H) (hC : 1 ≤ C)
    (hq : 0 < q) (hbound : H ≤ C * q) :
    H ^ (2 + (1 / 2 : ℝ)) ≤ C ^ 3 * q ^ 2 * Real.sqrt q := by
  calc
    H ^ (2 + (1 / 2 : ℝ)) ≤ (C * q) ^ (2 + (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow hH hbound (by norm_num)
    _ = C ^ (2 + (1 / 2 : ℝ)) * (q ^ 2 * Real.sqrt q) := by
      rw [Real.mul_rpow (by linarith : 0 ≤ C) hq.le, Real.rpow_add hq,
        Real.rpow_ofNat, Real.sqrt_eq_rpow]
    _ ≤ C ^ 3 * q ^ 2 * Real.sqrt q := by
      have hpow : C ^ (2 + (1 / 2 : ℝ)) ≤ C ^ 3 := by
        simpa only [Real.rpow_ofNat] using
          Real.rpow_le_rpow_of_exponent_le hC (by norm_num : (2 + (1 / 2 : ℝ)) ≤ 3)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (sq_nonneg q) (Real.sqrt_nonneg q))

private theorem approximation_in_ridout_set (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1)
    (hD : L.p ^ 2 - 4 * L.q < 0) (Q : ℕ) (hQ : 2 ≤ Q) (hQeq : (Q : ℤ) = L.q)
    (S : Finset Nat.Primes) (hS : ∀ ℓ ∈ S, ℓ.1 ∣ Q)
    (hSnorm : (∏ ℓ ∈ S, padicNorm ℓ.1 (Q : ℚ)) = (Q : ℚ)⁻¹) (k : ℕ)
    (hsmall : (lucasU L (2 * k + 1)).natAbs ≤ 4 * k + 3)
    (hgrowth :
      (((4 * L.q - L.p ^ 2 : ℤ) : ℝ) * (Real.sqrt (4 * (Q : ℝ)) + 1) ^ 3) ^ 2 *
        (4 * (k : ℝ) + 3) ^ 4 < (Q : ℝ) ^ k) :
    let r := ((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k
    ((∏ ℓ ∈ S, padicNorm ℓ.1 (r.num : ℚ) * padicNorm ℓ.1 (r.den : ℚ) : ℚ) : ℝ) *
        |Real.sqrt (4 * (Q : ℝ)) - (r : ℝ)| <
      (((max r.num.natAbs r.den : ℕ) : ℝ) ^ (2 + (1 / 2 : ℝ)))⁻¹ := by
  let r := ((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k
  let ξ := Real.sqrt (4 * (Q : ℝ))
  let q := (Q : ℝ) ^ k
  let d := ((4 * L.q - L.p ^ 2 : ℤ) : ℝ)
  let C := ξ + 1
  let H := ((max r.num.natAbs r.den : ℕ) : ℝ)
  let T := 4 * (k : ℝ) + 3
  have hrcast : (r : ℝ) = ((lucasV L (2 * k + 1)).natAbs : ℝ) / q := by simp [r, q]
  obtain ⟨hξ, hr0, hrle, hrne, herror, hheight⟩ :=
    lucas_approx_real L hL hD Q hQ hQeq k hsmall
  rw [← hrcast] at hr0 hrle hrne herror
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hξ]
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < 4 * L.q - L.p ^ 2)
  have hq : 0 < q := pow_pos (by exact_mod_cast (by omega : 0 < Q)) k
  have hH : 0 < H := by
    dsimp [H]
    exact_mod_cast (lt_of_lt_of_le r.pos (le_max_right r.num.natAbs r.den))
  have hheight' : H ≤ C * q := by
    obtain ⟨hnum, hden⟩ := lucas_approx_num_den L hcop Q hQ hQeq k
    simpa only [H, r, hnum, hden, Int.natAbs_natCast] using hheight
  have hhpow := rpow_five_halves_bound H C q hH.le hC hq hheight'
  have herror0 : 0 ≤ ξ - (r : ℝ) := sub_nonneg.mpr hrle
  have hevent : (d * C ^ 3 * T ^ 2) ^ 2 < q := by
    dsimp [d, C, T, ξ, q]
    nlinarith only [hgrowth]
  have hsqrt : d * C ^ 3 * T ^ 2 < Real.sqrt q := by
    nlinarith only [hevent, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
  have hsqpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have herr : (ξ - (r : ℝ)) / q ≤ d * T ^ 2 / q ^ 3 := by
    calc
      (ξ - (r : ℝ)) / q ≤ (d * T ^ 2 / q ^ 2) / q :=
        div_le_div_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos hq)).mpr herror) hq.le
      _ = d * T ^ 2 / q ^ 3 := by ring
  have heq : (d * T ^ 2 / q ^ 3) * (C ^ 3 * q ^ 2 * Real.sqrt q) =
      d * C ^ 3 * T ^ 2 / Real.sqrt q := by
    field_simp
    nlinarith only [Real.sq_sqrt hq.le]
  have hmul : ((ξ - (r : ℝ)) / q) * H ^ (2 + (1 / 2 : ℝ)) < 1 := by
    calc
      _ ≤ (d * T ^ 2 / q ^ 3) * (C ^ 3 * q ^ 2 * Real.sqrt q) :=
        mul_le_mul herr hhpow (Real.rpow_nonneg hH.le _) (by positivity)
      _ = d * C ^ 3 * T ^ 2 / Real.sqrt q := heq
      _ < 1 := (div_lt_iff₀ hsqpos).mpr (by simpa only [one_mul] using hsqrt)
  have hweight :
      ((∏ ℓ ∈ S, padicNorm ℓ.1 (r.num : ℚ) * padicNorm ℓ.1 (r.den : ℚ) : ℚ) : ℝ) = q⁻¹ := by
    rw [approximation_padic_product L hcop Q hQ hQeq S hS hSnorm k]
    simp only [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, q]
  change _ * |ξ - (r : ℝ)| < (H ^ (2 + (1 / 2 : ℝ)))⁻¹
  rw [hweight, abs_of_nonneg herror0]
  have hp : 0 < H ^ (2 + (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH _
  have hmul' : q⁻¹ * (ξ - (r : ℝ)) * H ^ (2 + (1 / 2 : ℝ)) < 1 := by
    simpa only [div_eq_mul_inv, mul_comm q⁻¹] using hmul
  nlinarith only [hmul', inv_mul_cancel₀ hp.ne', hp]

private theorem rational_gap (s r : ℚ) (hne : s ≠ r) :
    1 ≤ |(s : ℝ) - (r : ℝ)| * s.den * r.den := by
  let z := s.num * r.den - r.num * s.den
  have hz : z ≠ 0 := fun h => hne (Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h))
  have hzabs : 1 ≤ |z| := by have := abs_pos.mpr hz; omega
  have hs : 0 < (s.den : ℝ) := by exact_mod_cast s.pos
  have hr : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have heq : (s : ℝ) - (r : ℝ) = (z : ℝ) / ((s.den : ℝ) * r.den) := by
    rw [Rat.cast_def, Rat.cast_def]
    dsimp [z]
    push_cast
    field_simp
  calc
    1 ≤ |(z : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hzabs
    _ = |(s : ℝ) - (r : ℝ)| * s.den * r.den := by
      rw [heq, abs_div, abs_of_pos (mul_pos hs hr)]
      field_simp

open scoped Classical in
private theorem eventual_odd_linear_bound (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1)
    (hD : L.p ^ 2 - 4 * L.q < 0) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 4 * k + 3 < (lucasU L (2 * k + 1)).natAbs := by
  let Q := L.q.natAbs
  have hq2 := two_le_q_of_discr_neg L hL hD
  have hQeq : (Q : ℤ) = L.q := by dsimp [Q]; rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hQ : 2 ≤ Q := by omega
  let ξ := Real.sqrt (4 * (Q : ℝ))
  let d := ((4 * L.q - L.p ^ 2 : ℤ) : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < 4 * L.q - L.p ^ 2)
  have hξalg : IsAlgebraic ℚ ξ := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show ξ ^ 2 = (4 * Q : ℕ) from by
      dsimp [ξ]
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact Real.sq_sqrt (by positivity)]
    exact isAlgebraic_natCast (4 * Q)
  by_cases hi : Irrational ξ
  · obtain ⟨S, hS, hSnorm⟩ := exists_padic_prime_set Q hQ
    let F : Set ℚ := {r |
      ((∏ ℓ ∈ S, padicNorm ℓ.1 (r.num : ℚ) * padicNorm ℓ.1 (r.den : ℚ) : ℚ) : ℝ) *
          |ξ - (r : ℝ)| < (((max r.num.natAbs r.den : ℕ) : ℝ) ^ (2 + (1 / 2 : ℝ)))⁻¹}
    have hfin : F.Finite := ridout_padic_roth ξ hξalg hi (1 / 2) (by norm_num) S
    let N := hfin.toFinset.sup Rat.den
    obtain ⟨K, hK⟩ := eventual_pow_dominates Q hQ ((d * (ξ + 1) ^ 3) ^ 2)
    refine ⟨max K (N + 1), fun k hk => ?_⟩
    by_contra! hsmall
    let r := ((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k
    have hr : r ∈ F := approximation_in_ridout_set L hL hcop hD Q hQ hQeq S hS hSnorm k
      hsmall (hK k (by omega))
    have hden : r.den = Q ^ k := (lucas_approx_num_den L hcop Q hQ hQeq k).2
    have hle : r.den ≤ N := Finset.le_sup (f := Rat.den) (hfin.mem_toFinset.mpr hr)
    have hklt : k < Q ^ k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hQ k)
    omega
  · obtain ⟨s, hs⟩ : ∃ s : ℚ, (s : ℝ) = ξ := by
      simpa only [Irrational, not_not, Set.mem_range] using hi
    obtain ⟨K, hK⟩ := eventual_pow_dominates Q hQ (d * s.den)
    refine ⟨K, fun k hk => ?_⟩
    by_contra! hsmall
    let r := ((lucasV L (2 * k + 1)).natAbs : ℚ) / (Q : ℚ) ^ k
    let q := (Q : ℝ) ^ k
    let T := 4 * (k : ℝ) + 3
    have hq : 0 < q := pow_pos (by exact_mod_cast (by omega : 0 < Q)) k
    have hrcast : (r : ℝ) = ((lucasV L (2 * k + 1)).natAbs : ℝ) / q := by simp [r, q]
    obtain ⟨_, _, hrle, hrne, herror, _⟩ := lucas_approx_real L hL hD Q hQ hQeq k hsmall
    rw [← hrcast] at hrle hrne herror
    have hne : s ≠ r := by intro h; apply hrne; change ξ = (r : ℝ); rw [← hs, h]
    have hgap := rational_gap s r hne
    have hden : r.den = Q ^ k := (lucas_approx_num_den L hcop Q hQ hQeq k).2
    rw [hs, hden, Nat.cast_pow, abs_of_nonneg (sub_nonneg.mpr hrle)] at hgap
    have hgapq : q ≤ (ξ - (r : ℝ)) * s.den * q ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hgap hq.le]
    have herrorq : (ξ - (r : ℝ)) * s.den * q ^ 2 ≤ d * T ^ 2 * s.den := by
      nlinarith only [mul_le_mul_of_nonneg_right herror
        (show 0 ≤ (s.den : ℝ) by positivity)]
    have hT : 1 ≤ T := by
      have hk0 : 0 ≤ (k : ℝ) := by positivity
      dsimp [T]
      linarith
    have hTpow : T ^ 2 ≤ T ^ 4 := by nlinarith [sq_nonneg (T ^ 2 - 1)]
    have hfinal := hK k hk
    have hmul := mul_le_mul_of_nonneg_left hTpow
      (show 0 ≤ d * (s.den : ℝ) by positivity)
    nlinarith only [hgapq, herrorq, hfinal, hmul]

private theorem eventual_prime_linear_bound (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1)
    (hD : L.p ^ 2 - 4 * L.q < 0) :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime → C ≤ p → 2 * p + 1 < (lucasU L p).natAbs := by
  obtain ⟨K, hK⟩ := eventual_odd_linear_bound L hL hcop hD
  refine ⟨2 * K + 5, fun p hp hge => ?_⟩
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have h := hK k (by omega)
  rw [hk]
  omega

/-- **Compositeness criteria for $|U_p|$.** Let $P$ and $Q$ be coprime integers such that the
Lucas pair $(P, Q)$ is nondegenerate, let $U_n$ be the Lucas sequence $U(P, Q)$, let
$D = P^2 - 4Q$, and write $\left(\frac{a}{b}\right)$ for the Jacobi symbol. Call a prime $p$
admissible if $p \ge 5$ and $\gcd(p, PQD) = 1$. Then the following hold.

First, if $Q$ is the square of an integer and $D > 0$, then for every admissible prime $p$, $|U_p|$
is greater than $1$, is not prime, and has at least two distinct prime factors.

Second, let $p$ be an admissible prime such that $2p + 1$ is prime and
$\left(\frac{D}{2p+1}\right) = \left(\frac{Q}{2p+1}\right) = 1$. Then $2p + 1 \mid |U_p|$ if
$|U_p| > 2p + 1$; and if $D > 0$, then $|U_p| > 2p + 1$ unless $p = 5$, $|P| = 1$ and $Q = -2$.

Third, if $D < 0$, there is a constant $C$ such that $|U_p| > 2p + 1$ for every prime $p \ge C$.

Fourth, let $p$ be an admissible prime such that $2p - 1$ is prime,
$\left(\frac{D}{2p-1}\right) = -1$ and $\left(\frac{Q}{2p-1}\right) = 1$. Then $2p - 1 \mid |U_p|$
if $|U_p| > 2p - 1$; and if $D > 0$, then $|U_p| > 2p - 1$ unless $p = 7$, $|P| = 1$ and $Q = -1$.

The source states the bound for $D < 0$ in both parts (ii) and (iii) of Theorem 5.1, as printed
with $2p + 1$ in each; the third claim above is that bound.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 5.1 (i)–(iii) (`integers-2025-A107-thm-5-1`). -/
public theorem natAbs_lucasU_prime_composite_criteria
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1) :
    (∀ p : ℕ, p.Prime → 5 ≤ p → Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 →
      (∃ c : ℤ, L.q = c ^ 2) → 0 < L.p ^ 2 - 4 * L.q →
        1 < (lucasU L p).natAbs ∧ ¬ (lucasU L p).natAbs.Prime ∧
          2 ≤ (lucasU L p).natAbs.primeFactors.card) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 →
      (2 * p + 1).Prime → jacobiSym (L.p ^ 2 - 4 * L.q) (2 * p + 1) = 1 →
        jacobiSym L.q (2 * p + 1) = 1 →
          (2 * p + 1 < (lucasU L p).natAbs → 2 * p + 1 ∣ (lucasU L p).natAbs) ∧
          (0 < L.p ^ 2 - 4 * L.q → ¬ (p = 5 ∧ |L.p| = 1 ∧ L.q = -2) →
            2 * p + 1 < (lucasU L p).natAbs)) ∧
    (L.p ^ 2 - 4 * L.q < 0 → ∃ C : ℕ, ∀ p : ℕ, p.Prime → C ≤ p →
      2 * p + 1 < (lucasU L p).natAbs) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 →
      (2 * p - 1).Prime → jacobiSym (L.p ^ 2 - 4 * L.q) (2 * p - 1) = -1 →
        jacobiSym L.q (2 * p - 1) = 1 →
          (2 * p - 1 < (lucasU L p).natAbs → 2 * p - 1 ∣ (lucasU L p).natAbs) ∧
          (0 < L.p ^ 2 - 4 * L.q → ¬ (p = 7 ∧ |L.p| = 1 ∧ L.q = -1) →
            2 * p - 1 < (lucasU L p).natAbs)) := by
  exact ⟨square_q_composite L hcop, plus_criteria L,
    eventual_prime_linear_bound L hL hcop, minus_criteria L⟩

end

end MetaMathlibExt
