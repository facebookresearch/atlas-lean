/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint

set_option autoImplicit false

/-!
# FastTwoSum error-free transformation

Dekker's FastTwoSum computes, from floating-point numbers `a` and `b` with
`|b| ≤ |a|`, a pair `(s, e)` of floating-point numbers with `s + e = a + b`
exactly, using three rounded operations: `s = fl(a + b)`, `b' = fl(s - a)`
and `e = fl(b - b')`. The model is the binary value model of
`CSLibExt/Algorithms/Lean/Numerical/FloatingPoint.lean`: unbounded
exponents and rounding to nearest with ties to even, so neither overflow
nor underflow occurs. See T. Ogita, S. M. Rump and S. Oishi, *Accurate
Sum and Dot Product*, SIAM J. Sci. Comput. 26(6), 2005, Algorithm 1.1,
which credits Dekker (1971).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.FloatingPoint

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorRing K]
variable {p : ℕ}

/-- Dekker's FastTwoSum: three roundings returning `(s, e)`. -/
def fastTwoSum (p : ℕ) (a b : K) : K × K :=
  let s := fl p (a + b)
  let bp := fl p (s - a)
  (s, fl p (b - bp))

omit [IsStrictOrderedRing K] in
/-- First component of `fastTwoSum` is the rounded sum. -/
theorem fastTwoSum_fst (p : ℕ) (a b : K) :
    (fastTwoSum p a b).1 = fl p (a + b) := rfl

/-- For `p ≥ 1`, the first component of `fastTwoSum` is a `p`-bit float. -/
theorem isFloat_fastTwoSum_fst (hp : 1 ≤ p) {a b : K} :
    IsFloat p (fastTwoSum p a b).1 := by
  rw [fastTwoSum_fst]
  exact isFloat_fl hp _

/-- For `p ≥ 1`, the second component of `fastTwoSum` is a `p`-bit float. -/
theorem isFloat_fastTwoSum_snd (hp : 1 ≤ p) {a b : K} :
    IsFloat p (fastTwoSum p a b).2 := by
  unfold fastTwoSum
  simp only
  exact isFloat_fl hp _

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
/-- Negation preserves floats. -/
private theorem isFloat_neg' {p : ℕ} {x : K}
    (hx : IsFloat (K := K) p x) : IsFloat (K := K) p (-x) := by
  obtain ⟨m, e, hm, hx⟩ := hx
  refine ⟨-m, e, ?_, ?_⟩
  · rwa [abs_neg]
  · rw [Int.cast_neg, hx, neg_mul]

omit [IsStrictOrderedRing K] in
/-- Doubling preserves floats. -/
private theorem isFloat_mul_two' {p : ℕ} {x : K}
    (hx : IsFloat (K := K) p x) : IsFloat (K := K) p (2 * x) := by
  obtain ⟨m, e, hm, hx⟩ := hx
  refine ⟨m, e + 1, hm, ?_⟩
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h2 : (2 : K) * (2 : K) ^ (e : ℤ) = (2 : K) ^ (e + 1) := by
    rw [zpow_add_one₀ h2ne e]
    ring
  rw [hx, ← h2]
  ring

omit [IsStrictOrderedRing K] in
/-- Halving preserves floats. -/
private theorem isFloat_div_two' {p : ℕ} {x : K}
    (hx : IsFloat (K := K) p x) : IsFloat (K := K) p (x / 2) := by
  obtain ⟨m, e, hm, hx⟩ := hx
  refine ⟨m, e - 1, hm, ?_⟩
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h2 : (2 : K) ^ (e : ℤ) / 2 = (2 : K) ^ (e - 1) := by
    rw [div_eq_mul_inv, zpow_sub_one₀ h2ne e]
  rw [hx, mul_div_assoc, h2]

/-- Rounding stays within float brackets. -/
private theorem fl_bracket' {p : ℕ} (hp : 1 ≤ p) {x f1 f2 : K}
    (hf1 : IsFloat (K := K) p f1) (hf2 : IsFloat (K := K) p f2)
    (h1 : f1 ≤ x) (h2 : x ≤ f2) : f1 ≤ fl p x ∧ fl p x ≤ f2 := by
  constructor
  · by_contra hlt
    have hlt' : fl p x < f1 := lt_of_not_ge hlt
    have hflx : fl p x < x := lt_of_lt_of_le hlt' h1
    have e1 : |fl p x - x| = x - fl p x := by
      have hneg : fl p x - x < 0 := sub_neg.mpr hflx
      rw [abs_of_neg hneg]
      ring
    have e2 : |f1 - x| = x - f1 := by
      have hnonpos : f1 - x ≤ 0 := sub_nonpos.mpr h1
      rw [abs_of_nonpos hnonpos]
      ring
    have hopt := abs_fl_sub_le_of_isFloat hp x hf1
    rw [e1, e2] at hopt
    have : f1 ≤ fl p x := by linarith
    exact absurd this hlt
  · by_contra hlt
    have hlt' : f2 < fl p x := lt_of_not_ge hlt
    have hxfl : x < fl p x := lt_of_le_of_lt h2 hlt'
    have e1 : |fl p x - x| = fl p x - x := by
      have hpos : 0 < fl p x - x := sub_pos.mpr hxfl
      exact abs_of_pos hpos
    have e2 : |f2 - x| = f2 - x := by
      have hnonneg : 0 ≤ f2 - x := sub_nonneg.mpr h2
      exact abs_of_nonneg hnonneg
    have hopt := abs_fl_sub_le_of_isFloat hp x hf2
    rw [e1, e2] at hopt
    have : fl p x ≤ f2 := by linarith
    exact absurd this hlt

/-- First subtraction `s - a` is exact in all sign cases. -/
private theorem isFloat_sub_first' {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat (K := K) p a) (hb : IsFloat (K := K) p b)
    (h : |b| ≤ |a|) : IsFloat (K := K) p (fl p (a + b) - a) := by
  rcases le_total 0 a with ha0 | ha0
  · rcases le_total 0 b with hb0 | hb0
    · have habs : |a| = a := abs_of_nonneg ha0
      have hbbs : |b| = b := abs_of_nonneg hb0
      rw [habs, hbbs] at h
      have h2a : IsFloat (K := K) p (2 * a) := isFloat_mul_two' ha
      have hlo : a ≤ a + b := by linarith
      have hhi : a + b ≤ 2 * a := by linarith
      have hbr := fl_bracket' hp ha h2a hlo hhi
      have hs : IsFloat (K := K) p (fl p (a + b)) := isFloat_fl hp (a + b)
      have h1 : a / 2 ≤ fl p (a + b) := by
        have ha2 : a / 2 ≤ a := by linarith
        exact le_trans ha2 hbr.1
      exact isFloat_sub hs ha h1 hbr.2
    · have habs : |a| = a := abs_of_nonneg ha0
      have hbbs : |b| = -b := abs_of_nonpos hb0
      rw [habs, hbbs] at h
      rcases le_total (-b) (a / 2) with hsmall | hlarge
      · have ha2 : IsFloat (K := K) p (a / 2) := isFloat_div_two' ha
        have hlo : a / 2 ≤ a + b := by linarith
        have hhi : a + b ≤ a := by linarith
        have hbr := fl_bracket' hp ha2 ha hlo hhi
        have hs : IsFloat (K := K) p (fl p (a + b)) :=
          isFloat_fl hp (a + b)
        have heq : fl p (a + b) - a = -(a - fl p (a + b)) := by ring
        rw [heq]
        apply isFloat_neg'
        have h1 : fl p (a + b) / 2 ≤ a := by linarith [hbr.2, ha0]
        have h2 : a ≤ 2 * fl p (a + b) := by linarith [hbr.1]
        exact isFloat_sub ha hs h1 h2
      · have hnb : IsFloat (K := K) p (-b) := isFloat_neg' hb
        have h1 : (-b) / 2 ≤ a := by linarith [h, ha0]
        have h2 : a ≤ 2 * (-b) := by linarith [hlarge]
        have hex : IsFloat (K := K) p (a - -b) :=
          isFloat_sub ha hnb h1 h2
        rw [sub_neg_eq_add] at hex
        have hseq : fl p (a + b) = a + b := fl_eq_self hp hex
        have heq : (a + b) - a = b := by ring
        rw [hseq, heq]
        exact hb
  · rcases le_total 0 b with hb0 | hb0
    · have habs : |a| = -a := abs_of_nonpos ha0
      have hbbs : |b| = b := abs_of_nonneg hb0
      rw [habs, hbbs] at h
      rcases le_total b ((-a) / 2) with hsmall | hlarge
      · have ha2 : IsFloat (K := K) p (a / 2) := isFloat_div_two' ha
        have hlo : a ≤ a + b := by linarith
        have hhi : a + b ≤ a / 2 := by linarith
        have hbr := fl_bracket' hp ha ha2 hlo hhi
        have hs : IsFloat (K := K) p (fl p (a + b)) :=
          isFloat_fl hp (a + b)
        have hna : IsFloat (K := K) p (-a) := isFloat_neg' ha
        have hns : IsFloat (K := K) p (-fl p (a + b)) :=
          isFloat_neg' hs
        have heq : fl p (a + b) - a = (-a) - (-fl p (a + b)) := by ring
        rw [heq]
        have h1 : (-fl p (a + b)) / 2 ≤ -a := by
          linarith [hbr.2, ha0]
        have h2 : -a ≤ 2 * (-fl p (a + b)) := by linarith [hbr.1]
        exact isFloat_sub hna hns h1 h2
      · have hna : IsFloat (K := K) p (-a) := isFloat_neg' ha
        have h1 : (-a) / 2 ≤ b := by linarith [hlarge]
        have h2 : b ≤ 2 * (-a) := by linarith [h, ha0]
        have hex : IsFloat (K := K) p (b - -a) :=
          isFloat_sub hb hna h1 h2
        rw [sub_neg_eq_add] at hex
        have hadd : b + a = a + b := by ring
        rw [hadd] at hex
        have hseq : fl p (a + b) = a + b := fl_eq_self hp hex
        have heq : (a + b) - a = b := by ring
        rw [hseq, heq]
        exact hb
    · have habs : |a| = -a := abs_of_nonpos ha0
      have hbbs : |b| = -b := abs_of_nonpos hb0
      rw [habs, hbbs] at h
      have hab : a ≤ b := by linarith
      have h2a : IsFloat (K := K) p (2 * a) := isFloat_mul_two' ha
      have hlo : 2 * a ≤ a + b := by linarith
      have hhi : a + b ≤ a := by linarith
      have hbr := fl_bracket' hp h2a ha hlo hhi
      have hs : IsFloat (K := K) p (fl p (a + b)) :=
        isFloat_fl hp (a + b)
      have hna : IsFloat (K := K) p (-a) := isFloat_neg' ha
      have hns : IsFloat (K := K) p (-fl p (a + b)) :=
        isFloat_neg' hs
      have heq : fl p (a + b) - a = (-a) - (-fl p (a + b)) := by ring
      rw [heq]
      have h1 : (-fl p (a + b)) / 2 ≤ -a := by linarith [hbr.1]
      have h2 : -a ≤ 2 * (-fl p (a + b)) := by linarith [hbr.2, ha0]
      exact isFloat_sub hna hns h1 h2

/-- `b` positive and `s - a` negative contradict optimality. -/
private theorem not_opposite_signs' {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat (K := K) p a) (hbpos : 0 < b)
    (hqneg : fl p (a + b) - a < 0) : False := by
  have hs_lt_a : fl p (a + b) < a := by linarith
  have ha_lt_x : a < a + b := by linarith
  have hfl_lt_x : fl p (a + b) < a + b := lt_trans hs_lt_a ha_lt_x
  have e1 : |fl p (a + b) - (a + b)| = (a + b) - fl p (a + b) := by
    have hneg : fl p (a + b) - (a + b) < 0 := sub_neg.mpr hfl_lt_x
    rw [abs_of_neg hneg]
    ring
  have e2 : |a - (a + b)| = (a + b) - a := by
    have hneg : a - (a + b) < 0 := by linarith
    rw [abs_of_neg hneg]
    ring
  have hopt := abs_fl_sub_le_of_isFloat hp (a + b) ha
  rw [e1, e2] at hopt
  have : a ≤ fl p (a + b) := by linarith
  exact absurd this (not_le_of_gt hs_lt_a)

/-- `b` negative and `s - a` positive contradict optimality. -/
private theorem not_opposite_signs2' {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat (K := K) p a) (hbneg : b < 0)
    (hqpos : 0 < fl p (a + b) - a) : False := by
  have ha_lt_s : a < fl p (a + b) := by linarith
  have hx_lt_a : a + b < a := by linarith
  have hx_lt_s : a + b < fl p (a + b) := lt_trans hx_lt_a ha_lt_s
  have e1 : |fl p (a + b) - (a + b)| = fl p (a + b) - (a + b) := by
    have hpos : 0 < fl p (a + b) - (a + b) := sub_pos.mpr hx_lt_s
    exact abs_of_pos hpos
  have e2 : |a - (a + b)| = a - (a + b) := by
    have hpos : 0 < a - (a + b) := by linarith
    exact abs_of_pos hpos
  have hopt := abs_fl_sub_le_of_isFloat hp (a + b) ha
  rw [e1, e2] at hopt
  have : fl p (a + b) ≤ a := by linarith
  exact absurd this (not_le_of_gt ha_lt_s)

/-- One direction of the second factor bound. -/
private theorem factor2_one_dir' {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat (K := K) p a) :
    |fl p (a + b) - a| ≤ 2 * |b| := by
  have hopt := abs_fl_sub_le_of_isFloat hp (a + b) ha
  have e1 : fl p (a + b) - (a + b) = (fl p (a + b) - a) - b := by ring
  have e2 : a - (a + b) = -b := by ring
  rw [e1, e2, abs_neg] at hopt
  have htri : |fl p (a + b) - a| ≤ |(fl p (a + b) - a) - b| + |b| := by
    have h := abs_add_le ((fl p (a + b) - a) - b) b
    have heq : ((fl p (a + b) - a) - b) + b = fl p (a + b) - a := by
      ring
    rw [heq] at h
    exact h
  linarith

omit [IsStrictOrderedRing K] in
/-- A higher power of two is an integer multiple of a lower one. -/
private theorem zpow_mul_of_le' {e₁ e₂ : ℤ}
    (hle : e₁ ≤ e₂) : ∃ j : ℤ, (2 : K) ^ e₂ = (j : K) * (2 : K) ^ e₁ := by
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hd : 0 ≤ e₂ - e₁ := by omega
  have hdn := Int.toNat_of_nonneg hd
  refine ⟨(2 ^ (e₂ - e₁).toNat : ℤ), ?_⟩
  have hcast : ((2 ^ (e₂ - e₁).toNat : ℤ) : K) = (2 : K) ^ (e₂ - e₁) := by
    have h1 : ((2 ^ (e₂ - e₁).toNat : ℤ) : K) = (2 : K) ^ (e₂ - e₁).toNat := by
      push_cast
      ring
    rw [h1, ← zpow_natCast, hdn]
  have h2e : (2 : K) ^ e₂ = (2 : K) ^ ((e₂ - e₁) + e₁) := by
    congr 1
    omega
  rw [hcast, h2e, zpow_add₀ h2ne]

/-- `Int.log` of twice a nonzero magnitude splits off one. -/
private theorem log_two_mul_abs' {a : K} (ha0 : a ≠ 0) :
    Int.log 2 (2 * |a|) = Int.log 2 |a| + 1 := by
  have hapos : 0 < |a| := abs_pos.mpr ha0
  have h2pos : (0 : K) < 2 := by norm_num
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h12 : (1 : ℕ) < 2 := by norm_num
  have h2apos : 0 < 2 * |a| := mul_pos h2pos hapos
  have h1 : (2 : K) ^ Int.log 2 |a| ≤ |a| := by
    have h := Int.zpow_log_le_self h12 hapos
    rwa [Nat.cast_two] at h
  have h2 : |a| < (2 : K) ^ (Int.log 2 |a| + 1) := by
    have h := Int.lt_zpow_succ_log_self h12 |a|
    rwa [Nat.cast_two] at h
  have hpow : (2 : K) ^ (Int.log 2 |a| + 1) = (2 : K) ^ Int.log 2 |a| * 2 :=
    zpow_add_one₀ h2ne _
  have h3 : (2 : K) ^ (Int.log 2 |a| + 1) ≤ 2 * |a| := by
    rw [hpow]
    calc (2 : K) ^ Int.log 2 |a| * 2 ≤ |a| * 2 :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt h2pos)
      _ = 2 * |a| := by ring
  have hiffle := Int.zpow_le_iff_le_log (x := Int.log 2 |a| + 1) h12 h2apos
  rw [Nat.cast_two] at hiffle
  have h4 : Int.log 2 |a| + 1 ≤ Int.log 2 (2 * |a|) := hiffle.mp h3
  have hpow2 : (2 : K) * (2 : K) ^ (Int.log 2 |a| + 1) =
      (2 : K) ^ ((Int.log 2 |a| + 1) + 1) := by
    rw [mul_comm]
    exact (zpow_add_one₀ h2ne _).symm
  have h5 : 2 * |a| < (2 : K) ^ ((Int.log 2 |a| + 1) + 1) := by
    rw [← hpow2]
    exact mul_lt_mul_of_pos_left h2 h2pos
  have hifflt := Int.lt_zpow_iff_log_lt (x := (Int.log 2 |a| + 1) + 1) h12 h2apos
  rw [Nat.cast_two] at hifflt
  have h6 : Int.log 2 (2 * |a|) < (Int.log 2 |a| + 1) + 1 := hifflt.mp h5
  omega

/-- A nonzero float is an integer multiple of `2 ^ ulpExp p a`. -/
private theorem isMultiple_ulpExp_of_isFloat' {p : ℕ} {a : K}
    (ha0 : a ≠ 0) (ha : IsFloat p a) :
    ∃ k : ℤ, a = (k : K) * (2 : K) ^ ulpExp p a := by
  obtain ⟨M, f, hm, haf⟩ := ha
  have hapos : 0 < |a| := abs_pos.mpr ha0
  have h2pos : (0 : K) < 2 := by norm_num
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h12 : (1 : ℕ) < 2 := by norm_num
  have habs : |a| = ((|M| : ℤ) : K) * (2 : K) ^ f := by
    rw [haf, abs_mul, ← Int.cast_abs, abs_of_pos (zpow_pos h2pos f)]
  have hM : ((|M| : ℤ) : K) < (2 : K) ^ p := by exact_mod_cast hm
  have hpow : (2 : K) ^ p * (2 : K) ^ f = (2 : K) ^ (f + (p : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ h2ne]
    congr 1
    omega
  have hlt : |a| < (2 : K) ^ (f + (p : ℤ)) := by
    rw [habs, ← hpow]
    exact mul_lt_mul_of_pos_right hM (zpow_pos h2pos f)
  have hiff := Int.lt_zpow_iff_log_lt (x := f + (p : ℤ)) h12 hapos
  rw [Nat.cast_two] at hiff
  have hlog : Int.log 2 |a| < f + (p : ℤ) := hiff.mp hlt
  have hle : ulpExp p a ≤ f := by
    unfold ulpExp
    omega
  obtain ⟨j, hj⟩ := zpow_mul_of_le' (K := K) hle
  refine ⟨M * j, ?_⟩
  have hMj : ((M * j : ℤ) : K) = (M : K) * (j : K) := Int.cast_mul M j
  calc a = (M : K) * (2 : K) ^ f := haf
    _ = (M : K) * ((j : K) * (2 : K) ^ ulpExp p a) := by rw [hj]
    _ = ((M * j : ℤ) : K) * (2 : K) ^ ulpExp p a := by rw [hMj]; ring

/-- Magnitude control gives a lower bound on `ulpExp p a`. -/
private theorem ulpExp_ge_of_abs_le' {p : ℕ} {a b : K}
    (ha0 : a ≠ 0) (hx0 : a + b ≠ 0) (h : |b| ≤ |a|) :
    ulpExp p (a + b) - 1 ≤ ulpExp p a := by
  have hapos : 0 < |a| := abs_pos.mpr ha0
  have hxpos : 0 < |a + b| := abs_pos.mpr hx0
  have h12 : (1 : ℕ) < 2 := by norm_num
  have hx2a : |a + b| ≤ 2 * |a| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ |a| + |a| := by linarith [h]
      _ = 2 * |a| := by ring
  have hlog : Int.log 2 |a + b| ≤ Int.log 2 (2 * |a|) :=
    Int.log_mono_right hxpos hx2a
  have h2a := log_two_mul_abs' ha0
  unfold ulpExp
  omega

omit [IsStrictOrderedRing K] in
/-- Rounding is an integer multiple of `2 ^ ulpExp p x`. -/
private theorem isMultiple_fl' (p : ℕ) (x : K) :
    ∃ N : ℤ, fl p x = (N : K) * (2 : K) ^ ulpExp p x := by
  exact ⟨rne (x / (2 : K) ^ ulpExp p x), rfl⟩

/-- Rounding error is at most `2 ^ (ulpExp p x - 1)`. -/
private theorem abs_fl_sub_le_zpow' (p : ℕ) (x : K) :
    |fl p x - x| ≤ (2 : K) ^ (ulpExp p x - 1) := by
  have h2pos : (0 : K) < 2 := by norm_num
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hsub := fl_sub_eq (p := p) x
  have hhalf := abs_rne_sub_le_half (x / (2 : K) ^ ulpExp p x)
  have hEpos : 0 < (2 : K) ^ ulpExp p x := zpow_pos h2pos _
  have hle : |fl p x - x| ≤ (1 / 2) * (2 : K) ^ ulpExp p x := by
    rw [hsub, abs_mul, abs_of_pos hEpos]
    exact mul_le_mul_of_nonneg_right hhalf (le_of_lt hEpos)
  have hsub1 := zpow_sub_one₀ h2ne (ulpExp p x)
  have hhalf2 : (1 / 2 : K) * (2 : K) ^ ulpExp p x =
      (2 : K) ^ (ulpExp p x - 1) := by
    rw [hsub1, one_div]
    ring
  rw [← hhalf2]
  exact hle

omit [IsStrictOrderedRing K] in
/-- An integer multiple of `2 ^ e₂` is one of `2 ^ e₁` for `e₁ ≤ e₂`. -/
private theorem isMultiple_of_le' {e₁ e₂ : ℤ} {y : K}
    (h : ∃ k : ℤ, y = (k : K) * (2 : K) ^ e₂) (hle : e₁ ≤ e₂) :
    ∃ k : ℤ, y = (k : K) * (2 : K) ^ e₁ := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj⟩ := zpow_mul_of_le' (K := K) hle
  refine ⟨k * j, ?_⟩
  have hkj : ((k * j : ℤ) : K) = (k : K) * (j : K) := Int.cast_mul k j
  rw [hk, hkj, hj]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
/-- A difference of multiples of `2 ^ e` is a multiple of `2 ^ e`. -/
private theorem isMultiple_sub' {e : ℤ} {s a : K}
    (hs : ∃ k : ℤ, s = (k : K) * (2 : K) ^ e)
    (ha : ∃ k : ℤ, a = (k : K) * (2 : K) ^ e) :
    ∃ k : ℤ, s - a = (k : K) * (2 : K) ^ e := by
  obtain ⟨ks, hks⟩ := hs
  obtain ⟨ka, hka⟩ := ha
  refine ⟨ks - ka, ?_⟩
  have hsub : ((ks - ka : ℤ) : K) = (ks : K) - (ka : K) := Int.cast_sub ks ka
  rw [hks, hka, hsub]
  ring

/-- A nonzero multiple of `2 ^ e` has magnitude at least `2 ^ e`. -/
private theorem zpow_le_abs_of_isMultiple' {e : ℤ} {q : K}
    (hq : ∃ k : ℤ, q = (k : K) * (2 : K) ^ e) (hq0 : q ≠ 0) :
    (2 : K) ^ e ≤ |q| := by
  obtain ⟨k, hk⟩ := hq
  have h2pos : (0 : K) < 2 := by norm_num
  have hEpos : 0 < (2 : K) ^ e := zpow_pos h2pos _
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul] at hk
    exact hq0 hk
  have hk1 : (1 : ℤ) ≤ |k| := by
    have hpos := abs_pos.mpr hk0
    omega
  have hk1K : (1 : K) ≤ ((|k| : ℤ) : K) := by exact_mod_cast hk1
  have habs : |q| = ((|k| : ℤ) : K) * (2 : K) ^ e := by
    rw [hk, abs_mul, ← Int.cast_abs, abs_of_pos hEpos]
  rw [habs]
  have h := mul_le_mul_of_nonneg_right hk1K (le_of_lt hEpos)
  simpa using h

/-- The factor-two bound in the other direction: `|b| ≤ 2 * |s - a|` for
nonzero `b` and `s - a`. -/
private theorem factor2_bound' {p : ℕ} (_hp : 1 ≤ p) {a b : K}
    (ha : IsFloat (K := K) p a) (_hb : IsFloat (K := K) p b)
    (h : |b| ≤ |a|) (hb0 : b ≠ 0)
    (hq0 : fl p (a + b) - a ≠ 0) :
    |b| ≤ 2 * |fl p (a + b) - a| := by
  rcases eq_or_ne (a + b) 0 with h0 | hx0
  · have hs0 : fl p (a + b) = 0 := by
      rw [h0]
      exact fl_zero
    have hqb : fl p (a + b) - a = b := by
      rw [hs0]
      linarith [h0]
    have hnn := abs_nonneg b
    rw [hqb]
    linarith
  · have hbpos : 0 < |b| := abs_pos.mpr hb0
    have hapos : 0 < |a| := lt_of_lt_of_le hbpos h
    have ha0 : a ≠ 0 := abs_pos.mp hapos
    have hs := isMultiple_fl' p (a + b)
    have haM := isMultiple_ulpExp_of_isFloat' ha0 ha
    have hea : ulpExp p (a + b) - 1 ≤ ulpExp p a :=
      ulpExp_ge_of_abs_le' ha0 hx0 h
    have he1e : ulpExp p (a + b) - 1 ≤ ulpExp p (a + b) := by omega
    have hsM := isMultiple_of_le' hs he1e
    have haM' := isMultiple_of_le' haM hea
    have hqM := isMultiple_sub' hsM haM'
    have hqge := zpow_le_abs_of_isMultiple' hqM hq0
    have herr := abs_fl_sub_le_zpow' p (a + b)
    have hb_eq : b = ((a + b) - fl p (a + b)) + (fl p (a + b) - a) := by ring
    have habs_eq : |b| =
        |((a + b) - fl p (a + b)) + (fl p (a + b) - a)| :=
      congrArg abs hb_eq
    have htri : |b| ≤ |(a + b) - fl p (a + b)| + |fl p (a + b) - a| := by
      rw [habs_eq]
      exact abs_add_le _ _
    have hxs : |(a + b) - fl p (a + b)| = |fl p (a + b) - (a + b)| :=
      abs_sub_comm _ _
    linarith [htri, hxs, herr, hqge]

/-- Second subtraction `b - (s - a)` is exact. -/
private theorem isFloat_sub_second' {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat (K := K) p a) (hb : IsFloat (K := K) p b)
    (h : |b| ≤ |a|) (hq : IsFloat (K := K) p (fl p (a + b) - a)) :
    IsFloat (K := K) p (b - (fl p (a + b) - a)) := by
  rcases eq_or_ne (fl p (a + b) - a) 0 with hq0 | hq0
  · rw [hq0, sub_zero]
    exact hb
  · rcases eq_or_ne b 0 with hb0 | hb0
    · rw [hb0] at hq ⊢
      rw [zero_sub] at ⊢
      exact isFloat_neg' hq
    · have hq2 : |fl p (a + b) - a| ≤ 2 * |b| := factor2_one_dir' hp ha
      have hfactor : |b| ≤ 2 * |fl p (a + b) - a| :=
        factor2_bound' hp ha hb h hb0 hq0
      rcases lt_or_gt_of_ne hb0 with hbneg | hbpos
      · have hqneg : fl p (a + b) - a < 0 := by
          by_contra hnn
          push Not at hnn
          have hqpos : 0 < fl p (a + b) - a :=
            lt_of_le_of_ne hnn (Ne.symm hq0)
          exact not_opposite_signs2' hp ha hbneg hqpos
        have habs : |b| = -b := abs_of_neg hbneg
        have hqabs : |fl p (a + b) - a| = -(fl p (a + b) - a) :=
          abs_of_neg hqneg
        rw [habs, hqabs] at hfactor hq2
        have hnb : IsFloat (K := K) p (-b) := isFloat_neg' hb
        have hnq : IsFloat (K := K) p (-(fl p (a + b) - a)) :=
          isFloat_neg' hq
        have heq : b - (fl p (a + b) - a) =
            (-(fl p (a + b) - a)) - (-b) := by ring
        rw [heq]
        have h1 : (-b) / 2 ≤ -(fl p (a + b) - a) := by linarith
        have h2 : -(fl p (a + b) - a) ≤ 2 * (-b) := by linarith
        exact isFloat_sub hnq hnb h1 h2
      · have hqpos : 0 < fl p (a + b) - a := by
          by_contra hnp
          push Not at hnp
          have hqneg : fl p (a + b) - a < 0 :=
            lt_of_le_of_ne hnp hq0
          exact not_opposite_signs' hp ha hbpos hqneg
        have habs : |b| = b := abs_of_pos hbpos
        have hqabs : |fl p (a + b) - a| = fl p (a + b) - a :=
          abs_of_pos hqpos
        rw [habs, hqabs] at hfactor hq2
        have h1 : (fl p (a + b) - a) / 2 ≤ b := by linarith
        have h2 : b ≤ 2 * (fl p (a + b) - a) := by linarith
        exact isFloat_sub hb hq h1 h2

/-- For precision `p ≥ 1` and two `p`-bit binary floating-point inputs
with `|b| ≤ |a|`, the two components sum exactly to `a + b`. -/
theorem fastTwoSum_add (hp : 1 ≤ p) {a b : K} (ha : IsFloat p a)
    (hb : IsFloat p b) (h : |b| ≤ |a|) :
    (fastTwoSum p a b).1 + (fastTwoSum p a b).2 = a + b := by
  have hq : IsFloat p (fl p (a + b) - a) := isFloat_sub_first' hp ha hb h
  have hbp : fl p (fl p (a + b) - a) = fl p (a + b) - a :=
    fl_eq_self hp hq
  have hr : IsFloat p (b - (fl p (a + b) - a)) :=
    isFloat_sub_second' hp ha hb h hq
  have he : fl p (b - fl p (fl p (a + b) - a)) =
      b - (fl p (a + b) - a) := by
    rw [hbp]
    exact fl_eq_self hp hr
  have hfst : (fastTwoSum p a b).1 = fl p (a + b) := rfl
  have hsnd : (fastTwoSum p a b).2 = fl p (b - fl p (fl p (a + b) - a)) :=
    rfl
  rw [hfst, hsnd, he]
  ring

end Cslib.Algorithms.Lean.FloatingPoint
