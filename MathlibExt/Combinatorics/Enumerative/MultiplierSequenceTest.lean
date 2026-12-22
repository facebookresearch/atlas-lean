/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two families of tests for finite real multiplier sequences

Test the diagonal map on shifted powers of `X + 1` and on the same polynomials with one
factor `X + 1` replaced by `X - 1`. A gap in the weights would produce two sparse outputs
with opposite relative signs. The sum of the roots rules this out. The quadratic tests then
propagate signs two steps at a time, without any assumption on the signs of the weights.
-/

namespace MetaMathlibExt

open Polynomial Finset

private theorem negative_sum (s : Multiset ℝ) (hne : s ≠ 0) (h : ∀ x ∈ s, x < 0) :
    s.sum < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons x s ih =>
    rw [Multiset.sum_cons]
    have hx := h x (Multiset.mem_cons_self _ _)
    by_cases hz : s = 0
    · simpa [hz]
    · exact add_neg hx (ih hz fun y hy => h y (Multiset.mem_cons_of_mem hy))

-- A missing penultimate coefficient forces the sum of roots to vanish. With like-signed
-- endpoints every real root would instead be strictly negative, even in odd degree.
private theorem sparse_sign {a b : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hs : (C b * X ^ d + C a).Splits) : a * b ≤ 0 := by
  by_contra! hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab.ne'
  let p : ℝ[X] := C b * X ^ d + C a
  have hn : p.natDegree = d := by rw [show p = _ from rfl, natDegree_add_C,
      natDegree_C_mul_X_pow d _ hb]
  have hp : p ≠ 0 := fun he => by rw [he, natDegree_zero] at hn; omega
  have hc : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega : 0 < p.natDegree), hn]
    simp [p, coeff_C, show d - 1 ≠ d by omega, show d - 1 ≠ 0 by omega]
  have hz : p.roots.sum = 0 := by
    rw [hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff] at hc
    exact (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
  refine (negative_sum p.roots (hs.roots_ne_zero (by change p.natDegree ≠ 0; omega)) ?_).ne hz
  intro x hx
  have he := (mem_roots hp).mp hx
  simp only [IsRoot.def, p, eval_add, eval_mul, eval_C, eval_pow, eval_X] at he
  by_contra! hx'
  have h := mul_nonneg (sq_nonneg b) (pow_nonneg hx' d)
  nlinarith only [h, hab, congrArg (fun z : ℝ => z * b) he]

variable {n : ℕ} {t : ℕ → ℝ}

private noncomputable def weight (n : ℕ) (t : ℕ → ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (p.coeff k * t k) * X ^ k

private theorem endpoint_sign {p : ℝ[X]} {i d : ℕ} (hd : 2 ≤ d) (hn : i + d ≤ n)
    (hdeg : p.natDegree ≤ d) (htop : p.coeff d = 1)
    (hmid : ∀ j, 0 < j → j < d → p.coeff j * t (i + j) = 0)
    (hs : (weight n t (X ^ i * p)).Splits) : p.coeff 0 * t i * t (i + d) ≤ 0 := by
  by_cases hb : t (i + d) = 0
  · simp [hb]
  let q := C (t (i + d)) * X ^ d + C (p.coeff 0 * t i)
  have he : weight n t (X ^ i * p) = X ^ i * q := by
    unfold weight
    rw [← sum_subset (s₁ := {i, i + d}) (by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        exact mem_range.mpr (by omega))]
    · rw [sum_pair (by omega : i ≠ i + d)]
      simp only [coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self, Nat.le_add_right,
        Nat.add_sub_cancel_left, htop, one_mul, q, pow_add]
      ring
    · intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [coeff_X_pow_mul']
      split
      · rename_i hik
        by_cases hkd : k - i < d
        · have h := hmid (k - i) (by omega) hkd
          rw [Nat.add_sub_of_le hik] at h
          rw [h, map_zero, zero_mul]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k - i)]
          simp
      · simp
  have hq : q ≠ 0 := by
    have h : q.natDegree = d := by simp only [q, natDegree_add_C, natDegree_C_mul_X_pow d _ hb]
    intro hz
    rw [hz, natDegree_zero] at h
    omega
  rw [he] at hs
  exact sparse_sign hd (hs.of_dvd (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq) (dvd_mul_left _ _))

private theorem minus_top (m : ℕ) :
    (((X + 1 : ℝ[X]) ^ m) * (X - C 1)).coeff (m + 1) = 1 := by
  rw [coeff_mul_X_sub_C]
  simp [coeff_X_add_one_pow]

private theorem minus_const (m : ℕ) :
    (((X + 1 : ℝ[X]) ^ m) * (X - C 1)).coeff 0 = -1 := by
  simp [coeff_zero_eq_eval_zero]

private theorem minus_deg (m : ℕ) :
    (((X + 1 : ℝ[X]) ^ m) * (X - C 1)).natDegree ≤ m + 1 := by
  refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_X_sub_C _).le)
  simp

private theorem two_step
    (hm : ∀ i d, i + (d + 1) ≤ n →
      (weight n t (X ^ i * ((X + 1) ^ d * (X - C 1)))).Splits)
    (i : ℕ) (hi : i + 2 ≤ n) : 0 ≤ t i * t (i + 2) := by
  have h := endpoint_sign (by decide : 2 ≤ 1 + 1) hi (minus_deg 1) (minus_top 1)
    (fun j hj hj' => by
      rw [show j = 1 by omega, coeff_mul_X_sub_C (a := 0), coeff_X_add_one_pow,
        coeff_X_add_one_pow]
      simp) (hm i 1 hi)
  rw [minus_const] at h
  simpa using h

private theorem no_gap
    (hp : ∀ i d, i + d ≤ n → (weight n t (X ^ i * (X + 1) ^ d)).Splits)
    (hm : ∀ i d, i + (d + 1) ≤ n →
      (weight n t (X ^ i * ((X + 1) ^ d * (X - C 1)))).Splits)
    {i l : ℕ} (hil : i < l) (hln : l ≤ n) (hi : t i ≠ 0) (hl : t l ≠ 0) :
    t (i + 1) ≠ 0 := by
  classical
  have ex : ∃ d, 0 < d ∧ t (i + d) ≠ 0 :=
    ⟨l - i, by omega, by rwa [Nat.add_sub_of_le hil.le]⟩
  obtain ⟨hd, ht⟩ := Nat.find_spec ex
  have hle := Nat.find_min' ex (m := l - i) ⟨by omega, by rwa [Nat.add_sub_of_le hil.le]⟩
  have hn : i + Nat.find ex ≤ n := by omega
  by_cases he : Nat.find ex = 1
  · rwa [← he]
  have h2 : 2 ≤ Nat.find ex := by omega
  have hz (j : ℕ) (hj : 0 < j) (hjd : j < Nat.find ex) : t (i + j) = 0 := by
    by_contra h
    exact Nat.find_min ex hjd ⟨hj, h⟩
  have hu := endpoint_sign h2 hn (p := (X + 1) ^ Nat.find ex) (by simp)
    (by rw [coeff_X_add_one_pow]; simp) (fun j hj hjd => by rw [hz j hj hjd, mul_zero])
    (hp i _ hn)
  have hu' : t i * t (i + Nat.find ex) ≤ 0 := by simpa [coeff_X_add_one_pow] using hu
  have hd' : Nat.find ex - 1 + 1 = Nat.find ex := by omega
  have hv := endpoint_sign (by omega : 2 ≤ Nat.find ex - 1 + 1) (by omega :
      i + (Nat.find ex - 1 + 1) ≤ n) (minus_deg _) (minus_top _)
      (fun j hj hjd => by rw [hz j hj (by omega), mul_zero]) (hm i _ (by omega))
  rw [minus_const, hd', neg_one_mul, neg_mul, neg_nonpos] at hv
  exact (mul_ne_zero hi ht (le_antisymm hu' hv)).elim

private theorem inside_support
    (hgap : ∀ i l, i < l → l ≤ n → t i ≠ 0 → t l ≠ 0 → t (i + 1) ≠ 0)
    {i l : ℕ} (hl : l ≤ n) (hi : t i ≠ 0) (ht : t l ≠ 0) (j : ℕ)
    (hij : i ≤ j) (hjl : j ≤ l) : t j ≠ 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih => exact hgap j l (by omega) hl (ih (by omega)) ht

private theorem same_sign (u : ℕ → ℝ) (i : ℕ) (hi : u i ≠ 0)
    (hp : 0 ≤ u i * u (i + 1)) (h2 : ∀ k, k + 2 ≤ n → 0 ≤ u k * u (k + 2))
    (hmem : ∀ j ≤ n, u j ≠ 0 → ∀ k, i ≤ k → k ≤ j → u k ≠ 0)
    (j : ℕ) (hj : j ≤ n) (hij : i ≤ j) : 0 ≤ u i * u j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hzero : u j = 0
    · simp [hzero]
    by_cases he : j = i
    · rw [he]; exact mul_self_nonneg _
    by_cases he' : j = i + 1
    · rwa [he']
    have hk := hmem j hj hzero (j - 2) (by omega) (by omega)
    have ha := ih (j - 2) (by omega) (by omega) (by omega)
    have hb := h2 (j - 2) (by omega)
    rw [show j - 2 + 2 = j by omega] at hb
    have hpos := lt_of_le_of_ne ha (mul_ne_zero hi hk).symm
    rcases mul_pos_iff.mp hpos with h | h
    · exact mul_nonneg h.1.le ((mul_nonneg_iff_of_pos_left h.2).mp hb)
    · exact mul_nonneg_of_nonpos_of_nonpos h.1.le (le_of_not_gt fun h' =>
        (mul_neg_of_neg_of_pos h.2 h').not_ge hb)

-- A nonzero root cannot align the first two terms: two-step propagation would make
-- the whole evaluation have the sign of its first nonzero term.
private theorem root_sign (i : ℕ) (hi : i ≤ n) (hti : t i ≠ 0) (hmin : ∀ k < i, t k = 0)
    (hmem : ∀ j ≤ n, t j ≠ 0 → ∀ k, i ≤ k → k ≤ j → t k ≠ 0)
    (h2 : ∀ k, k + 2 ≤ n → 0 ≤ t k * t (k + 2)) (x : ℝ) (hx : x ≠ 0)
    (he : (∑ k ∈ range (n + 1), (n.choose k : ℝ) * t k * x ^ k) = 0) :
    t i * t (i + 1) * x < 0 := by
  by_contra! ha
  let u (k : ℕ) := t k * x ^ k
  have hui : u i ≠ 0 := mul_ne_zero hti (pow_ne_zero _ hx)
  have hu : 0 ≤ u i * u (i + 1) := by
    unfold u
    rw [pow_succ]
    convert mul_nonneg ha (sq_nonneg (x ^ i)) using 1
    ring
  have hv (k : ℕ) (hk : k + 2 ≤ n) : 0 ≤ u k * u (k + 2) := by
    unfold u
    rw [pow_add]
    convert mul_nonneg (h2 k hk) (sq_nonneg (x ^ k * x)) using 1
    ring
  have hw (j : ℕ) (hj : j ≤ n) (hne : u j ≠ 0) (k : ℕ) (hk : i ≤ k) (hkj : k ≤ j) :
      u k ≠ 0 := mul_ne_zero (hmem j hj (left_ne_zero_of_mul hne) k hk hkj) (pow_ne_zero _ hx)
  have hsum : 0 < ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (u i * u k) := by
    apply sum_pos'
    · intro j hj
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rcases le_or_gt i j with hij | hij
      · exact same_sign u i hui hu hv hw j (Nat.le_of_lt_succ (mem_range.mp hj)) hij
      · simp [u, hmin j hij]
    · exact ⟨i, mem_range.mpr (by omega), mul_pos (by exact_mod_cast Nat.choose_pos hi)
        (mul_self_pos.mpr hui)⟩
  refine hsum.ne' ?_
  rw [← mul_zero (u i), ← he, mul_sum]
  exact sum_congr rfl fun k _ => by unfold u; ring

/-- **Two families of splitting tests for signed multipliers.** Multiply coefficients
through degree `n` by real weights `t k`. Suppose the result splits over the reals on each
`X ^ i * (X + 1) ^ d` of degree at most `n` and also on each such test with one `X + 1`
replaced by `X - 1`. Then the nonzero weights up to `n` form an interval, and the binomial
polynomial with coefficients `choose n k * t k` splits with roots all nonnegative or all
nonpositive. Zero weights, including the identically zero sequence, are allowed.

Derived here by sparse polynomial tests and propagation of signs along the two parities. -/
public theorem multiplier_sign_of_tests (n : ℕ) (t : ℕ → ℝ)
    (hp : ∀ i d : ℕ, i + d ≤ n →
      (∑ k ∈ range (n + 1), C (((X ^ i * (X + 1) ^ d : ℝ[X]).coeff k) * t k) * X ^ k).Splits)
    (hm : ∀ i d : ℕ, i + (d + 1) ≤ n →
      (∑ k ∈ range (n + 1), C (((X ^ i * ((X + 1) ^ d * (X - C 1)) : ℝ[X]).coeff k) * t k) *
        X ^ k).Splits) :
    (∀ i j l : ℕ, i ≤ j → j ≤ l → l ≤ n → t i ≠ 0 → t l ≠ 0 → t j ≠ 0) ∧
    (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).Splits ∧
    ((∀ x ∈ (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots, 0 ≤ x) ∨
      ∀ x ∈ (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots, x ≤ 0) := by
  classical
  have hs {i l : ℕ} (hl : l ≤ n) (hi : t i ≠ 0) (ht : t l ≠ 0) :=
    inside_support (n := n) (t := t) (fun _ _ => no_gap hp hm) hl hi ht
  refine ⟨fun _ j _ hij hjl hl hi ht => hs hl hi ht j hij hjl, ?_, ?_⟩
  · simpa only [pow_zero, one_mul, coeff_X_add_one_pow] using hp 0 n (by omega)
  · by_cases hex : ∃ i, i ≤ n ∧ t i ≠ 0
    · let i := Nat.find hex
      obtain ⟨hi, ht⟩ := Nat.find_spec hex
      have hmin (k : ℕ) (hk : k < i) : t k = 0 := by
        by_contra h
        exact Nat.find_min hex hk ⟨le_trans hk.le hi, h⟩
      let p : ℝ[X] := ∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k
      have hr (x : ℝ) (hx : x ∈ p.roots) (hne : x ≠ 0) : t i * t (i + 1) * x < 0 := by
        apply root_sign i hi ht hmin (fun _ hl h => hs hl ht h) (two_step hm) x hne
        have he := (mem_roots (ne_zero_of_mem_roots hx)).mp hx
        simpa only [p, IsRoot.def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using he
      rcases le_total (t i * t (i + 1)) 0 with ht' | ht'
      · exact Or.inl fun x hx => le_of_not_gt fun h =>
          (hr x hx h.ne).not_ge (mul_nonneg_of_nonpos_of_nonpos ht' h.le)
      · exact Or.inr fun x hx => le_of_not_gt fun h =>
          (hr x hx h.ne').not_ge (mul_nonneg ht' h.le)
    · push Not at hex
      have hz : (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k) = 0 := by
        apply sum_eq_zero
        intro k hk
        simp [hex k (Nat.le_of_lt_succ (mem_range.mp hk))]
      rw [hz]
      simp

end MetaMathlibExt
