/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.JohnsonBound

/-!
# Comparison of the Johnson radii

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.3, Lemma 7.3.2, p. 142.
-/

public section

namespace MathlibExt.Combinatorics.Coding.JohnsonBound

open Real

/-- **Johnson radius comparisons.** For $q\ge 2$ and $0\le x\le 1-1/q$, the $q$-ary Johnson
radius is at least the alphabet-independent radius $1-\sqrt{1-x}$, which is at least $x/2$.
The second bound is strict for $x>0$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.3, Lemma 7.3.2, p. 142. -/
theorem radius_comparisons {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x)
    (hmax : x ≤ 1 - 1 / (q : ℝ)) :
    1 - √(1 - x) ≤ johnsonRadius q x ∧ x / 2 ≤ 1 - √(1 - x) ∧
      (0 < x → x / 2 < 1 - √(1 - x)) := by
  let a := 1 - 1 / (q : ℝ)
  have hq₁ : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hq₁)).mpr hq₁)
  have ha₁ : a ≤ 1 := sub_le_self _ (by positivity)
  have hdiv : x / a ≤ 1 := (div_le_one ha).mpr hmax
  have hmono : √(1 - x / a) ≤ √(1 - x) := by
    apply sqrt_le_sqrt
    apply sub_le_sub_left
    exact (le_div_iff₀ ha).mpr (by nlinarith [mul_nonneg hx (sub_nonneg.mpr ha₁)])
  have hJ : johnsonRadius q x = x / (1 + √(1 - x / a)) := by
    have hr : (q : ℝ) * x / (q - 1) = x / a := by
      dsimp [a]; field_simp
    rw [johnsonRadius, hr, max_eq_right (sub_nonneg.mpr hdiv)]
    change a * (1 - √(1 - x / a)) = _
    apply (eq_div_iff (by positivity)).mpr
    have hs := sq_sqrt (sub_nonneg.mpr hdiv)
    have hc := div_mul_cancel₀ x ha.ne'
    nlinarith [congrArg (fun t : ℝ ↦ a * t) hs]
  have hR : 1 - √(1 - x) = x / (1 + √(1 - x)) := by
    apply (eq_div_iff (by positivity)).mpr
    nlinarith [sq_sqrt (sub_nonneg.mpr (hmax.trans ha₁))]
  have hs : √(1 - x) ≤ 1 := by
    have h := sqrt_le_sqrt (show 1 - x ≤ 1 by linarith)
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · rw [hR, hJ]; exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  · rw [hR]; exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  · intro hx₀
    have hs' : √(1 - x) < 1 := by nlinarith [sq_sqrt (sub_nonneg.mpr (hmax.trans ha₁))]
    rw [hR]; exact div_lt_div_of_pos_left hx₀ (by positivity) (by linarith)

end MathlibExt.Combinatorics.Coding.JohnsonBound
