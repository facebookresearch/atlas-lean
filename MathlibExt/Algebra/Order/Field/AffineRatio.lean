/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ratios of affine functions

For constants `a, b, c, d` in a linear ordered field, the ratio `x ↦ (a + b x) / (c + d x)` of two
affine functions changes between two points `x` and `y` where the denominator does not vanish by
`(x - y) (b c - a d) / ((c + d x) (c + d y))`. On a set where the denominator is positive it is
therefore strictly increasing when `b c - a d > 0`, strictly decreasing when `b c - a d < 0`, and
constant when `b c - a d = 0`.

## Main results

* `MathlibExt.affineRatio_sub_affineRatio`: the difference of two values of the ratio.
* `MathlibExt.strictMonoOn_affineRatio`, `MathlibExt.strictAntiOn_affineRatio`: strict
  monotonicity on a set where the denominator is positive, according to the sign of `b c - a d`.
* `MathlibExt.affineRatio_eq_affineRatio_of_det_eq_zero`: the ratio is constant where the
  denominator does not vanish when `b c - a d = 0`.
-/

@[expose] public section

namespace MathlibExt

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Difference of two values of a ratio of affine functions.** Let $a, b, c, d, x, y$ be
elements of a field with $c + d x \ne 0$ and $c + d y \ne 0$. Then
$(a + b x) / (c + d x) - (a + b y) / (c + d y) = (x - y) (b c - a d) / ((c + d x) (c + d y))$.

Source: derived here. -/
theorem affineRatio_sub_affineRatio {K : Type*} [Field K] (a b c d x y : K) (hx : c + d * x ≠ 0)
    (hy : c + d * y ≠ 0) :
    (a + b * x) / (c + d * x) - (a + b * y) / (c + d * y) =
      (x - y) * (b * c - a * d) / ((c + d * x) * (c + d * y)) := by
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

/-- **A ratio of affine functions with positive determinant is strictly increasing.** Let
$a, b, c, d$ be elements of a linear ordered field with determinant $b c - a d > 0$, and let $s$
be a set on which $c + d x > 0$ for every $x \in s$. Then $x \mapsto (a + b x) / (c + d x)$ is
strictly increasing on $s$.

Source: derived here. -/
theorem strictMonoOn_affineRatio {a b c d : 𝕜} {s : Set 𝕜} (hs : ∀ x ∈ s, 0 < c + d * x)
    (h : 0 < b * c - a * d) : StrictMonoOn (fun x => (a + b * x) / (c + d * x)) s := by
  intro x hx y hy hxy
  have hd := affineRatio_sub_affineRatio a b c d y x (hs y hy).ne' (hs x hx).ne'
  have : 0 < (y - x) * (b * c - a * d) / ((c + d * y) * (c + d * x)) :=
    div_pos (mul_pos (sub_pos.2 hxy) h) (mul_pos (hs y hy) (hs x hx))
  simp only
  linarith

/-- **A ratio of affine functions with negative determinant is strictly decreasing.** Let
$a, b, c, d$ be elements of a linear ordered field with determinant $b c - a d < 0$, and let $s$
be a set on which $c + d x > 0$ for every $x \in s$. Then $x \mapsto (a + b x) / (c + d x)$ is
strictly decreasing on $s$.

Source: derived here. -/
theorem strictAntiOn_affineRatio {a b c d : 𝕜} {s : Set 𝕜} (hs : ∀ x ∈ s, 0 < c + d * x)
    (h : b * c - a * d < 0) : StrictAntiOn (fun x => (a + b * x) / (c + d * x)) s := by
  intro x hx y hy hxy
  have hd := affineRatio_sub_affineRatio a b c d x y (hs x hx).ne' (hs y hy).ne'
  have : (x - y) * (b * c - a * d) / ((c + d * x) * (c + d * y)) > 0 :=
    div_pos (mul_pos_of_neg_of_neg (sub_neg.2 hxy) h) (mul_pos (hs x hx) (hs y hy))
  simp only
  linarith

/-- **A ratio of affine functions with zero determinant is constant.** Let $a, b, c, d, x, y$ be
elements of a field with determinant $b c - a d = 0$, $c + d x \ne 0$ and $c + d y \ne 0$. Then
$(a + b x) / (c + d x) = (a + b y) / (c + d y)$.

Source: derived here. -/
theorem affineRatio_eq_affineRatio_of_det_eq_zero {K : Type*} [Field K] {a b c d x y : K}
    (h : b * c - a * d = 0) (hx : c + d * x ≠ 0) (hy : c + d * y ≠ 0) :
    (a + b * x) / (c + d * x) = (a + b * y) / (c + d * y) := by
  have hd := affineRatio_sub_affineRatio a b c d x y hx hy
  rw [h, mul_zero, zero_div] at hd
  exact sub_eq_zero.1 hd

end MathlibExt
