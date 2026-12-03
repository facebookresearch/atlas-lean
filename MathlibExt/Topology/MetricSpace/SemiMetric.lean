/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Semi-metrics

A semi-metric on a type `X` is a function `ℓ : X → X → ℝ` that is nonnegative and symmetric and
vanishes exactly on the diagonal: `ℓ x y = 0` if and only if `x = y`. Unlike a metric, it need not
satisfy the triangle inequality. For `x : X` and `r : ℝ`, the open ball
`ℓ.ball x r = {y | ℓ x y < r}` contains `x` when `r > 0`. The references below use semi-metrics to
measure the smoothness of a function around a maximizer, in optimistic optimization.

## Main definitions

* `SemiMetric X`: a semi-metric on `X`, applied as a function, `ℓ x y`.
* `SemiMetric.ball ℓ x r`: the open ball `{y | ℓ x y < r}`.

## Main statements

* `SemiMetric.nonneg`, `SemiMetric.symm`, `SemiMetric.eq_zero_iff`: the axioms of a semi-metric.
* `SemiMetric.mem_ball_self`: for `r > 0`, the open ball of radius `r` centered at `x` contains
  `x`.
* `SemiMetric.ball_eq_empty`: a ball is empty exactly when its radius is nonpositive.

## Implementation notes

The structure is bundled as Mathlib's `PseudoMetric`, which it does not reuse: a `PseudoMetric`
satisfies the triangle inequality and may vanish off the diagonal, while a semi-metric need not
satisfy the triangle inequality and vanishes only on the diagonal.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Assumption 1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.2.2, Assumption 1.
* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.1: the open ball of radius `ε > 0`, defined
  there for a dissimilarity, of which a semi-metric is a special case.
-/

@[expose] public section

/-- **Semi-metric.** A semi-metric on a type `X`: a function `ℓ : X → X → ℝ` such that, for all
`x y : X`, `0 ≤ ℓ x y`, `ℓ x y = ℓ y x`, and `ℓ x y = 0` if and only if `x = y`. It need not
satisfy the triangle inequality. A semi-metric `ℓ` is applied as a function, `ℓ x y`.

This structure gives only the function and its three laws. `SemiMetric.ball` separately defines
the open ball `ℓ.ball x r = {y | ℓ x y < r}` of radius `r` centered at `x`, and
`SemiMetric.mem_ball_self` proves that it contains its center for `0 < r`. -/
structure SemiMetric (X : Type*) where
  /-- The value of the semi-metric at a pair of points. -/
  toFun : X → X → ℝ
  /-- The semi-metric is nonnegative. -/
  nonneg' (x y : X) : 0 ≤ toFun x y
  /-- The semi-metric is symmetric. -/
  symm' (x y : X) : toFun x y = toFun y x
  /-- The semi-metric vanishes exactly on the diagonal. -/
  eq_zero_iff' (x y : X) : toFun x y = 0 ↔ x = y

namespace SemiMetric

variable {X : Type*}

instance : FunLike (SemiMetric X) X (X → ℝ) where
  coe := toFun
  coe_injective ℓ ℓ' h := by cases ℓ; cases ℓ'; congr

@[ext]
theorem ext {ℓ ℓ' : SemiMetric X} (h : ∀ x y, ℓ x y = ℓ' x y) : ℓ = ℓ' :=
  DFunLike.ext _ _ fun x ↦ funext (h x)

variable (ℓ : SemiMetric X)

@[simp]
theorem toFun_eq_coe : ℓ.toFun = ℓ := rfl

protected theorem nonneg (x y : X) : 0 ≤ ℓ x y := ℓ.nonneg' x y

protected theorem symm (x y : X) : ℓ x y = ℓ y x := ℓ.symm' x y

@[simp]
theorem eq_zero_iff {x y : X} : ℓ x y = 0 ↔ x = y := ℓ.eq_zero_iff' x y

@[simp]
theorem apply_self (x : X) : ℓ x x = 0 := ℓ.eq_zero_iff.2 rfl

theorem pos_of_ne {x y : X} (h : x ≠ y) : 0 < ℓ x y :=
  (ℓ.nonneg x y).lt_of_ne' (ℓ.eq_zero_iff.not.2 h)

/-- **Open ball of a semi-metric.** For a semi-metric `ℓ` on `X`, a point `x : X` and a radius
`r`, the open ball `ℓ.ball x r = {y | ℓ x y < r}` of radius `r` centered at `x`, the set
`B_ℓ(x, r)` of the points `y` with `ℓ x y < r`.

The open ball is defined for a radius `r > 0`; this definition is stated for every `r : ℝ`, as an
extension. `ball_eq_empty` separately proves that it is empty exactly when `r ≤ 0`. -/
def ball (x : X) (r : ℝ) : Set X := {y | ℓ x y < r}

@[simp]
theorem mem_ball {x y : X} {r : ℝ} : y ∈ ℓ.ball x r ↔ ℓ x y < r := Iff.rfl

theorem mem_ball_self {x : X} {r : ℝ} (hr : 0 < r) : x ∈ ℓ.ball x r := by
  simpa using hr

theorem ball_eq_empty {x : X} {r : ℝ} : ℓ.ball x r = ∅ ↔ r ≤ 0 := by
  refine ⟨fun h ↦ not_lt.1 fun hr ↦ (h ▸ ℓ.mem_ball_self hr : x ∈ (∅ : Set X)), fun hr ↦ ?_⟩
  exact Set.eq_empty_of_forall_notMem fun y hy ↦ (hr.trans (ℓ.nonneg x y)).not_gt hy

end SemiMetric
