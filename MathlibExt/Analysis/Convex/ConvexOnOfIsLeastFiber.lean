/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# Convexity of lower envelopes of convex sets

Let `K ⊆ E × ℝ × ℝ` be convex and `D ⊆ ℝ` convex. If for every `x ∈ D` the fibre
`{η | (p, x, η) ∈ K}` has a least element `F x`, then `F` is convex on `D`: the lower boundary of a
convex set is the graph of a convex function.

## Main results

* `Convex.convexOn_of_isLeast`
-/

@[expose] public section

open Set

namespace Convex

/-- If `K` and `D` are convex and `F x` is the least `η` with `(p, x, η) ∈ K` for every `x ∈ D`,
then `F` is convex on `D`. -/
theorem convexOn_of_isLeast
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set (E × ℝ × ℝ)) (p : E) (D : Set ℝ) (F : ℝ → ℝ)
    (hK : Convex ℝ K)
    (hD : Convex ℝ D)
    (hF : ∀ x ∈ D, IsLeast {η : ℝ | (p, x, η) ∈ K} (F x)) :
    ConvexOn ℝ D F := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxK : (p, x, F x) ∈ K := (hF x hx).1
  have hyK : (p, y, F y) ∈ K := (hF y hy).1
  have hcombo := hK hxK hyK ha hb hab
  change
    (a • p + b • p, a • x + b • y, a • F x + b • F y) ∈ K at hcombo
  have hp : a • p + b • p = p := by
    rw [← add_smul, hab, one_smul]
  rw [hp] at hcombo
  exact (hF (a • x + b • y) (hD hx hy ha hb hab)).2 hcombo

end Convex
