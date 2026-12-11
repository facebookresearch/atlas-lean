/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

namespace WantedExt.Economics.MenuPreferenceRepresentationWanted

open Convexity TopologicalSpace
open scoped Pointwise

abbrev Menu (B : Type*) [Fintype B] :=
  {x : NonemptyCompacts (B → ℝ) //
    (x : Set (B → ℝ)) ⊆ Set.range (fun p : StdSimplex ℝ B => (p.weights : B → ℝ))}

noncomputable def mix {B : Type*} [Fintype B] (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (x y : Menu B) : Menu B := by
  refine ⟨(x.val ×ˢ y.val).map
    (fun p : (B → ℝ) × (B → ℝ) => α • p.1 + (1 - α) • p.2)
    (by fun_prop), ?_⟩
  rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
  obtain ⟨p', rfl⟩ := x.property hp
  obtain ⟨q', rfl⟩ := y.property hq
  refine ⟨convexCombPair α (1 - α) h0 (sub_nonneg.mpr h1) (by ring) p' q', ?_⟩
  ext b
  simp [StdSimplex.weights_convexCombPair]

/-- **Weak order, continuity and independence give an affine representation of menu
preferences.** Let `B` be a finite prize type with at least two elements. Lotteries are the
probability vectors given by the weights of `StdSimplex ℝ B`. Menus are their closed nonempty
subsets, encoded as nonempty compact sets in the finite-dimensional vector space `B → ℝ`,
with the Hausdorff topology. Compactness and closedness are equivalent for subsets of this
compact simplex; using the sup norm gives the same Hausdorff topology as the Euclidean norm.

Suppose strict preference is asymmetric and negatively transitive, both strict upper and
lower contour sets are open, and `x ≻ y` implies
`mix α x z ≻ mix α y z` for every common menu `z` and every `0 < α ≤ 1`.
The mixture contains all vectors `α • p + (1 - α) • q` with `p ∈ x` and `q ∈ y`.
Then there is one `V : Menu B → ℝ` such that `x ≻ y ↔ V x > V y` and
`V (mix α x y) = α * V x + (1 - α) * V y` for all menus and all `0 ≤ α ≤ 1`,
including both endpoints.

Source: E. Dekel, B. L. Lipman and A. Rustichini, *Temptation-driven preferences*,
Review of Economic Studies 76 (2009), 937–971, Appendix B, p. 961,
https://doi.org/10.1111/j.1467-937X.2009.00560.x. -/
theorem_wanted exists_affineRepresentation (B : Type*) [Fintype B]
    (hcard : 2 ≤ Fintype.card B) (pref : Menu B → Menu B → Prop)
    (hasymm : ∀ x y, pref x y → ¬ pref y x)
    (hnegTrans : ∀ x y z, ¬ pref x y → ¬ pref y z → ¬ pref x z)
    (hupper : ∀ x, IsOpen {y | pref y x})
    (hlower : ∀ x, IsOpen {y | pref x y})
    (hindependence : ∀ (x y z : Menu B) (α : ℝ) (h0 : 0 < α) (h1 : α ≤ 1),
      pref x y → pref (mix α h0.le h1 x z) (mix α h0.le h1 y z)) :
    ∃ V : Menu B → ℝ,
      (∀ x y, pref x y ↔ V x > V y) ∧
      (∀ (x y : Menu B) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1),
        V (mix α h0 h1 x y) = α * V x + (1 - α) * V y)

end WantedExt.Economics.MenuPreferenceRepresentationWanted
