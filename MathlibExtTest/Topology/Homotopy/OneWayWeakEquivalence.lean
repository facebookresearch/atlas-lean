/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.OneWayWeakEquivalence
import Mathlib.Tactic

/-! Reverse-map obstructions persist with non-singleton path components. -/

noncomputable section
open CategoryTheory PathComponentSum
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped unitInterval
namespace OneWayWeakEquivalenceTest

-- The comparison over the empty space is an actual isomorphism.
example : IsIso (project (TopCat.of Empty)) :=
  (isIso_iff _).mpr fun x ↦ Empty.elim x

-- A path component sum with clopen components admits a reverse weak equivalence.
example (X : TopCat) : let S := TopCat.of (Σ c, X.pathComponentSubspace c)
    ∃ f : S ⟶ TopCat.of (Σ c, S.pathComponentSubspace c), IsWeakHomotopyEquivalence f :=
  (reverse_iff _).mpr (components_open X)

-- For every pointed space Y, even a circle, ℚ × Y has a nonopen path component.
-- Test by restricting to a rational slice, not by assuming its components are points.
example (Y : Type) [TopologicalSpace Y] (y : Y) : let X := TopCat.of (ℚ × Y)
    IsWeakHomotopyEquivalence (project X) ∧
      ¬ ∃ g : X ⟶ TopCat.of (Σ c, X.pathComponentSubspace c), IsWeakHomotopyEquivalence g := by
  intro X; refine ⟨weak_project X, fun h ↦ ?_⟩
  have opn := (reverse_iff X).mp h ((0, y) : ℚ × Y)
  have e : (fun q : ℚ ↦ (q, y)) ⁻¹' pathComponent ((0, y) : ℚ × Y) = {0} := by
    ext q; constructor
    · rintro ⟨p⟩; exact (isPreconnected_range (continuous_fst.comp p.continuous)).subsingleton
        ⟨1, congrArg Prod.fst p.target⟩ ⟨0, congrArg Prod.fst p.source⟩
    · rintro rfl; exact Joined.refl _
  exact not_isOpen_singleton (0 : ℚ) (e ▸ opn.preimage (continuous_id.prodMk continuous_const))

-- On the real line the discrete-to-usual map already fails to reflect joinedness.
example : ¬ IsWeakHomotopyEquivalence (TopCat.adj₁.counit.app (TopCat.of ℝ)) := by
  intro h; exact zero_ne_one ((discrete_weak_iff _).mp h (0 : ℝ) 1 (PathConnectedSpace.joined _ _))

end OneWayWeakEquivalenceTest
