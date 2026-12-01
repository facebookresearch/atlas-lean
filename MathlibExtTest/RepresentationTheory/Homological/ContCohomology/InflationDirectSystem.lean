/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectSystem

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectSystem`. -/

open CategoryTheory

namespace MathlibExtTest.InflationDirectSystem

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : TopRep k G)

-- Inflation from `G ⧸ U` factors through `G ⧸ V` for `V ≤ U`.
example {U V : Subgroup G} [U.Normal] [V.Normal] (h : V ≤ U) (n : ℕ) :
    ContinuousCohomology.inflationTransition A h n ≫ ContinuousCohomology.inflation V A n =
      ContinuousCohomology.inflation U A n :=
  ContinuousCohomology.inflationTransition_comp_inflation A h n

-- Three-step transitivity.
example {U V W X : Subgroup G} [U.Normal] [V.Normal] [W.Normal] [X.Normal] (h₁ : V ≤ U)
    (h₂ : W ≤ V) (h₃ : X ≤ W) (n : ℕ) :
    ContinuousCohomology.inflationTransition A h₁ n ≫
        ContinuousCohomology.inflationTransition A h₂ n ≫
          ContinuousCohomology.inflationTransition A h₃ n =
      ContinuousCohomology.inflationTransition A (h₃.trans (h₂.trans h₁)) n := by
  rw [ContinuousCohomology.inflationTransition_comp, ContinuousCohomology.inflationTransition_comp]

-- The groups `Hⁿ(G ⧸ U, A^U)` over the open normal subgroups form a direct system.
example (n : ℕ) :
    DirectedSystem
      (fun U : (OpenNormalSubgroup G)ᵒᵈ ↦
        (continuousCohomology n (A.quotientToInvariants (OrderDual.ofDual U).toSubgroup) :
          Type _))
      (fun U V h ↦ (ContinuousCohomology.inflationTransition A
        (U := (OrderDual.ofDual U).toSubgroup) (V := (OrderDual.ofDual V).toSubgroup) h n).hom) :=
  ContinuousCohomology.directedSystem_inflationTransition A n

end MathlibExtTest.InflationDirectSystem
