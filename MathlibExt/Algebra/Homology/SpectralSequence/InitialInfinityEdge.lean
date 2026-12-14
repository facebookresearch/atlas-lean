/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageInfinityMap

/-!
# The genuine infinity edge when incoming boundaries vanish

Infinite cycles include into each original recursive stage. If the actual
infinite-boundary object is zero, the stage projection descends through the
original infinity cokernel. This yields a map to the actual finite page and
retains its quotient projection and arbitrary spectral-sequence naturality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uκ

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] {κ : Type uκ} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F : SpectralSequence C c r₀}

/-- Infinite cycles lift through the original monic inclusion of stage `k`. -/
def initialInfinityStageLift (E : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    (initialPageCyclesInfinity E i : C) ⟶ (initialPageStage E i k).obj := by
  letI := (initialPageStage E i k).mono_incl
  exact Subobject.ofLEMk (initialPageCyclesInfinity E i) (initialPageStage E i k).incl
    (iInf_le (initialPageCycleSubobject E i) k)

/-- The lift retains the original inclusion into the start page. -/
@[reassoc]
theorem initialInfinityStageLift_incl (E : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    initialInfinityStageLift E i k ≫ (initialPageStage E i k).incl =
      (initialPageCyclesInfinity E i).arrow := by
  letI := (initialPageStage E i k).mono_incl
  exact Subobject.ofLEMk_comp _

/-- The monic stage lifts commute with the actual recursive stage map. -/
@[reassoc]
theorem initialInfinityStageLift_naturality (φ : E ⟶ F) (i : κ) (k : ℕ) :
    initialPageCyclesInfinityMap φ i ≫ initialInfinityStageLift F i k =
      initialInfinityStageLift E i k ≫ (initialPageStageMap φ i k).hom := by
  letI := (initialPageStage F i k).mono_incl
  apply (cancel_mono (initialPageStage F i k).incl).1
  simp only [Category.assoc, initialInfinityStageLift_incl,
    initialPageCyclesInfinityMap_arrow, initialPageStageMap_incl,
    initialInfinityStageLift_incl_assoc]

/-- Zero incoming infinity boundaries let the actual stage projection
descend to the genuine infinity quotient. -/
def initialInfinityEdge (E : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (hB : IsZero (initialPageBoundariesInfinity E i : C)) :
    initialPageInfinity E i ⟶ (E.page (r₀ + k) (by omega)).X i :=
  cokernel.desc _ (initialInfinityStageLift E i k ≫ (initialPageStage E i k).proj)
    (hB.eq_of_src _ _)

/-- The edge is determined by the original infinity quotient projection. -/
@[reassoc]
theorem initialInfinityEdge_π (E : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (hB : IsZero (initialPageBoundariesInfinity E i : C)) :
    cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity E i)
        (initialPageCyclesInfinity E i) (initialPageBoundariesInfinity_le_cycles E i)) ≫
      initialInfinityEdge E i k hB =
        initialInfinityStageLift E i k ≫ (initialPageStage E i k).proj :=
  cokernel.π_desc _ _ _

/-- The descended edge commutes with every native sequence morphism. -/
@[reassoc]
theorem initialInfinityEdge_naturality (φ : E ⟶ F) (i : κ) (k : ℕ)
    (hE : IsZero (initialPageBoundariesInfinity E i : C))
    (hF : IsZero (initialPageBoundariesInfinity F i : C)) :
    initialPageInfinityMap φ i ≫ initialInfinityEdge F i k hF =
      initialInfinityEdge E i k hE ≫ (φ.hom (r₀ + k) (by omega)).f i := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity E i)
    (initialPageCyclesInfinity E i) (initialPageBoundariesInfinity_le_cycles E i)))).1
  simp only [Category.assoc, initialPageInfinityMap_π_assoc,
    initialInfinityEdge_π, initialInfinityEdge_π_assoc]
  rw [← Category.assoc, initialInfinityStageLift_naturality, Category.assoc,
    initialPageStageMap_proj]

end CategoryTheory.SpectralSequence
