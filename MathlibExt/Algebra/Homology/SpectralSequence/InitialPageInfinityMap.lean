/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTowerMap
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Maps of the initial-page infinity quotient

A morphism of spectral sequences maps infinite cycles and boundaries into
the corresponding target subobjects. Their cokernel map preserves the
initial-page quotient projection, identities and composition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uκ

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type uκ} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F G : SpectralSequence C c r₀}

private abbrev startMap (φ : E ⟶ F) (i : κ) :=
  (φ.hom (r₀ + (0 : ℕ)) (by omega)).f i

/-- The infinite-cycle map preserves the initial-page inclusions. -/
def initialPageCyclesInfinityMap (φ : E ⟶ F) (i : κ) :
    (initialPageCyclesInfinity E i : C) ⟶ (initialPageCyclesInfinity F i : C) := by
  let Z := initialPageCyclesInfinity E i
  let h := Z.arrow ≫ startMap φ i
  have hh : Subobject.mk (image.ι h) ≤ initialPageCyclesInfinity F i := by
    apply le_iInf
    intro k
    letI := (initialPageStage E i k).mono_incl
    letI := (initialPageStage F i k).mono_incl
    let a := Subobject.ofLEMk Z (initialPageStage E i k).incl
      (iInf_le (initialPageCycleSubobject E i) k) ≫ (initialPageStageMap φ i k).hom
    have ha : a ≫ (initialPageStage F i k).incl = h := by
      rw [Category.assoc, initialPageStageMap_incl, ← Category.assoc,
        Subobject.ofLEMk_comp]
    let T : MonoFactorisation h :=
      { I := (initialPageStage F i k).obj
        m := (initialPageStage F i k).incl
        m_mono := (initialPageStage F i k).mono_incl
        e := a
        fac := ha }
    exact Subobject.mk_le_mk_of_comm (image.lift T) (image.lift_fac T)
  exact factorThruImage h ≫ Subobject.ofMkLE (image.ι h) (initialPageCyclesInfinity F i) hh

@[reassoc]
theorem initialPageCyclesInfinityMap_arrow (φ : E ⟶ F) (i : κ) :
    initialPageCyclesInfinityMap φ i ≫ (initialPageCyclesInfinity F i).arrow =
      (initialPageCyclesInfinity E i).arrow ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f i := by
  simp only [initialPageCyclesInfinityMap, Category.assoc, Subobject.ofMkLE_arrow, image.fac]

private def finiteBoundaryMap (φ : E ⟶ F) (i : κ) (k : ℕ) :
    kernel (initialPageStage E i k).proj ⟶ (initialPageBoundariesInfinity F i : C) := by
  letI := (initialPageStage F i k).mono_incl
  exact kernel.map (initialPageStage E i k).proj (initialPageStage F i k).proj
      (initialPageStageMap φ i k).hom (φ.hom (r₀ + (k : ℤ)) (by omega)).f i
      (initialPageStageMap_proj φ i k).symm ≫
    Subobject.ofMkLE (kernel.ι (initialPageStage F i k).proj ≫ (initialPageStage F i k).incl)
      (initialPageBoundariesInfinity F i)
      (le_iSup (initialPageBoundarySubobject F i) k)

@[reassoc]
private theorem finiteBoundaryMap_arrow (φ : E ⟶ F) (i : κ) (k : ℕ) :
    finiteBoundaryMap φ i k ≫ (initialPageBoundariesInfinity F i).arrow =
      kernel.ι (initialPageStage E i k).proj ≫ (initialPageStage E i k).incl ≫ startMap φ i := by
  simp only [finiteBoundaryMap, Category.assoc, Subobject.ofMkLE_arrow,
    kernel.map, kernel.lift_ι_assoc, initialPageStageMap_incl]

/-- Infinite boundaries map through their original initial-page inclusions. -/
def initialPageBoundariesInfinityMap (φ : E ⟶ F) (i : κ) :
    (initialPageBoundariesInfinity E i : C) ⟶ (initialPageBoundariesInfinity F i : C) := by
  let B := initialPageBoundariesInfinity F i
  let d := startMap φ i ≫ cokernel.π B.arrow
  have h : initialPageBoundariesInfinity E i ≤ Subobject.mk (kernel.ι d) := by
    apply iSup_le
    intro k
    letI := (initialPageStage E i k).mono_incl
    have hk : (kernel.ι (initialPageStage E i k).proj ≫ (initialPageStage E i k).incl) ≫ d = 0 := by
      simp only [d, Category.assoc]
      rw [← finiteBoundaryMap_arrow_assoc, cokernel.condition, comp_zero]
    exact Subobject.mk_le_mk_of_comm (kernel.lift d _ hk) (kernel.lift_ι _ _ _)
  let a := Subobject.ofLEMk (initialPageBoundariesInfinity E i) (kernel.ι d) h
  have ha : (initialPageBoundariesInfinity E i).arrow ≫ d = 0 := by
    rw [← Subobject.ofLEMk_comp h, Category.assoc, kernel.condition, comp_zero]
  exact Abelian.monoLift B.arrow
    ((initialPageBoundariesInfinity E i).arrow ≫ startMap φ i) (by simpa only [Category.assoc] using ha)

@[reassoc]
theorem initialPageBoundariesInfinityMap_arrow (φ : E ⟶ F) (i : κ) :
    initialPageBoundariesInfinityMap φ i ≫ (initialPageBoundariesInfinity F i).arrow =
      (initialPageBoundariesInfinity E i).arrow ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f i :=
  Abelian.monoLift_comp _ _ _

/-- The map on the initial-page infinity quotients. -/
def initialPageInfinityMap (φ : E ⟶ F) (i : κ) : initialPageInfinity E i ⟶ initialPageInfinity F i :=
  cokernel.map
    (Subobject.ofLE (initialPageBoundariesInfinity E i) (initialPageCyclesInfinity E i)
      (initialPageBoundariesInfinity_le_cycles E i))
    (Subobject.ofLE (initialPageBoundariesInfinity F i) (initialPageCyclesInfinity F i)
      (initialPageBoundariesInfinity_le_cycles F i))
    (initialPageBoundariesInfinityMap φ i) (initialPageCyclesInfinityMap φ i) (by
      apply (cancel_mono (initialPageCyclesInfinity F i).arrow).1
      simp only [Category.assoc, initialPageCyclesInfinityMap_arrow,
        Subobject.ofLE_arrow_assoc, Subobject.ofLE_arrow, initialPageBoundariesInfinityMap_arrow])

@[reassoc]
theorem initialPageInfinityMap_π (φ : E ⟶ F) (i : κ) :
    cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity E i) (initialPageCyclesInfinity E i)
        (initialPageBoundariesInfinity_le_cycles E i)) ≫ initialPageInfinityMap φ i =
      initialPageCyclesInfinityMap φ i ≫
        cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity F i) (initialPageCyclesInfinity F i)
          (initialPageBoundariesInfinity_le_cycles F i)) :=
  cokernel.π_desc _ _ _

@[simp]
theorem initialPageCyclesInfinityMap_id (E : SpectralSequence C c r₀) (i : κ) :
    initialPageCyclesInfinityMap (𝟙 E) i = 𝟙 _ := by
  apply (cancel_mono (initialPageCyclesInfinity E i).arrow).1
  simp only [initialPageCyclesInfinityMap_arrow, id_hom, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

@[reassoc]
theorem initialPageCyclesInfinityMap_comp (φ : E ⟶ F) (ψ : F ⟶ G) (i : κ) :
    initialPageCyclesInfinityMap (φ ≫ ψ) i =
      initialPageCyclesInfinityMap φ i ≫ initialPageCyclesInfinityMap ψ i := by
  apply (cancel_mono (initialPageCyclesInfinity G i).arrow).1
  simp only [Category.assoc, initialPageCyclesInfinityMap_arrow,
    initialPageCyclesInfinityMap_arrow_assoc, comp_hom, HomologicalComplex.comp_f]

@[simp]
theorem initialPageInfinityMap_id (E : SpectralSequence C c r₀) (i : κ) :
    initialPageInfinityMap (𝟙 E) i = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity E i)
    (initialPageCyclesInfinity E i) (initialPageBoundariesInfinity_le_cycles E i)))).1
  simp only [initialPageInfinityMap_π, initialPageCyclesInfinityMap_id,
    Category.id_comp, Category.comp_id]

@[reassoc]
theorem initialPageInfinityMap_comp (φ : E ⟶ F) (ψ : F ⟶ G) (i : κ) :
    initialPageInfinityMap (φ ≫ ψ) i = initialPageInfinityMap φ i ≫ initialPageInfinityMap ψ i := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity E i)
    (initialPageCyclesInfinity E i) (initialPageBoundariesInfinity_le_cycles E i)))).1
  simp only [Category.assoc, initialPageInfinityMap_π, initialPageInfinityMap_π_assoc,
    initialPageCyclesInfinityMap_comp]

end CategoryTheory.SpectralSequence
