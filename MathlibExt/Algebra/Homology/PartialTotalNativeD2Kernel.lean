/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalFiveTermStageMaps
public import MathlibExt.Algebra.Homology.PartialTotalEndpointVanishing

/-!
# The native page-two to page-three kernel coordinate

The omitted finite upper interval is zero in the relevant total degree.
The native upper map in the 2-to-3 HomologyData is therefore an actual
isomorphism. Its inverse and the native lower map give the same kernel
inclusion used by the five-term sequence.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "X" => B.partialTotalSpectralObject
local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local notation "S" => X.spectralSequence core
local notation "c₂" => ComplexShape.spectralSequenceNat (-2, 1)

/-- A finite omitted upper interval is zero once its initial stage contains the total degree. -/
lemma isZero_partialTotalSpectralObjectHObj_finite_of_le
    (p p' n : ℕ) (hpp' : p ≤ p') (hn : n ≤ p) :
    IsZero ((X.H (-(n : ℤ))).obj
      (mk₁ (homOfLE (show ((p : ℤ) : EInt) ≤ ((p' : ℤ) : EInt) by exact_mod_cast hpp')))) := by
  let F := B.partialTotalCochainFiltration
  let f := F.map (homOfLE (show ((p : ℤ) : EInt) ≤ ((p' : ℤ) : EInt) by exact_mod_cast hpp'))
  let g := F.map (homOfLE (le_top : ((p : ℤ) : EInt) ≤ ⊤))
  let h := F.map (homOfLE (le_top : ((p' : ℤ) : EInt) ≤ ⊤))
  have hfg : f ≫ h = g := by
    rw [← F.map_comp]
    congr 1
    subsingleton
  letI : Mono g := B.partialTotalStageToTop_mono p
  letI : Mono f := {
    left_cancellation := fun a b hab => by
      apply (cancel_mono g).1
      simpa only [← hfg, Category.assoc] using congrArg (fun k => k ≫ h) hab }
  letI : IsIso (g.f (-(n : ℤ))) := B.partialTotalStageToTop_f_isIso p n hn
  letI : IsIso (h.f (-(n : ℤ))) := B.partialTotalStageToTop_f_isIso p' n (hn.trans hpp')
  have hcomp : f.f (-(n : ℤ)) ≫ h.f (-(n : ℤ)) = g.f (-(n : ℤ)) :=
    HomologicalComplex.congr_hom hfg (-(n : ℤ))
  have hf : f.f (-(n : ℤ)) = g.f (-(n : ℤ)) ≫ inv (h.f (-(n : ℤ))) := by
    apply (cancel_mono (h.f (-(n : ℤ)))).1
    rw [hcomp]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  letI : IsIso (f.f (-(n : ℤ))) := by rw [hf]; infer_instance
  exact (CochainComplex.mappingCone.isZero_homology_of_mono_of_epi_f f (-(n : ℤ))).of_iso
    (B.partialTotalSpectralObjectHObjIso (-(n : ℤ))
      (show ((p : ℤ) : EInt) ≤ ((p' : ℤ) : EInt) by exact_mod_cast hpp'))

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The actual native HomologyData of the same 2-to-3 transition at the transgression source. -/
def partialTotalD2NativeHomologyData :
    ((S.page 2).sc' (c₂.prev (2, 0)) (2, 0) (c₂.next (2, 0))).HomologyData :=
  X.spectralSequenceHomologyData core 2 3 (by decide) (by decide)
    (c₂.prev (2, 0)) (2, 0) (c₂.next (2, 0)) rfl rfl
    (-1 : EInt) (0 : EInt) (1 : EInt) (2 : EInt) (3 : EInt) (4 : EInt)
    rfl rfl rfl rfl rfl rfl (-3) (-2) (-1) rfl (by decide) (by decide)

def partialTotalD2PageTwoRawIso :
    (S.page 2).X (2, 0) ≅
      X.E (homOfLE (show (0 : EInt) ≤ 1 by decide))
        (homOfLE (show (1 : EInt) ≤ 2 by decide))
        (homOfLE (show (2 : EInt) ≤ 3 by decide)) (-3) (-2) (-1) (by decide) (by decide) :=
  X.spectralSequencePageXIso core 2 (by decide) (2, 0) 0 1 2 3 rfl rfl rfl rfl
    (-3) (-2) (-1) rfl (by decide) (by decide)

def partialTotalD2PageThreeRawIso :
    (S.page 3).X (2, 0) ≅
      X.E (homOfLE (show (-1 : EInt) ≤ 1 by decide))
        (homOfLE (show (1 : EInt) ≤ 2 by decide))
        (homOfLE (show (2 : EInt) ≤ 4 by decide)) (-3) (-2) (-1) (by decide) (by decide) :=
  X.spectralSequencePageXIso core 3 (by decide) (2, 0) (-1) 1 2 4 rfl rfl rfl rfl
    (-3) (-2) (-1) rfl (by decide) (by decide)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
lemma partialTotalD2Native_left_i :
    (B.partialTotalD2NativeHomologyData).left.i =
      X.mapFourδ₁Toδ₀' (-1 : EInt) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (-3) (-2) (-1) (by decide) (by decide) ≫ (B.partialTotalD2PageTwoRawIso).inv := rfl

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
lemma partialTotalD2Native_left_π :
    (B.partialTotalD2NativeHomologyData).left.π =
      X.mapFourδ₄Toδ₃' (-1 : EInt) 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
        (-3) (-2) (-1) (by decide) (by decide) := rfl

instance partialTotalD2Native_left_π_isIso : IsIso (B.partialTotalD2NativeHomologyData).left.π := by
  rw [B.partialTotalD2Native_left_π]
  have h := B.isZero_partialTotalSpectralObjectHObj_finite_of_le 3 4 3 (by decide) (le_refl 3)
  exact (X.isoMapFourδ₄Toδ₃' (-1 : EInt) 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (-3) (-2) (-1) h
      (by decide) (by decide)).isIso_hom

private lemma d2Native_successor_iso :
    (S.iso 2 3 (2, 0)).hom =
      (B.partialTotalD2NativeHomologyData).left.homologyIso.hom ≫ (B.partialTotalD2PageThreeRawIso).inv := by
  have h := X.spectralSequence_iso core 2 3 (by decide) (by decide)
    (c₂.prev (2, 0)) (2, 0) (c₂.next (2, 0)) rfl rfl
    (-1 : EInt) 0 1 2 3 4 rfl rfl rfl rfl rfl rfl (-3) (-2) (-1) rfl (by decide) (by decide)
  simpa only [Iso.trans_hom, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_hom, Category.id_comp] using congrArg Iso.hom h

/-- The actual native d2-kernel inclusion uses the same 2-to-3 HomologyData projection and inclusion. -/
@[reassoc]
lemma partialTotalD2KernelInclusion_native :
    CategoryTheory.SpectralSequence.firstQuadrantD2KernelInclusion S =
      (B.partialTotalD2PageThreeRawIso).hom ≫
        (asIso (B.partialTotalD2NativeHomologyData).left.π).inv ≫
          (B.partialTotalD2NativeHomologyData).left.i := by
  let D := B.partialTotalD2NativeHomologyData
  let P := CategoryTheory.SpectralSequence.firstQuadrantD2SourceHomologyIso S
  have hπ : D.left.π = D.left.cyclesIso.inv ≫ P.hom ≫ D.left.homologyIso.hom := by
    apply (cancel_mono D.left.homologyIso.inv).1
    rw [D.left.π_comp_homologyIso_inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hproject : D.left.π ≫ (B.partialTotalD2PageThreeRawIso).inv =
      D.left.cyclesIso.inv ≫ P.hom ≫ (S.iso 2 3 (2, 0)).hom := by
    rw [hπ, B.d2Native_successor_iso]
    simp only [Category.assoc]
  apply (cancel_epi (D.left.π ≫ (B.partialTotalD2PageThreeRawIso).inv)).1
  have hright : (D.left.π ≫ (B.partialTotalD2PageThreeRawIso).inv) ≫
      ((B.partialTotalD2PageThreeRawIso).hom ≫ (asIso D.left.π).inv ≫ D.left.i) = D.left.i := by
    simp only [asIso_inv, Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
  rw [hright]
  rw [hproject, CategoryTheory.SpectralSequence.firstQuadrantD2KernelInclusion_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [D.left.cyclesIso_inv_comp_iCycles]

end HomologicalComplex₂
