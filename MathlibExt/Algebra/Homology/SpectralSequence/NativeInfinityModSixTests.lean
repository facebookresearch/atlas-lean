/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeZeroDifferentialInfinity
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic

/-! # A nonzero nonmonic coefficient map on a genuine native infinity page -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.SpectralSequence.NativeInfinityModSix

abbrev C := ModuleCat.{0} ℤ

def coefficient : C := ModuleCat.of ℤ (ZMod 6)

def originalComplex : CochainComplex C ℕ :=
  (HomologicalComplex.single C (.up ℕ) 0).obj coefficient

/-- The actual native homology of this fixed original single complex. -/
def originalHomologyReadout (i : ℕ) : originalComplex.homology i ≅ originalComplex.X i := by
  letI : IsIso (originalComplex.iCycles i) := (originalComplex.sc i).isIso_iCycles (by rfl)
  letI : IsIso (originalComplex.homologyπ i) := (originalComplex.sc i).isIso_homologyπ (by rfl)
  exact (asIso (originalComplex.homologyπ i)).symm ≪≫ asIso (originalComplex.iCycles i)

/-- The native spectral sequence uses the original single complex and its computed homology. -/
def originalSequence : SpectralSequence C (fun _ => ComplexShape.up ℕ) 0 where
  page _ _ := originalComplex
  iso _ _ i _ _ := originalHomologyReadout i

def scalarTwo : coefficient ⟶ coefficient := (2 : ℤ) • 𝟙 _

/-- Multiplication by two on every original native page. -/
def originalTwoMap : originalSequence ⟶ originalSequence where
  hom _ _ := (2 : ℤ) • 𝟙 originalComplex
  comm _ _ i _ _ := by
    have h : homologyMap ((2 : ℤ) • 𝟙 originalComplex) i =
        (2 : ℤ) • 𝟙 (originalComplex.homology i) := by
      change (homologyFunctor C (.up ℕ) i).map ((2 : ℤ) • 𝟙 originalComplex) = _
      rw [Functor.map_zsmul, Functor.map_id]
    rw [h]
    change ((2 : ℤ) • 𝟙 (originalComplex.homology i)) ≫ (originalHomologyReadout i).hom =
      (originalHomologyReadout i).hom ≫ ((2 : ℤ) • 𝟙 (originalComplex.X i))
    simp only [zsmul_comp, comp_zsmul, Category.id_comp, Category.comp_id]

/-- The genuine infinity page is read in the original coefficient module by the
earned zero-differential identification and the actual native single-coordinate chart. -/
def infinityReadout : nativeInfinityPage originalSequence 0 ≅ coefficient :=
  nativeInfinityIsoOfZeroDifferentials originalSequence 0 (fun _ _ => rfl) (fun _ _ => rfl) ≪≫
    HomologicalComplex.singleObjXSelf (.up ℕ) 0 coefficient

/-- The actual infinity map has the same nonidentity coefficient as the original page maps. -/
theorem infinityTwoMap_readout :
    nativeInfinityMap originalTwoMap 0 ≫ infinityReadout.hom = infinityReadout.hom ≫ scalarTwo := by
  let e := nativeInfinityIsoOfZeroDifferentials originalSequence 0
    (fun _ _ => rfl) (fun _ _ => rfl)
  let s := HomologicalComplex.singleObjXSelf (.up ℕ) 0 coefficient
  have h := nativeInfinityIsoOfZeroDifferentials_naturality originalSequence 0
    (fun _ _ => rfl) (fun _ _ => rfl) originalTwoMap (fun _ _ => rfl) (fun _ _ => rfl)
  change nativeInfinityMap originalTwoMap 0 ≫ (e.hom ≫ s.hom) = (e.hom ≫ s.hom) ≫ scalarTwo
  rw [← Category.assoc, h, Category.assoc]
  change e.hom ≫ (((2 : ℤ) • 𝟙 (originalComplex.X 0)) ≫ s.hom) =
    (e.hom ≫ s.hom) ≫ ((2 : ℤ) • 𝟙 coefficient)
  simp only [Category.assoc, zsmul_comp, comp_zsmul, Category.id_comp, Category.comp_id]

theorem infinityTwoMap_conjugate :
    infinityReadout.inv ≫ nativeInfinityMap originalTwoMap 0 ≫ infinityReadout.hom = scalarTwo := by
  rw [infinityTwoMap_readout, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem scalarTwo_ne_zero : scalarTwo ≠ 0 := by
  intro h
  have h₁ := congrArg (fun f : coefficient ⟶ coefficient => f.hom (1 : ZMod 6)) h
  change (2 : ZMod 6) = 0 at h₁
  exact (by decide : (2 : ZMod 6) ≠ 0) h₁

theorem scalarTwo_not_mono : ¬ Mono scalarTwo := by
  intro h
  have hi := (ModuleCat.mono_iff_injective scalarTwo).1 h
  have h₃ : (3 : ZMod 6) = 0 := hi (by decide : scalarTwo (3 : ZMod 6) = scalarTwo 0)
  exact (by decide : (3 : ZMod 6) ≠ 0) h₃

/-- The native infinity coefficient map is nonzero, as detected in the original module. -/
theorem infinityTwoMap_ne_zero : nativeInfinityMap originalTwoMap 0 ≠ 0 := by
  intro h
  have hc := infinityTwoMap_conjugate
  rw [h, comp_zero, zero_comp] at hc
  exact scalarTwo_ne_zero hc.symm

/-- The native infinity coefficient map is not monic: the original nonzero three-torsion is
killed. -/
theorem infinityTwoMap_not_mono : ¬ Mono (nativeInfinityMap originalTwoMap 0) := by
  intro h
  letI := h
  have h₂ : Mono scalarTwo := by
    rw [← infinityTwoMap_conjugate]
    infer_instance
  exact scalarTwo_not_mono h₂

/-- The actual nonzero native infinity map is not an isomorphism. -/
theorem infinityTwoMap_not_isIso : ¬ IsIso (nativeInfinityMap originalTwoMap 0) := by
  intro h
  letI := h
  exact infinityTwoMap_not_mono (inferInstance : Mono (nativeInfinityMap originalTwoMap 0))

end CategoryTheory.SpectralSequence.NativeInfinityModSix
