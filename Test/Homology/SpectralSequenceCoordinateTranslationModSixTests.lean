/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeZeroDifferentialInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityModSixTests
public import Mathlib.Algebra.Homology.Single
import Mathlib.Tactic

/-! # A shifted nonzero Mod6 coefficient on actual cohomological native pages

The pole at `(0,0)` is translated to arbitrary integer coordinates. Multiplication
by two remains nonzero and kills the original nonzero class represented by three.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CategoryTheory.SpectralSequence.CoordinateTranslationModSix

open Category Limits HomologicalComplex

abbrev C := NativeInfinityModSix.C
abbrev coefficient := NativeInfinityModSix.coefficient

/-- The original single-pole complex has the actual `r`-th cohomological shape. -/
def originalPage (r : ℤ) : HomologicalComplex C (ComplexShape.up' (r, 1 - r)) :=
  (HomologicalComplex.single C (ComplexShape.up' (r, 1 - r)) (0 : ℤ × ℤ)).obj coefficient

/-- Homology of an original zero-differential page is its literal component. -/
def originalHomologyIso (r : ℤ) (p : ℤ × ℤ) :
    (originalPage r).homology p ≅ (originalPage r).X p := by
  letI : IsIso ((originalPage r).iCycles p) :=
    ((originalPage r).sc p).isIso_iCycles (by rfl)
  letI : IsIso ((originalPage r).homologyπ p) :=
    ((originalPage r).sc p).isIso_homologyπ (by rfl)
  exact (asIso ((originalPage r).homologyπ p)).symm ≪≫ asIso ((originalPage r).iCycles p)

/-- Original page components are independent of the page's differential shape. -/
def originalPageXIso (r r' : ℤ) (p : ℤ × ℤ) :
    (originalPage r).X p ≅ (originalPage r').X p := Iso.refl _

/-- The native successor charts are computed from original single-pole homology. -/
def originalSequence : E₂CohomologicalSpectralSequence C where
  page r _ := originalPage r
  iso r r' p _ _ := originalHomologyIso r p ≪≫ originalPageXIso r r' p

/-- The original noninvertible coefficient transformation is scalar multiplication by two. -/
def originalTwoMap : originalSequence ⟶ originalSequence where
  hom r _ := (2 : ℤ) • 𝟙 (originalPage r)
  comm r r' p _ _ := by
    have h : homologyMap ((2 : ℤ) • 𝟙 (originalPage r)) p =
        (2 : ℤ) • 𝟙 ((originalPage r).homology p) := by
      change (homologyFunctor C (ComplexShape.up' (r, 1 - r)) p).map
        ((2 : ℤ) • 𝟙 (originalPage r)) = _
      rw [Functor.map_zsmul, Functor.map_id]
    rw [h]
    change ((2 : ℤ) • 𝟙 _) ≫ _ = _ ≫ ((2 : ℤ) • 𝟙 _)
    simp only [zsmul_comp, comp_zsmul, Category.id_comp, Category.comp_id]

/-- The original genuine infinity page is the nonzero coefficient module. -/
def originalInfinityReadout : nativeInfinityPage originalSequence (0 : ℤ × ℤ) ≅ coefficient :=
  nativeInfinityIsoOfZeroDifferentials originalSequence 0
    (fun _ _ => rfl) (fun _ _ => rfl) ≪≫
      HomologicalComplex.singleObjXSelf (ComplexShape.up' (2, -1)) 0 coefficient

theorem originalInfinityTwoMap_readout :
    nativeInfinityMap originalTwoMap (0 : ℤ × ℤ) ≫ originalInfinityReadout.hom =
      originalInfinityReadout.hom ≫ NativeInfinityModSix.scalarTwo := by
  let e := nativeInfinityIsoOfZeroDifferentials originalSequence (0 : ℤ × ℤ)
    (fun _ _ => rfl) (fun _ _ => rfl)
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.up' (2, -1)) 0 coefficient
  have h := nativeInfinityIsoOfZeroDifferentials_naturality originalSequence (0 : ℤ × ℤ)
    (fun _ _ => rfl) (fun _ _ => rfl) originalTwoMap
    (fun _ _ => rfl) (fun _ _ => rfl)
  change nativeInfinityMap originalTwoMap 0 ≫ (e.hom ≫ s.hom) =
    (e.hom ≫ s.hom) ≫ NativeInfinityModSix.scalarTwo
  rw [← Category.assoc, h, Category.assoc]
  change e.hom ≫ (((2 : ℤ) • 𝟙 _) ≫ s.hom) =
    (e.hom ≫ s.hom) ≫ ((2 : ℤ) • 𝟙 coefficient)
  simp only [Category.assoc, zsmul_comp, comp_zsmul, Category.id_comp, Category.comp_id]

/-- The same original sequence translated to an arbitrary integer pole. -/
def shiftedSequence (t : ℤ × ℤ) : E₂CohomologicalSpectralSequence C :=
  coordinateTranslate originalSequence t

def shiftedTwoMap (t : ℤ × ℤ) : shiftedSequence t ⟶ shiftedSequence t :=
  coordinateTranslateMap originalTwoMap t

/-- The shifted infinity coordinate reads the same original nonzero module. -/
def shiftedInfinityReadout (t : ℤ × ℤ) : nativeInfinityPage (shiftedSequence t) t ≅ coefficient :=
  coordinateTranslateInfinityIso originalSequence t t ≪≫
    eqToIso (by rw [sub_self]) ≪≫ originalInfinityReadout

theorem shiftedInfinityTwoMap_readout (t : ℤ × ℤ) :
    nativeInfinityMap (shiftedTwoMap t) t ≫ (shiftedInfinityReadout t).hom =
      (shiftedInfinityReadout t).hom ≫ NativeInfinityModSix.scalarTwo := by
  dsimp [shiftedInfinityReadout, shiftedTwoMap]
  rw [← Category.assoc, coordinateTranslateInfinityIso_naturality]
  simp only [sub_self, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.assoc, originalInfinityTwoMap_readout]

theorem shiftedInfinityTwoMap_conjugate (t : ℤ × ℤ) :
    (shiftedInfinityReadout t).inv ≫ nativeInfinityMap (shiftedTwoMap t) t ≫
        (shiftedInfinityReadout t).hom = NativeInfinityModSix.scalarTwo := by
  rw [shiftedInfinityTwoMap_readout, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The nonidentity transformed map stays nonzero at every translated pole. -/
theorem shiftedInfinityTwoMap_ne_zero (t : ℤ × ℤ) :
    nativeInfinityMap (shiftedTwoMap t) t ≠ 0 := by
  intro h
  have hc := shiftedInfinityTwoMap_conjugate t
  rw [h, comp_zero, zero_comp] at hc
  exact NativeInfinityModSix.scalarTwo_ne_zero hc.symm

/-- The original nonzero three-torsion remains in the kernel after coordinate translation. -/
theorem shiftedInfinityTwoMap_not_mono (t : ℤ × ℤ) :
    ¬ Mono (nativeInfinityMap (shiftedTwoMap t) t) := by
  intro h
  letI := h
  have hs : Mono NativeInfinityModSix.scalarTwo := by
    rw [← shiftedInfinityTwoMap_conjugate t]
    infer_instance
  exact NativeInfinityModSix.scalarTwo_not_mono hs

theorem shiftedInfinityTwoMap_not_isIso (t : ℤ × ℤ) :
    ¬ IsIso (nativeInfinityMap (shiftedTwoMap t) t) := by
  intro h
  letI := h
  exact shiftedInfinityTwoMap_not_mono t (inferInstance : Mono _)

/-- A genuine shifted infinity class, expressed by its original module representative. -/
def shiftedClass (t : ℤ × ℤ) (x : ZMod 6) : nativeInfinityPage (shiftedSequence t) t :=
  (shiftedInfinityReadout t).inv.hom x

@[simp]
theorem shiftedClass_readout (t : ℤ × ℤ) (x : ZMod 6) :
    (shiftedInfinityReadout t).hom.hom (shiftedClass t x) = x := by
  have h := congrArg (fun f : coefficient ⟶ coefficient => f.hom x)
    (shiftedInfinityReadout t).inv_hom_id
  exact h

/-- The shifted class represented by one maps to the original nonzero class represented by two. -/
theorem shifted_class_one_maps_two (t : ℤ × ℤ) :
    (shiftedInfinityReadout t).hom.hom
      ((nativeInfinityMap (shiftedTwoMap t) t).hom (shiftedClass t 1)) = (2 : ZMod 6) := by
  have h := congrArg (fun f => f.hom (shiftedClass t 1))
    (shiftedInfinityTwoMap_readout t)
  change (shiftedInfinityReadout t).hom.hom
      ((nativeInfinityMap (shiftedTwoMap t) t).hom (shiftedClass t 1)) =
    NativeInfinityModSix.scalarTwo.hom
      ((shiftedInfinityReadout t).hom.hom (shiftedClass t 1)) at h
  simpa only [shiftedClass_readout] using h

/-- The original class represented by three remains nonzero in the shifted infinity page. -/
theorem shifted_class_three_ne_zero (t : ℤ × ℤ) : shiftedClass t 3 ≠ 0 := by
  intro h
  have h₃ := shiftedClass_readout t 3
  rw [h, map_zero] at h₃
  exact (by decide : (3 : ZMod 6) ≠ 0) h₃.symm

/-- The nonzero shifted class represented by three is killed by the actual native map. -/
theorem shifted_class_three_killed (t : ℤ × ℤ) :
    (nativeInfinityMap (shiftedTwoMap t) t).hom (shiftedClass t 3) = 0 := by
  have hi := (ModuleCat.mono_iff_injective (shiftedInfinityReadout t).hom).1
    (inferInstance : Mono (shiftedInfinityReadout t).hom)
  apply hi
  have h := congrArg (fun f => f.hom (shiftedClass t 3))
    (shiftedInfinityTwoMap_readout t)
  change (shiftedInfinityReadout t).hom.hom
      ((nativeInfinityMap (shiftedTwoMap t) t).hom (shiftedClass t 3)) =
    NativeInfinityModSix.scalarTwo.hom
      ((shiftedInfinityReadout t).hom.hom (shiftedClass t 3)) at h
  simpa only [shiftedClass_readout, map_zero] using h

end CategoryTheory.SpectralSequence.CoordinateTranslationModSix
