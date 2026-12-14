/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject

/-!
# The truncation spectral sequence of the bounded-below right-derived functor

For an additive functor `F : C ⥤ D`, apply `RF` and cohomology to the canonical
truncation spectral object of `K : D⁺(C)`. The resulting sequence is indexed by
`ℤ × ℤ`, starts at page two, and has differential of degree `(r, 1-r)`.
The full interval is `K` itself, so the total abutment object is the actual
cohomology of `RF(K)`.

The same spectral object is used for arbitrary bounded-below inputs, for
connective first-quadrant inputs, and for the Grothendieck specialization
`K = RG(X[0])`. No page, differential, or convergence certificate is supplied.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits ComposableArrows
open CategoryTheory.Abelian.SpectralObject
open SpectralSequenceDataCore

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The actual truncation triangles, mapped by the native `RF` and cohomology. -/
noncomputable def rightDerivedFunctorPlusSpectralObjectFunctor :
    DerivedCategory.Plus C ⥤ Abelian.SpectralObject D EInt :=
  DerivedCategory.Plus.TStructure.t.spectralObjectFunctor ⋙
    F.rightDerivedFunctorPlus.mapTriangulatedSpectralObject EInt ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.Plus.homologyFunctor D 0) EInt

/-- The constructed spectral object of a bounded-below derived object. -/
noncomputable abbrev rightDerivedFunctorPlusSpectralObject (K : DerivedCategory.Plus C) :
    Abelian.SpectralObject D EInt :=
  F.rightDerivedFunctorPlusSpectralObjectFunctor.obj K

/-- The interval objects, in the actual total cohomological degree. -/
theorem rightDerivedFunctorPlusSpectralObject_H_obj (K : DerivedCategory.Plus C) (n : ℤ)
    (i j : EInt) (hij : i ≤ j) :
    ((F.rightDerivedFunctorPlusSpectralObject K).H n).obj (mk₁ (homOfLE hij)) =
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
            ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K))) := rfl

/-- A derived morphism gives the actual interval cohomology map, with the
original extended truncation endpoints. -/
theorem rightDerivedFunctorPlusSpectralObject_H_map
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ)
    (i j : EInt) (hij : i ≤ j) :
    ((F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).hom n).app
        (mk₁ (homOfLE hij)) =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).map
            ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).map f))) := rfl

/-- The full interval is the actual cohomology of `RF(K)`. -/
noncomputable def rightDerivedFunctorPlusSpectralObjectTotalIso
    (K : DerivedCategory.Plus C) (n : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralObject K).H n).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) :=
  Iso.refl _

private lemma eint_add_one_le_of_lt {n : ℤ} {i : EInt} (hi : (n : EInt) < i) :
    (n + 1 : EInt) ≤ i := by
  induction i using WithBotTop.rec with
  | bot => simp at hi
  | coe i =>
    simp only [WithBotTop.coe_lt_coe] at hi
    have hcoe : ((n + 1 : ℤ) : EInt) = (n : EInt) + 1 := rfl
    rw [← hcoe, WithBotTop.coe_le_coe]
    omega
  | top => exact le_top

/-- A connective input gives the native first-quadrant spectral object. -/
instance rightDerivedFunctorPlusSpectralObject_isFirstQuadrant
    (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerivedFunctorPlusSpectralObject K).IsFirstQuadrant where
  isZero₁ i j hij hj n := by
    have hz : IsZero ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K) :=
      DerivedCategory.Plus.TStructure.t.isZero_eTruncLT_obj_obj K 0 j hj
    rw [F.rightDerivedFunctorPlusSpectralObject_H_obj K n i j hij]
    exact (DerivedCategory.Plus.homologyFunctor D n).map_isZero
      (F.rightDerivedFunctorPlus.map_isZero
        ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).map_isZero hz))
  isZero₂ i j hij n hi := by
    let L := (DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
      ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K)
    let _ : L.IsGE (n + 1) :=
      DerivedCategory.Plus.TStructure.t.isGE_eTruncGE_obj_obj (n + 1) i
        (eint_add_one_le_of_lt hi) _
    rw [F.rightDerivedFunctorPlusSpectralObject_H_obj K n i j hij]
    exact F.isZero_rightDerivedFunctorPlus_homology_of_lt L (n + 1) n (by omega)

/-- The single native integer-indexed spectral sequence used throughout the
bounded-below and Grothendieck constructions. -/
noncomputable def rightDerivedFunctorPlusSpectralSequence (K : DerivedCategory.Plus C) :
    CategoryTheory.SpectralSequence D
      (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2 :=
  (F.rightDerivedFunctorPlusSpectralObject K).spectralSequence coreE₂Cohomological

/-- Page two is obtained by applying `RF` to the actual length-one truncation. -/
noncomputable def rightDerivedFunctorPlusSpectralSequenceE2IntervalIso
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (p, q) ≅
      (DerivedCategory.Plus.homologyFunctor D (p + q)).obj
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.TStructure.t.truncGELT q (q + 1)).obj K)) :=
  (F.rightDerivedFunctorPlusSpectralObject K).spectralSequenceFirstPageXIso
    coreE₂Cohomological (p, q) (q : EInt) ((q + 1 : ℤ) : EInt)
    (coreE₂Cohomological_i₁ (p, q)).symm
    (coreE₂Cohomological_i₂ (p, q)).symm
    (p + q) (coreE₂Cohomological_deg (p, q)).symm

/-- The length-one truncation is canonically its cohomology object in
degree `q`; the shift comparison then leaves only the outer degree `p`. -/
noncomputable def rightDerivedFunctorPlusSpectralSequenceE2SingleIso
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (p, q) ≅
      (DerivedCategory.Plus.homologyFunctor D p).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj
          ((DerivedCategory.Plus.homologyFunctor C q).obj K))) :=
  F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K p q ≪≫
    (DerivedCategory.Plus.homologyFunctor D (p + q)).mapIso
      (F.rightDerivedFunctorPlus.mapIso
        ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).app K)) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
      F.rightDerivedFunctorPlus p q).app ((DerivedCategory.Plus.homologyFunctor C q).obj K)

/-- Negative outer degrees vanish, independently of any lower bound on `K`. -/
theorem isZero_rightDerivedFunctorPlusSpectralSequenceE2_of_outer_lt_zero
    (K : DerivedCategory.Plus C) (p q : ℤ) (hp : p < 0) :
    IsZero (((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (p, q)) := by
  apply IsZero.of_iso _ (F.rightDerivedFunctorPlusSpectralSequenceE2SingleIso K p q)
  exact F.isZero_rightDerivedFunctorPlus_homology_of_lt _ 0 p hp

end CategoryTheory.Functor
