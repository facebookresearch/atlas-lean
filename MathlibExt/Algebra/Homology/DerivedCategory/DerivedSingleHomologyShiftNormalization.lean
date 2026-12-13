/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.SingleHomologyShiftNormalization
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# The actual derived singleton homology chart respects shifts

The canonical derived singleton homology isomorphism is read through the
original cochain quotient and its native homology factorization. The
native derived shifted-homology formula then transports the physical
singleton normalization to the original derived singleton shifts.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor HomologicalComplex

universe u v w

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private theorem singleHomologyIso_inv_cochain (n : ℤ) (X : C) :
    (singleFunctorCompHomologyFunctorIso C n).inv.app X =
      (singleObjHomologySelfIso (.up ℤ) n X).inv ≫
        (homologyFunctorFactors C n).inv.app ((CochainComplex.singleFunctor C n).obj X) := by
  simp [singleFunctorCompHomologyFunctorIso, singleFunctorsPostcompQIso,
    HomologicalComplex.homologyFunctorSingleIso]

/-- The canonical coefficient-to-homology chart is unchanged by the
actual derived singleton shift, with the original quotient retained. -/
@[reassoc]
theorem singleHomologyInverse_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    (singleFunctorCompHomologyFunctorIso C a).inv.app X ≫
      (homologyFunctor C 0).shiftMap
        (((singleFunctors C).shiftIso m a b hab).inv.app X) a b hab =
      (singleFunctorCompHomologyFunctorIso C b).inv.app X := by
  let Ka := (CochainComplex.singleFunctor C a).obj X
  let Kb := (CochainComplex.singleFunctor C b).obj X
  let s : Ka ⟶ Kb⟦m⟧ := ((CochainComplex.singleFunctors C).shiftIso m a b hab).inv.app X
  have hs : ((singleFunctors C).shiftIso m a b hab).inv.app X =
      ShiftedHom.map s Q := by
    simp [singleFunctors, SingleFunctors.postcomp, ShiftedHom.map, s]
  rw [singleHomologyIso_inv_cochain a X, hs, shiftMap_homologyFunctor_map_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [singleHomologyIso_inv_cochain b X]
  simpa only [Functor.shiftMap, Category.assoc] using
    congrArg (fun k => k ≫ (homologyFunctorFactors C b).inv.app Kb)
      (CochainComplex.singleHomologyInverse_shift m a b hab X)

/-- The original derived singleton reader normalizes the native
shifted-homology map in the forward direction. -/
@[reassoc]
theorem singleHomologyShift_normalization (m a b : ℤ) (hab : m + a = b) (X : C) :
    (homologyFunctor C 0).shiftMap
        (((singleFunctors C).shiftIso m a b hab).inv.app X) a b hab ≫
      (singleFunctorCompHomologyFunctorIso C b).hom.app X =
      (singleFunctorCompHomologyFunctorIso C a).hom.app X := by
  apply (cancel_epi ((singleFunctorCompHomologyFunctorIso C a).inv.app X)).1
  simp only [Category.assoc, singleHomologyInverse_shift_assoc, Iso.inv_hom_id_app]

end DerivedCategory

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private theorem singleShift_map_ι (m a b : ℤ) (hab : m + a = b) (X : C) :
    ShiftedHom.map (((singleFunctors C).shiftIso m a b hab).inv.app X) ι =
      ((DerivedCategory.singleFunctors C).shiftIso m a b hab).inv.app X := by
  let e : (singleFunctors C).postcomp ι ≅ DerivedCategory.singleFunctors C := by
    dsimp only [singleFunctors]
    exact SingleFunctors.liftPostcompIso ..
  have hc := congr_app (e.hom.comm m a b hab) X
  have hh : (((singleFunctors C).postcomp ι).shiftIso m a b hab).hom.app X =
      ((DerivedCategory.singleFunctors C).shiftIso m a b hab).hom.app X := by
    simpa [e, singleFunctors, SingleFunctors.liftPostcompIso, SingleFunctors.isoMk] using hc
  have hi : (((singleFunctors C).postcomp ι).shiftIso m a b hab).inv.app X =
      ((DerivedCategory.singleFunctors C).shiftIso m a b hab).inv.app X := by
    apply (cancel_mono
      (((DerivedCategory.singleFunctors C).shiftIso m a b hab).hom.app X)).1
    calc
      _ = (((singleFunctors C).postcomp ι).shiftIso m a b hab).inv.app X ≫
          (((singleFunctors C).postcomp ι).shiftIso m a b hab).hom.app X :=
        congrArg (fun k =>
          (((singleFunctors C).postcomp ι).shiftIso m a b hab).inv.app X ≫ k) hh.symm
      _ = 𝟙 _ := Iso.inv_hom_id_app _ _
      _ = _ := (Iso.inv_hom_id_app _ _).symm
  simpa only [SingleFunctors.postcomp_shiftIso_inv_app, ShiftedHom.map] using hi

private theorem homologyShiftMap_inclusion
    {K L : Plus C} {m : ℤ} (f : K ⟶ L⟦m⟧) (a b : ℤ) (hab : m + a = b) :
    (homologyFunctor C 0).shiftMap f a b hab =
      (DerivedCategory.homologyFunctor C 0).shiftMap (ShiftedHom.map f ι) a b hab := by
  letI := Functor.ShiftSequence.leftComp
    (Iso.refl (ι ⋙ DerivedCategory.homologyFunctor C 0)) ℤ
  change (ι ⋙ DerivedCategory.homologyFunctor C 0).shiftMap f a b hab = _
  simp [Functor.shiftMap, Functor.shiftIso, Functor.shift,
    Functor.ShiftSequence.leftComp, ShiftedHom.map, Category.assoc]

/-- The retained bounded-derived singleton homology chart has the same
normalization under the actual singleton shift and raw cohomology shift map. -/
@[reassoc]
theorem singleHomologyInverse_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    (singleFunctorCompHomologyFunctorIso (C := C) a).inv.app X ≫
      (homologyFunctor C 0).shiftMap
        (((singleFunctors C).shiftIso m a b hab).inv.app X) a b hab =
      (singleFunctorCompHomologyFunctorIso (C := C) b).inv.app X := by
  simpa only [singleFunctorCompHomologyFunctorIso, homologyShiftMap_inclusion,
    singleShift_map_ι] using DerivedCategory.singleHomologyInverse_shift m a b hab X

/-- Forward normalization of the original bounded-derived singleton
coefficient reader; no reader or phase isomorphism is a premise. -/
@[reassoc]
theorem singleHomologyShift_normalization (m a b : ℤ) (hab : m + a = b) (X : C) :
    (homologyFunctor C 0).shiftMap
        (((singleFunctors C).shiftIso m a b hab).inv.app X) a b hab ≫
      (singleFunctorCompHomologyFunctorIso (C := C) b).hom.app X =
      (singleFunctorCompHomologyFunctorIso (C := C) a).hom.app X := by
  apply (cancel_epi ((singleFunctorCompHomologyFunctorIso (C := C) a).inv.app X)).1
  simp only [Category.assoc, singleHomologyInverse_shift_assoc, Iso.inv_hom_id_app]

end DerivedCategory.Plus
