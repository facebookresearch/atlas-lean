/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# The zero-degree cocycle criterion for a projective resolution

The integer extension of a native projective resolution is zero in
positive degrees. Thus a degree-zero cocycle to a single object has no
nonzero coboundary. This supplies the zero-degree case of the native
`extMk_eq_zero_iff` criterion, which otherwise uses a previous natural
degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

universe w v u

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (P : ProjectiveResolution X)

/-- A native degree-zero Ext cocycle vanishes precisely when its original term map vanishes. -/
theorem extMk_eq_zero_iff_degree_zero (f : P.complex.X 0 ⟶ Y)
    (hf : P.complex.d 1 0 ≫ f = 0) :
    P.extMk (n := 0) f 1 rfl hf = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hc := congrArg P.extEquivCohomologyClass h
    rw [P.extEquivCohomologyClass_extMk, P.extEquivCohomologyClass_zero] at hc
    have hb := (CohomologyClass.mk_eq_zero_iff _).1 hc
    obtain ⟨g, hg⟩ := (Cocycle.toSingleMk_mem_coboundaries_iff
      ((P.cochainComplexXIso 0 0 rfl).hom ≫ f) (by simp) (-1) (by decide)
      (by simp [P.cochainComplex_d (-1) 0 1 0 rfl rfl, Category.assoc, hf])
      1 (by decide)).1 hb
    have hg0 : g = 0 :=
      (CochainComplex.isZero_of_isStrictlyLE P.cochainComplex 0 1).eq_of_src _ _
    have hf0 : (P.cochainComplexXIso 0 0 rfl).hom ≫ f = 0 := by
      simpa only [hg0, CategoryTheory.Limits.comp_zero] using hg.symm
    apply (cancel_epi (P.cochainComplexXIso 0 0 rfl).hom).1
    simpa only [CategoryTheory.Limits.comp_zero] using hf0
  · rintro rfl
    exact P.extMk_zero (n := 0) 1 rfl

end CategoryTheory.ProjectiveResolution
