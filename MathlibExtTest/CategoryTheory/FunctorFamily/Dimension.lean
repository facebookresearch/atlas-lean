/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.FunctorFamily.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Order.ULift

/-!
# Public clients of functor-family support and dimension

A one-object category with integer endomorphisms has zero morphisms and no
zero object. A separate sparse module-valued family has a genuine nonzero
top degree. A signed lift gives a nontrivial natural isomorphism to a family
with a different carrier. Index, source-object and output-carrier universes
are independent; the generic client also separates morphism universes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe uI uC vC uD vD

namespace MathlibExtTest.FunctorFamilyDimension

section MinimalHypotheses

variable {I : Type uI} {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

-- No chosen zero object, additivity or resolution premise is available here.
example (F : I → C ⥤ D) (i : I) :
    i ∈ FunctorFamily.support F ↔ ¬ IsZero (F i) :=
  FunctorFamily.mem_support_iff_not_isZero F

end MinimalHypotheses

section NoZeroObject

private instance : HasZeroMorphisms (SingleObj ℤ) where
  zero _ _ := ⟨(0 : ℤ)⟩
  comp_zero := by
    intro X Y f Z
    cases X
    cases Y
    cases Z
    change (0 : ℤ) * (show ℤ from f) = 0
    exact zero_mul (show ℤ from f)
  zero_comp := by
    intro X Y Z f
    cases X
    cases Y
    cases Z
    change (show ℤ from f) * (0 : ℤ) = 0
    exact mul_zero (show ℤ from f)

private theorem star_not_isZero : ¬ IsZero (SingleObj.star ℤ) := by
  intro h
  have hid := (IsZero.iff_id_eq_zero _).mp h
  change (1 : ℤ) = 0 at hid
  exact one_ne_zero hid

-- This is a concrete target which cannot satisfy the old premise.
example : ¬ HasZeroObject (SingleObj ℤ) := by
  rintro ⟨⟨X, hX⟩⟩
  have hid := (IsZero.iff_id_eq_zero X).mp hX
  change (1 : ℤ) = 0 at hid
  exact one_ne_zero hid

private def monoidFamily : ℤ → Discrete (Fin 2) ⥤ SingleObj ℤ :=
  fun _ => (Functor.const _).obj (SingleObj.star ℤ)

example (i : ℤ) : i ∈ FunctorFamily.support monoidFamily :=
  ⟨⟨0⟩, star_not_isZero⟩

-- The weakened public theorem applies to the actual target with no zero object.
example (i : ℤ) : ¬ IsZero (monoidFamily i) :=
  (FunctorFamily.mem_support_iff_not_isZero monoidFamily).mp
    ⟨⟨0⟩, star_not_isZero⟩

example (n : ℤ) : ¬ FunctorFamily.HasDimension monoidFamily n := by
  intro h
  exact star_not_isZero (h.1 (n + 1) (lt_add_of_pos_right n zero_lt_one) ⟨0⟩)

end NoZeroObject

private abbrev Source : Type uC := Discrete (ULift.{uC} (Fin 2))

private def regularModule : ModuleCat.{uD} ℤ :=
  ModuleCat.of ℤ (ULift.{uD} ℤ)

private def twiceLiftedModule : ModuleCat.{uD} ℤ :=
  ModuleCat.of ℤ (ULift.{0} (ULift.{uD} ℤ))

private theorem regularModule_not_isZero : ¬ IsZero regularModule.{uD} := by
  intro h
  have hsub : Subsingleton (ULift.{uD} ℤ) :=
    (ModuleCat.isZero_iff_subsingleton).mp h
  have h01 := congrArg ULift.down (hsub.elim (ULift.up (0 : ℤ)) (ULift.up (1 : ℤ)))
  exact zero_ne_one h01

private def sparseFamily : ULift.{uI} ℤ → Source.{uC} ⥤ ModuleCat.{uD} ℤ :=
  fun i => if i.down = 2 then (Functor.const _).obj regularModule.{uD}
    else (Functor.const _).obj (0 : ModuleCat.{uD} ℤ)

private def liftedFamily : ULift.{uI} ℤ → Source.{uC} ⥤ ModuleCat.{uD} ℤ :=
  fun i => if i.down = 2 then (Functor.const _).obj twiceLiftedModule.{uD}
    else (Functor.const _).obj (0 : ModuleCat.{uD} ℤ)

private theorem sparse_support (i : ULift.{uI} ℤ) :
    i ∈ FunctorFamily.support sparseFamily.{uI, uC, uD} ↔ i.down = 2 := by
  classical
  constructor
  · intro hi
    by_contra hne
    obtain ⟨X, hX⟩ := hi
    apply hX
    simpa only [sparseFamily, ite_eq_right hne, Functor.const_obj_obj] using
      (isZero_zero (ModuleCat.{uD} ℤ))
  · intro hi
    refine ⟨⟨⟨0⟩⟩, ?_⟩
    simpa only [sparseFamily, ite_eq_left hi, Functor.const_obj_obj] using
      regularModule_not_isZero.{uD}

private theorem sparse_dimension :
    FunctorFamily.HasDimension sparseFamily.{uI, uC, uD} (ULift.up (2 : ℤ)) := by
  classical
  refine ⟨?_, (sparse_support _).mpr rfl⟩
  intro i hi X
  change 2 < i.down at hi
  have hne : i.down ≠ 2 := ne_of_gt hi
  simpa only [sparseFamily, ite_eq_right hne, Functor.const_obj_obj] using
    (isZero_zero (ModuleCat.{uD} ℤ))

example : FunctorFamily.VanishesAbove sparseFamily.{uI, uC, uD}
    (ULift.up (3 : ℤ)) :=
  sparse_dimension.1.mono (by change (2 : ℤ) ≤ 3; decide)

example {n : ULift.{uI} ℤ}
    (hn : FunctorFamily.HasDimension sparseFamily.{uI, uC, uD} n) :
    n = ULift.up (2 : ℤ) :=
  hn.unique sparse_dimension

example : IsGreatest (FunctorFamily.support sparseFamily.{uI, uC, uD})
    (ULift.up (2 : ℤ)) :=
  (FunctorFamily.hasDimension_iff_isGreatest _ _).mp sparse_dimension

private def signLiftIso : regularModule.{uD} ≅ twiceLiftedModule.{uD} :=
  ((LinearEquiv.neg ℤ : ULift.{uD} ℤ ≃ₗ[ℤ] ULift.{uD} ℤ).trans
    (ULift.moduleEquiv : ULift.{0} (ULift.{uD} ℤ) ≃ₗ[ℤ] ULift.{uD} ℤ).symm).toModuleIso

-- The comparison acts by a genuine sign change, rather than by an identity map.
example : signLiftIso.{uD}.hom.hom (ULift.up (1 : ℤ)) =
    ULift.up (ULift.up (-1 : ℤ)) := rfl

private def sparseIso (i : ULift.{uI} ℤ) :
    sparseFamily.{uI, uC, uD} i ≅ liftedFamily.{uI, uC, uD} i := by
  classical
  by_cases hi : i.down = 2
  · simpa only [sparseFamily, liftedFamily, ite_eq_left hi] using
      (Functor.const Source.{uC}).mapIso signLiftIso.{uD}
  · simp only [sparseFamily, liftedFamily, ite_eq_right hi]
    exact Iso.refl _

example (i : ULift.{uI} ℤ) :
    i ∈ FunctorFamily.support liftedFamily.{uI, uC, uD} ↔ i.down = 2 := by
  rw [← FunctorFamily.support_natIso sparseIso]
  exact sparse_support i

example : FunctorFamily.HasDimension liftedFamily.{uI, uC, uD}
    (ULift.up (2 : ℤ)) :=
  (FunctorFamily.hasDimension_natIso_iff sparseIso _).mp sparse_dimension

-- The actual constant-zero family has bounds but cannot have an exact degree.
example (n : ULift.{uI} ℤ) : FunctorFamily.VanishesAbove
    (FunctorFamily.zeroFamily (ι := ULift.{uI} ℤ) (C := Source.{uC})
      (D := ModuleCat.{uD} ℤ)) n :=
  FunctorFamily.isZeroFamily_zeroFamily.vanishesAbove n

example (n : ULift.{uI} ℤ) : ¬ FunctorFamily.HasDimension
    (FunctorFamily.zeroFamily (ι := ULift.{uI} ℤ) (C := Source.{uC})
      (D := ModuleCat.{uD} ℤ)) n :=
  FunctorFamily.isZeroFamily_zeroFamily.not_hasDimension n

end MathlibExtTest.FunctorFamilyDimension
