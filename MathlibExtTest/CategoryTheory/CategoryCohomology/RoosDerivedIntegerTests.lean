/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.CategoryCohomology.RoosRightDerived
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Tactic

/-!
# An integer class under the Roos derived-limit comparison

For the constant integer diagram on a single discrete object, the actual limit cone carries
three to its identity coefficient. Its degree-zero Roos class maps under the constructed
right-derived comparison to a class whose native R⁰-to-limit coordinate still detects three.
The source class and its derived image are nonzero. The cofree positive-degree comparison
also proves vanishing of the corresponding right-derived limit.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.CategoryCohomology

namespace MathlibExtTest.RoosDerivedInteger

private abbrev I := Discrete Unit
private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ ℤ
private abbrev i : I := Discrete.mk ()
private abbrev M : I ⥤ C := (Functor.const I).obj N
private abbrev Γ : (I ⥤ C) ⥤ C := lim

private instance : Γ.PreservesZeroMorphisms := inferInstance
private instance : Γ.Additive := Functor.additive_of_preserves_binary_products Γ

private instance : EnoughInjectives (I ⥤ C) :=
  enoughInjectives_functorCategory_of_products (I := I) (C := C)

private def cone : Cone M where
  pt := N
  π :=
    { app := fun _ => 𝟙 N
      naturality := by
        intro a b f
        change (𝟙 N) ≫ (𝟙 N) = (𝟙 N) ≫ (𝟙 N)
        rfl }

private def intoLimit : N ⟶ limit M := limit.lift M cone
private lemma intoLimit_π : intoLimit ≫ limit.π M i = 𝟙 N := limit.lift_π _ _
private def limitThree : (limit (C := C) M : C) := intoLimit.hom 3

private lemma limit_value : (limit.π M i).hom limitThree = (3 : ℤ) :=
  congrArg (fun f : N ⟶ N => f.hom (3 : ℤ)) intoLimit_π

private def roosThree : (roosComplex M).homology 0 := (roosHomologyZeroIso M).inv.hom limitThree
private def comparison : (roosComplex M).homology 0 ≅ (Γ.rightDerived 0).obj M :=
  (roosHomologyRightDerivedIso (I := I) (A := C) 0).app M
private def derivedDetector : (Γ.rightDerived 0).obj M ⟶ N :=
  (Functor.rightDerivedZeroIsoSelf Γ).hom.app M ≫ limit.π M i

private lemma derived_value : derivedDetector.hom (comparison.hom.hom roosThree) = (3 : ℤ) := by
  have hn := congrArg (fun f => f.app M)
    (roosHomologyRightDerivedIso_zero (I := I) (A := C))
  have hc : comparison.hom ≫ (Functor.rightDerivedZeroIsoSelf Γ).hom.app M =
      (roosHomologyZeroIso M).hom := hn
  have h : comparison.hom ≫ derivedDetector = (roosHomologyZeroIso M).hom ≫ limit.π M i :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ limit.π M i) hc)
  have hv := congrArg (fun f : (roosComplex M).homology 0 ⟶ N => f.hom roosThree) h
  have hr : (roosHomologyZeroIso M).hom.hom roosThree = limitThree :=
    ModuleCat.hom_inv_apply (roosHomologyZeroIso M) limitThree
  exact hv.trans ((congrArg (limit.π M i).hom hr).trans limit_value)

example : derivedDetector.hom (comparison.hom.hom roosThree) = (3 : ℤ) := derived_value

example : comparison.hom.hom roosThree ≠ 0 := by
  intro hzero
  have hz : derivedDetector.hom (comparison.hom.hom roosThree) = 0 :=
    (congrArg derivedDetector.hom hzero).trans derivedDetector.hom.map_zero
  have h : (3 : ℤ) = 0 := derived_value.symm.trans hz
  norm_num at h

example : roosThree ≠ 0 := by
  intro hzero
  let f := derivedDetector.hom.comp comparison.hom.hom
  have hv : f roosThree = (3 : ℤ) := derived_value
  have hz : f roosThree = 0 := (congrArg f hzero).trans f.map_zero
  have h : (3 : ℤ) = 0 := hv.symm.trans hz
  norm_num at h

private abbrev V : Discrete I ⥤ C := (Functor.const (Discrete I)).obj N
private abbrev RV : I ⥤ C := (discreteCofreeFunctor (I := I) C).obj V

example : IsZero ((Γ.rightDerived 1).obj RV) := by
  have h : IsZero ((roosComplex RV).homology 1) := isZero_roosCofree_homology_succ V 0
  exact h.of_iso ((roosHomologyRightDerivedIso (I := I) (A := C) 1).app RV).symm

end MathlibExtTest.RoosDerivedInteger
