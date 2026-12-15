/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedCoefficientFunctors
public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovOrdinaryFamily
import Mathlib.Tactic

/-!
# Additivity of the native ordinary right-derived coefficient family

The native ordinary right-derived transformation is additive on
coefficient maps. This is proved on the original chosen injective
resolution, where the native complex coefficient map and homology map are
additive. Thus ordinary right derivation is an additive functor on the
native additive-coefficient category, in every degree.

The original singleton and Postnikov E₂ coefficient readers retain that
additivity through the proved natural isomorphisms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits CategoryTheory.Preadditive

namespace CategoryTheory.NatTrans

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The actual native degreewise coefficient map is additive on original complexes. -/
theorem nativeMapHomologicalComplex_add
    (α β : F ⟶ G) {I : Type*} (c : ComplexShape I) :
    NatTrans.mapHomologicalComplex (α+β) c =
      NatTrans.mapHomologicalComplex α c + NatTrans.mapHomologicalComplex β c := by
  ext K i
  rfl

variable [EnoughInjectives C]

/-- The native ordinary right-derived coefficient transformation is
additive, as computed on the same original injective resolution. -/
@[simp]
theorem ordinaryRightDerivedCoefficient_add
    (α β : F ⟶ G) (p : ℕ) :
    NatTrans.rightDerived (α+β) p = NatTrans.rightDerived α p + NatTrans.rightDerived β p := by
  apply NatTrans.ext
  funext X
  let P := injectiveResolution X
  change (NatTrans.rightDerived (α+β) p).app X =
    (NatTrans.rightDerived α p).app X + (NatTrans.rightDerived β p).app X
  rw [InjectiveResolution.rightDerived_app_eq (α+β) P p,
    InjectiveResolution.rightDerived_app_eq α P p,
    InjectiveResolution.rightDerived_app_eq β P p]
  simp only [nativeMapHomologicalComplex_add, NatTrans.add_app,
    Functor.map_add, comp_add, add_comp]

/-- The doubled native coefficient identity is the actual doubled
identity of the ordinary right-derived functor in every degree. -/
@[simp]
theorem ordinaryRightDerivedCoefficient_double_id
    (F : C ⥤ D) [F.Additive] (p : ℕ) :
    NatTrans.rightDerived (𝟙 F + 𝟙 F) p = 𝟙 (F.rightDerived p) + 𝟙 (F.rightDerived p) := by
  simp only [ordinaryRightDerivedCoefficient_add, NatTrans.rightDerived_id]

/-- In every degree, the original doubled coefficient identity and
the original doubled input map have the same native derived action. -/
theorem ordinaryRightDerivedCoefficient_double_input
    (F : C ⥤ D) [F.Additive] (p : ℕ) (X : C) :
    (NatTrans.rightDerived (𝟙 F + 𝟙 F) p).app X =
      (F.rightDerived p).map (𝟙 X + 𝟙 X) := by
  simp only [ordinaryRightDerivedCoefficient_double_id, NatTrans.add_app,
    NatTrans.id_app, Functor.map_add, Functor.map_id]

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable (C : Type uC) [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  (D : Type uD) [Category.{vD} D] [Abelian D]

/-- Native ordinary right derivation is additive on the actual native
category of additive coefficient functors. -/
instance rightDerivedCoefficientFunctor_additive (p : ℕ) :
    (rightDerivedCoefficientFunctor C D p).Additive where
  map_add f g := NatTrans.ordinaryRightDerivedCoefficient_add f.hom g.hom p

section Plus

variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- Native bounded-below right derivation retains native coefficient additivity. -/
instance rightDerivedPlusCoefficientFunctor_additive :
    (rightDerivedPlusCoefficientFunctor C D).Additive where
  map_add f g := NatTrans.rightDerivedFunctorPlus_add f.hom g.hom

/-- The ordinary Postnikov family is additive on the original
coefficient category before any choice of input object. -/
instance nativePostnikovOrdinaryE2CoefficientFunctor_additive (p : ℕ) (q : ℤ) :
    (nativePostnikovOrdinaryE2CoefficientFunctor C D p q).Additive := by
  dsimp only [nativePostnikovOrdinaryE2CoefficientFunctor]
  infer_instance

/-- The actual native Postnikov E₂ coefficient family is additive through
its original ordinary right-derived natural reader. -/
instance nativePostnikovE2CoefficientFunctor_additive (p : ℕ) (q : ℤ) :
    (nativePostnikovE2CoefficientFunctor C D p q).Additive :=
  Functor.additive_of_iso (nativePostnikovOrdinaryE2CoefficientNatIso C D p q).symm

/-- The original singleton coefficient family is additive through the
same actual native singleton comparison. -/
instance rightDerivedSingletonCoefficientFunctor_additive (p : ℕ) :
    (rightDerivedSingletonCoefficientFunctor C D p).Additive :=
  Functor.additive_of_iso (rightDerivedSingletonCoefficientNatIso C D p).symm

end Plus

end CategoryTheory.Functor
