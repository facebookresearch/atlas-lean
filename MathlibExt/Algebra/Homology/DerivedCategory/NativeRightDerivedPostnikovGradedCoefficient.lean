/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFilteredCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovGraded
import Mathlib.Tactic

/-!
# Original graded quotient maps under coefficient transformations

The actual filtered coefficient morphism gives a commutative square of
successive image-level maps. Applying the native cokernel functor produces
the original graded quotient transformation and preserves its original
projection. Identity and composition are inherited from the actual
filtered maps. The lowest graded-target comparison retains the original
derived coefficient map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- Actual filtered coefficient maps form the natural commutative
square of the original successive image-level arrows. -/
def nativeRightDerivedPostnikovGradeArrowCoefficient (n q : ℤ) :
    nativeRightDerivedPostnikovGradeArrowFunctor F n q ⟶
      nativeRightDerivedPostnikovGradeArrowFunctor G n q where
  app X := Arrow.homMk
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans.app q
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans.app (q+1)
    ((nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans.naturality
      (homOfLE (show q ≤ q+1 by omega))).symm
  naturality f := by
    apply Arrow.hom_ext
    · exact congrArg (fun φ => φ.natTrans.app q)
        (nativeRightDerivedPostnikovFilteredCoefficient_naturality α f n)
    · exact congrArg (fun φ => φ.natTrans.app (q+1))
        (nativeRightDerivedPostnikovFilteredCoefficient_naturality α f n)

/-- Original coefficient identity remains the identity arrow transformation. -/
@[simp]
theorem nativeRightDerivedPostnikovGradeArrowCoefficient_id (n q : ℤ) :
    nativeRightDerivedPostnikovGradeArrowCoefficient (𝟙 F) n q =
      𝟙 (nativeRightDerivedPostnikovGradeArrowFunctor F n q) := by
  apply NatTrans.ext
  funext X
  apply Arrow.hom_ext
  · exact congrArg (fun φ => φ.natTrans.app q)
      (nativeRightDerivedPostnikovFilteredCoefficient_id X n)
  · exact congrArg (fun φ => φ.natTrans.app (q+1))
      (nativeRightDerivedPostnikovFilteredCoefficient_id X n)

variable {K : C ⥤ D} [K.Additive] (β : G ⟶ K)

/-- Original coefficient composition remains composition of the actual
successive-level commutative squares. -/
@[reassoc]
theorem nativeRightDerivedPostnikovGradeArrowCoefficient_comp (n q : ℤ) :
    nativeRightDerivedPostnikovGradeArrowCoefficient (α ≫ β) n q =
      nativeRightDerivedPostnikovGradeArrowCoefficient α n q ≫
        nativeRightDerivedPostnikovGradeArrowCoefficient β n q := by
  apply NatTrans.ext
  funext X
  apply Arrow.hom_ext
  · exact congrArg (fun φ => φ.natTrans.app q)
      (nativeRightDerivedPostnikovFilteredCoefficient_comp α β X n)
  · exact congrArg (fun φ => φ.natTrans.app (q+1))
      (nativeRightDerivedPostnikovFilteredCoefficient_comp α β X n)

/-- The native cokernel functor gives the original graded coefficient
transformation, with no quotient-map choice. -/
def nativeRightDerivedPostnikovGradeCoefficient (n q : ℤ) :
    nativeRightDerivedPostnikovGradeFunctor F n q ⟶
      nativeRightDerivedPostnikovGradeFunctor G n q :=
  Functor.whiskerRight (nativeRightDerivedPostnikovGradeArrowCoefficient α n q) coker

/-- The original graded projection is preserved under every actual
coefficient transformation. -/
@[reassoc]
theorem nativeRightDerivedPostnikovGradeπ_coefficient
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans.app (q+1) ≫
        nativeRightDerivedPostnikovGradeπ G X n q =
      nativeRightDerivedPostnikovGradeπ F X n q ≫
        (nativeRightDerivedPostnikovGradeCoefficient α n q).app X :=
  (coker.π D).naturality ((nativeRightDerivedPostnikovGradeArrowCoefficient α n q).app X)

/-- The actual graded coefficient family preserves identity. -/
@[simp]
theorem nativeRightDerivedPostnikovGradeCoefficient_id (n q : ℤ) :
    nativeRightDerivedPostnikovGradeCoefficient (𝟙 F) n q =
      𝟙 (nativeRightDerivedPostnikovGradeFunctor F n q) := by
  simp only [nativeRightDerivedPostnikovGradeCoefficient,
    nativeRightDerivedPostnikovGradeArrowCoefficient_id, Functor.whiskerRight_id]

/-- The actual graded coefficient family preserves composition. -/
@[reassoc]
theorem nativeRightDerivedPostnikovGradeCoefficient_comp (n q : ℤ) :
    nativeRightDerivedPostnikovGradeCoefficient (α ≫ β) n q =
      nativeRightDerivedPostnikovGradeCoefficient α n q ≫
        nativeRightDerivedPostnikovGradeCoefficient β n q := by
  simp only [nativeRightDerivedPostnikovGradeCoefficient,
    nativeRightDerivedPostnikovGradeArrowCoefficient_comp, Functor.whiskerRight_comp]

/-- The actual lowest graded-target comparison retains the original
derived coefficient map and original quotient projection. -/
@[reassoc]
theorem nativeRightDerivedPostnikovLowestGradeTargetIso_coefficient
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    (nativeRightDerivedPostnikovGradeCoefficient α a a).app X ≫
        (nativeRightDerivedPostnikovLowestGradeTargetIso G X a).hom =
      (nativeRightDerivedPostnikovLowestGradeTargetIso F X a).hom ≫
        (DerivedCategory.Plus.homologyFunctor D a).map (α.rightDerivedFunctorPlus.app X) := by
  apply (cancel_epi (nativeRightDerivedPostnikovGradeπ F X a a)).1
  calc
    nativeRightDerivedPostnikovGradeπ F X a a ≫
        (nativeRightDerivedPostnikovGradeCoefficient α a a).app X ≫
        (nativeRightDerivedPostnikovLowestGradeTargetIso G X a).hom =
      (nativeRightDerivedPostnikovFilteredCoefficient α X a).natTrans.app (a+1) ≫
        nativeRightDerivedPostnikovGradeπ G X a a ≫
        (nativeRightDerivedPostnikovLowestGradeTargetIso G X a).hom := by
          rw [← nativeRightDerivedPostnikovGradeπ_coefficient_assoc]
    _ = (nativeRightDerivedPostnikovFilteredCoefficient α X a).natTrans.app (a+1) ≫
        (nativeRightDerivedPostnikovFilteredObject G X a).filtration.ι.app (a+1) := by
          rw [nativeRightDerivedPostnikovLowestGradeTargetIso_π]
    _ = (nativeRightDerivedPostnikovFilteredObject F X a).filtration.ι.app (a+1) ≫
        (DerivedCategory.Plus.homologyFunctor D a).map (α.rightDerivedFunctorPlus.app X) :=
          (nativeRightDerivedPostnikovFilteredCoefficient α X a).comm (a+1)
    _ = nativeRightDerivedPostnikovGradeπ F X a a ≫
        (nativeRightDerivedPostnikovLowestGradeTargetIso F X a).hom ≫
        (DerivedCategory.Plus.homologyFunctor D a).map (α.rightDerivedFunctorPlus.app X) := by
          rw [← Category.assoc, nativeRightDerivedPostnikovLowestGradeTargetIso_π]

/-- An actual coefficient-functor isomorphism induces an isomorphism
of the original finite image filtrations. -/
def nativeRightDerivedPostnikovFilteredCoefficientIso
    (e : F ≅ G) (X : DerivedCategory.Plus C) (n : ℤ) :
    nativeRightDerivedPostnikovFilteredObject F X n ≅
      nativeRightDerivedPostnikovFilteredObject G X n where
  hom := nativeRightDerivedPostnikovFilteredCoefficient e.hom X n
  inv := nativeRightDerivedPostnikovFilteredCoefficient e.inv X n
  hom_inv_id := by
    rw [← nativeRightDerivedPostnikovFilteredCoefficient_comp, e.hom_inv_id,
      nativeRightDerivedPostnikovFilteredCoefficient_id]
  inv_hom_id := by
    rw [← nativeRightDerivedPostnikovFilteredCoefficient_comp, e.inv_hom_id,
      nativeRightDerivedPostnikovFilteredCoefficient_id]

/-- The original graded quotient functor preserves actual coefficient
isomorphisms through the same computed coefficient maps. -/
def nativeRightDerivedPostnikovGradeCoefficientNatIso
    (e : F ≅ G) (n q : ℤ) :
    nativeRightDerivedPostnikovGradeFunctor F n q ≅
      nativeRightDerivedPostnikovGradeFunctor G n q where
  hom := nativeRightDerivedPostnikovGradeCoefficient e.hom n q
  inv := nativeRightDerivedPostnikovGradeCoefficient e.inv n q
  hom_inv_id := by
    rw [← nativeRightDerivedPostnikovGradeCoefficient_comp, e.hom_inv_id,
      nativeRightDerivedPostnikovGradeCoefficient_id]
  inv_hom_id := by
    rw [← nativeRightDerivedPostnikovGradeCoefficient_comp, e.inv_hom_id,
      nativeRightDerivedPostnikovGradeCoefficient_id]

end CategoryTheory.Functor
