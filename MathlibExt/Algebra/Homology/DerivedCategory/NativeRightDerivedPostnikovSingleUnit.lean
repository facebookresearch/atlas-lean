/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityEdges
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedSingleUnit

/-!
# The singleton unit and the Postnikov corner

For a left-exact coefficient functor, the canonical ordinary degree-zero
unit and the existing ordinary/Plus comparison identify its coefficient
object with lowest right-derived cohomology. The map is exactly the native
singleton unit. At the Postnikov corner this same unit identifies the
coefficient object with genuine infinity, without a chosen model Iso.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **Unit-normalized singleton cohomology.** The canonical degree-zero
unit and ordinary/Plus comparison give $F(A)\cong H^0(R^+F(A[0]))$.

Source: derived here. -/
def nativeRightDerivedPostnikovSingleUnitIso (A : C) :
    F.obj A ≅ (DerivedCategory.Plus.homologyFunctor D 0).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)) :=
  (F.rightDerivedZeroIsoSelf.app A).symm ≪≫
    (RightDerivedFunctorPlusSingle.rightDerivedIso F 0).app A

/-- **The original singleton unit.** The earned Iso's forward map is
exactly the native singleton unit read in degree zero.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovSingleUnitIso_hom (A : C) :
    (F.nativeRightDerivedPostnikovSingleUnitIso A).hom =
      (RightDerivedFunctorPlusSingle.singleUnit F 0).app A := by
  apply (cancel_mono ((RightDerivedFunctorPlusSingle.rightDerivedIso F 0).inv.app A)).1
  calc
    _ = F.toRightDerivedZero.app A := by
      simp only [nativeRightDerivedPostnikovSingleUnitIso, Iso.trans_hom,
        Iso.symm_hom, Category.assoc, Iso.hom_inv_id_app, Category.comp_id,
        rightDerivedZeroIsoSelf]
    _ = _ := by
      exact (congrArg (fun α => α.app A)
        (RightDerivedFunctorPlusSingle.singleUnit_comp_rightDerivedIso_inv F)).symm

/-- **Naturality of the original unit.** The unit-normalized singleton
comparison retains the native source-object square.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovSingleUnitIso_naturality
    {A B : C} (f : A ⟶ B) :
    F.map f ≫ (F.nativeRightDerivedPostnikovSingleUnitIso B).hom =
      (F.nativeRightDerivedPostnikovSingleUnitIso A).hom ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) := by
  simp only [nativeRightDerivedPostnikovSingleUnitIso_hom]
  exact (RightDerivedFunctorPlusSingle.singleUnit F 0).naturality f

section Infinity

variable [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]

/-- **Genuine singleton corner infinity.** At $(0,0)$ the original
Postnikov infinity term of $A[0]$ identifies with $F(A)$ through the
native cohomology unit and the earned corner Iso.

Source: derived here. -/
def nativeRightDerivedPostnikovSingleInfinityIso (A : C) :
    nativeInfinityPage
      (F.nativeRightDerivedPostnikovSpectralSequence
        ((DerivedCategory.Plus.singleFunctor C 0).obj A)) (0, 0) ≅ F.obj A :=
  F.nativeRightDerivedPostnikovCornerInfinityIso
      ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0 ≪≫
    (F.nativeRightDerivedPostnikovSingleUnitIso A).symm

/-- **Unit into genuine corner infinity.** The inverse corner comparison
is exactly the native singleton unit followed by the original corner inverse.

Source: derived here. -/
theorem nativeRightDerivedPostnikovSingleInfinityIso_inv (A : C) :
    (F.nativeRightDerivedPostnikovSingleInfinityIso A).inv =
      (RightDerivedFunctorPlusSingle.singleUnit F 0).app A ≫
        (F.nativeRightDerivedPostnikovCornerInfinityIso
          ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0).inv := by
  simp only [nativeRightDerivedPostnikovSingleInfinityIso, Iso.trans_inv,
    Iso.symm_inv, nativeRightDerivedPostnikovSingleUnitIso_hom]

end Infinity

end CategoryTheory.Functor
