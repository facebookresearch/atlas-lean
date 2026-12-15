/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovE2
import Mathlib.Tactic

/-!
# The original unit on the zero column of native Postnikov page two

The native map `F → R⁰F` and the earned ordinary E₂ comparison define a
map from `F(Hᑫ(X))` to the original page-two term `(0,q)`. It is natural
in the input and becomes an isomorphism when `F` is left exact.
The comparison sends this map to the original degree-zero right-derived
unit; its normalization to `F(Hᑫ(X))` is the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The actual degree-zero right-derived unit enters the original
native zero-column page through its earned ordinary reader. -/
def nativeRightDerivedPostnikovZeroColumnUnit (q : ℤ) :
    DerivedCategory.Plus.homologyFunctor C q ⋙ F ⟶
      nativeRightDerivedPostnikovPageFunctor F 2 (by omega) ⋙
        HomologicalComplex.eval D (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ)) (0,q) :=
  Functor.whiskerLeft (DerivedCategory.Plus.homologyFunctor C q) F.toRightDerivedZero ≫
    (nativeRightDerivedPostnikovOrdinaryE2NatIso F 0 q).inv

unseal Abelian.SpectralObject.spectralSequence in
/-- The unit's original component uses the canonical ordinary
degree-zero right-derived map. -/
@[simp]
theorem nativeRightDerivedPostnikovZeroColumnUnit_app
    (X : DerivedCategory.Plus C) (q : ℤ) :
    (nativeRightDerivedPostnikovZeroColumnUnit F q).app X =
      F.toRightDerivedZero.app ((DerivedCategory.Plus.homologyFunctor C q).obj X) ≫
        (nativeRightDerivedPostnikovOrdinaryE2Iso F X 0 q).inv := by
  simp only [nativeRightDerivedPostnikovZeroColumnUnit, NatTrans.comp_app,
    whiskerLeft_app, nativeRightDerivedPostnikovOrdinaryE2NatIso_app]

/-- Reading the original zero column sends its unit to the actual
canonical map `F → R⁰F`, rather than to a chosen comparison. -/
@[reassoc]
theorem nativeRightDerivedPostnikovZeroColumnUnit_comp_reader (q : ℤ) :
    nativeRightDerivedPostnikovZeroColumnUnit F q ≫
        (nativeRightDerivedPostnikovOrdinaryE2NatIso F 0 q).hom =
      Functor.whiskerLeft (DerivedCategory.Plus.homologyFunctor C q) F.toRightDerivedZero := by
  simp only [nativeRightDerivedPostnikovZeroColumnUnit, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Left exactness identifies the original zero column with the
coefficient functor applied to the original homology object. -/
def nativeRightDerivedPostnikovZeroColumnNatIso [PreservesFiniteLimits F]
    (q : ℤ) :
    nativeRightDerivedPostnikovPageFunctor F 2 (by omega) ⋙
        HomologicalComplex.eval D (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ)) (0,q) ≅
      DerivedCategory.Plus.homologyFunctor C q ⋙ F :=
  nativeRightDerivedPostnikovOrdinaryE2NatIso F 0 q ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C q) F.rightDerivedZeroIsoSelf

unseal Abelian.SpectralObject.spectralSequence in
/-- The native unit is normalized to the identity by the actual left
exact zero-column comparison. -/
@[reassoc]
theorem nativeRightDerivedPostnikovZeroColumnUnit_comp_zeroIso [PreservesFiniteLimits F]
    (q : ℤ) :
    nativeRightDerivedPostnikovZeroColumnUnit F q ≫
        (nativeRightDerivedPostnikovZeroColumnNatIso F q).hom =
      𝟙 (DerivedCategory.Plus.homologyFunctor C q ⋙ F) := by
  ext X
  simp only [nativeRightDerivedPostnikovZeroColumnNatIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, whiskerLeft_app,
    nativeRightDerivedPostnikovZeroColumnUnit_app,
    nativeRightDerivedPostnikovOrdinaryE2NatIso_app, Category.assoc,
    Iso.inv_hom_id_assoc, rightDerivedZeroIsoSelf_inv_hom_id_app, NatTrans.id_app]

/-- The original zero-column unit is the inverse of that earned
comparison when the coefficient functor is left exact. -/
theorem nativeRightDerivedPostnikovZeroColumnUnit_eq_inv [PreservesFiniteLimits F]
    (q : ℤ) :
    nativeRightDerivedPostnikovZeroColumnUnit F q =
      (nativeRightDerivedPostnikovZeroColumnNatIso F q).inv := by
  apply (cancel_mono (nativeRightDerivedPostnikovZeroColumnNatIso F q).hom).1
  rw [nativeRightDerivedPostnikovZeroColumnUnit_comp_zeroIso, Iso.inv_hom_id]

end CategoryTheory.Functor
