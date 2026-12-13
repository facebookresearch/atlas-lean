/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation
public import Mathlib.CategoryTheory.Shift.SingleFunctors
public import Mathlib.CategoryTheory.Shift.ShiftSequence

/-!
# The original derived unit along singleton shifts

The native right-derived unit commutes with shifts. On the original
bounded-homotopy singleton family, this gives the explicit diagonal
cohomology square in every integer degree.

For the retained coefficient-normalized singleton unit, the desired
all-degree identity is equivalent to one precise diagonal-chart equation.
This reduction uses the actual degree-zero unit inverse, not an assumed
normalization. The final identification of the original source and target
singleton charts with the diagonal square is not asserted here.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uD vD uE vE uA vA wC wD

private theorem singleDiagonal_naturality
    {B : Type uC} [Category.{vC} B]
    {E : Type uE} [Category.{vE} E] [HasShift E ℤ]
    {A : Type uA} [Category.{vA} A] (H : E ⥤ A) [H.ShiftSequence ℤ]
    (S T : SingleFunctors B E ℤ) (φ : S ⟶ T) (n : ℤ) (X : B) :
    (H.shift n).map ((φ.hom n).app X) ≫
      (H.shift n).map ((T.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
      (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app ((T.functor 0).obj X) =
      (H.shift n).map ((S.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
        (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app ((S.functor 0).obj X) ≫
        (H.shift 0).map ((φ.hom 0).app X) := by
  have hc := congr_app (φ.comm (-n) n 0 (neg_add_cancel n)) X
  dsimp only [whiskerRight_app] at hc
  have hi : (φ.hom n).app X ≫
      (T.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X =
      (S.shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X ≫
        ((φ.hom 0).app X)⟦-n⟧' := by
    apply (cancel_mono ((T.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app X)).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [← hc, Iso.inv_hom_id_app_assoc]
  rw [← (H.shift n).map_comp_assoc, hi, (H.shift n).map_comp_assoc]
  rw [H.shiftIso_hom_naturality]

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The actual bounded-homotopy derived unit satisfies the native
singleton diagonal square, including negative integer placements. -/
theorem rightDerivedFunctorPlusUnith_single_diagonal (n : ℤ) (X : C) :
    let S := HomotopyCategory.Plus.singleFunctors C
    let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let R := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor D 0
    (H.shift n).map (F.rightDerivedFunctorPlusUnith.app ((S.functor n).obj X)) ≫
      (H.shift n).map
        (((S.postcomp R).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
      (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app
        (((S.postcomp R).functor 0).obj X) =
      (H.shift n).map
        (((S.postcomp P).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
      (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app
        (((S.postcomp P).functor 0).obj X) ≫
      (H.shift 0).map (F.rightDerivedFunctorPlusUnith.app ((S.functor 0).obj X)) := by
  dsimp only
  let S := HomotopyCategory.Plus.singleFunctors C
  let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let R := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let φ : S.postcomp P ⟶ S.postcomp R :=
    { hom := fun a => whiskerLeft (S.functor a) F.rightDerivedFunctorPlusUnith
      comm := fun m a a' ha' => by
        ext Y
        simp [NatTrans.shift_app F.rightDerivedFunctorPlusUnith m] }
  change (H.shift n).map ((φ.hom n).app X) ≫
    (H.shift n).map
      (((S.postcomp R).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
    (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app
      (((S.postcomp R).functor 0).obj X) = _
  exact singleDiagonal_naturality H (S.postcomp P) (S.postcomp R) φ n X

section LeftExact

variable [PreservesFiniteLimits F]

/-- The original normalized all-degree identity is equivalent to
compatibility of the actual singleton unit with the native diagonal
comparison. The right-hand equation is the remaining chart equation. -/
theorem rightDerivedFunctorPlusSingleUnit_normalization_iff_diagonal (n : ℤ) :
    (F.rightDerivedFunctorPlusSingleUnit n ≫
        (associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D n)).inv ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom = 𝟙 F) ↔
      F.rightDerivedFunctorPlusSingleUnit n ≫
        (associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D n)).inv ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom =
      F.rightDerivedFunctorPlusSingleUnit 0 ≫
        (associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D 0)).inv := by
  let e₀ : F.rightDerivedFunctorPlusSingleHomology 0 ≅ F :=
    associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
        (DerivedCategory.Plus.homologyFunctor D 0) ≪≫
      F.rightDerivedFunctorPlusSingleZeroIso ≪≫ F.rightDerivedZeroIsoSelf
  have h₀ : F.rightDerivedFunctorPlusSingleUnit 0 ≫
      (associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
        (DerivedCategory.Plus.homologyFunctor D 0)).inv ≫ e₀.hom = 𝟙 F := by
    simpa only [e₀, Iso.trans_hom, rightDerivedFunctorPlusSingleZeroIso,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id] using F.rightDerivedFunctorPlusSingleUnit_comp_zeroIso
  constructor
  · intro h
    apply (cancel_mono e₀.hom).1
    calc
      _ = F.rightDerivedFunctorPlusSingleUnit n ≫
          (associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
            (DerivedCategory.Plus.homologyFunctor D n)).inv ≫
          (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom := by
        simp only [rightDerivedFunctorPlusSingleHomologyIsoSelf, e₀,
          Iso.trans_hom, Category.assoc]
      _ = 𝟙 F := h
      _ = _ := by simpa only [Category.assoc] using h₀.symm
  · intro h
    calc
      _ = (F.rightDerivedFunctorPlusSingleUnit n ≫
          (associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
            (DerivedCategory.Plus.homologyFunctor D n)).inv ≫
          (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom) ≫ e₀.hom := by
        simp only [rightDerivedFunctorPlusSingleHomologyIsoSelf, e₀,
          Iso.trans_hom, Category.assoc]
      _ = (F.rightDerivedFunctorPlusSingleUnit 0 ≫
          (associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
            (DerivedCategory.Plus.homologyFunctor D 0)).inv) ≫ e₀.hom :=
        congrArg (fun α => α ≫ e₀.hom) h
      _ = 𝟙 F := by simpa only [Category.assoc] using h₀

end LeftExact

end CategoryTheory.Functor
