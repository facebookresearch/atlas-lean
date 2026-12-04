/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalComparisonLeftDerived
public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusNaturality

/-!
# Coefficient naturality of bounded CE total comparison

An actual natural transformation between additive coefficient functors gives
termwise maps on the two bounded CE totals. The comparison earned through the
actual augmentations commutes with these maps, at independent valid bounds.
The coefficient transformation need not be invertible or exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC wC uD vD wD

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughProjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {A : ChainComplex C ℤ}
  [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- An actual coefficient transformation commutes with computation by the
stored bounded CE total through native derived-transformation naturality and
the native counit square. All total projectivity is earned from the CE fields. -/
@[reassoc]
theorem leftDerivedTotalModelIso_coefficient_naturality
    (Q : CartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    (τ : F ⟶ G) (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    τ.leftDerivedFunctorMinus.app
        ((DerivedCategory.Minus.Q C).obj (originalCochainMinus A b hA)) ≫
        (Q.leftDerivedTotalModelIso G b hA).hom =
      (Q.leftDerivedTotalModelIso F b hA).hom ≫
        (DerivedCategory.Minus.Q D).map
          (τ.mapCochainComplexMinus.app (Q.totalCochainMinus b hA)) := by
  letI : ∀ n : ℤ, Projective ((Q.totalCochainMinus b hA).obj.X n) :=
    Q.projective_totalCochainMinus_X b hA
  let K := Q.totalCochainMinus b hA
  let X := originalCochainMinus A b hA
  let e := Q.localizedTotalAugmentationIso b hA
  let LF := F.leftDerivedFunctorMinus
  let LG := G.leftDerivedFunctorMinus
  let α := τ.leftDerivedFunctorMinus
  let β := DerivedCategory.LeftDerivedMinus.underivedMap τ
  let cF := F.leftDerivedFunctorMinusObjIso K
  let cG := G.leftDerivedFunctorMinusObjIso K
  have hn : α.app ((DerivedCategory.Minus.Q C).obj X) ≫ LG.map e.inv =
      LF.map e.inv ≫ α.app ((DerivedCategory.Minus.Q C).obj K) :=
    (α.naturality e.inv).symm
  have hc : α.app ((DerivedCategory.Minus.Q C).obj K) ≫ cG.hom =
      cF.hom ≫ β.app K :=
    Functor.leftDerivedNatTrans_app F.leftDerivedFunctorMinus G.leftDerivedFunctorMinus
      F.leftDerivedFunctorMinusCounit G.leftDerivedFunctorMinusCounit
      (CochainComplex.Minus.quasiIso C)
      (DerivedCategory.LeftDerivedMinus.underivedMap τ) K
  change α.app ((DerivedCategory.Minus.Q C).obj X) ≫ (LG.map e.inv ≫ cG.hom) =
    (LF.map e.inv ≫ cF.hom) ≫ β.app K
  calc
    _ = (α.app ((DerivedCategory.Minus.Q C).obj X) ≫ LG.map e.inv) ≫ cG.hom :=
      (Category.assoc _ _ _).symm
    _ = (LF.map e.inv ≫ α.app ((DerivedCategory.Minus.Q C).obj K)) ≫ cG.hom :=
      congrArg (fun f => f ≫ cG.hom) hn
    _ = LF.map e.inv ≫ (α.app ((DerivedCategory.Minus.Q C).obj K) ≫ cG.hom) :=
      Category.assoc _ _ _
    _ = LF.map e.inv ≫ (cF.hom ≫ β.app K) :=
      congrArg (fun f => LF.map e.inv ≫ f) hc
    _ = _ := (Category.assoc _ _ _).symm

/-- The canonical mapped-total comparison commutes with every actual
coefficient natural transformation, without choosing a comparison bicomplex
map. The original bounds on the source and target models are independent. -/
@[reassoc]
theorem mappedTotalModelComparisonIso_coefficient_naturality
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    (τ : F ⟶ G) (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    (mappedTotalModelComparisonIso F P Q bP hP).hom ≫
        (DerivedCategory.Minus.Q D).map
          (τ.mapCochainComplexMinus.app (Q.totalCochainMinus bQ hQ)) =
      (DerivedCategory.Minus.Q D).map
          (τ.mapCochainComplexMinus.app (P.totalCochainMinus bP hP)) ≫
        (mappedTotalModelComparisonIso G P Q bP hP).hom := by
  let ePF := P.leftDerivedTotalModelIso F bP hP
  let ePG := P.leftDerivedTotalModelIso G bP hP
  let eQF := Q.leftDerivedTotalModelIso F bQ hQ
  let eQG := Q.leftDerivedTotalModelIso G bQ hQ
  let α := τ.leftDerivedFunctorMinus.app
    ((DerivedCategory.Minus.Q C).obj (originalCochainMinus A bP hP))
  let βP := (DerivedCategory.Minus.Q D).map
    (τ.mapCochainComplexMinus.app (P.totalCochainMinus bP hP))
  let βQ := (DerivedCategory.Minus.Q D).map
    (τ.mapCochainComplexMinus.app (Q.totalCochainMinus bQ hQ))
  have h₁ : α ≫ ePG.hom = ePF.hom ≫ βP :=
    P.leftDerivedTotalModelIso_coefficient_naturality τ bP hP
  have h₂ : α ≫ eQG.hom = eQF.hom ≫ βQ :=
    Q.leftDerivedTotalModelIso_coefficient_naturality τ bQ hQ
  have hInv : ePF.inv ≫ α = βP ≫ ePG.inv := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using congrArg (fun f => ePF.inv ≫ f ≫ ePG.inv) h₁
  change (ePF.inv ≫ eQF.hom) ≫ βQ = βP ≫ (ePG.inv ≫ eQG.hom)
  calc
    _ = ePF.inv ≫ (eQF.hom ≫ βQ) := Category.assoc _ _ _
    _ = ePF.inv ≫ (α ≫ eQG.hom) :=
      congrArg (fun f => ePF.inv ≫ f) h₂.symm
    _ = (ePF.inv ≫ α) ≫ eQG.hom := (Category.assoc _ _ _).symm
    _ = (βP ≫ ePG.inv) ≫ eQG.hom :=
      congrArg (fun f => f ≫ eQG.hom) hInv
    _ = _ := Category.assoc _ _ _

end CategoryTheory.CartanEilenbergResolutionInt
