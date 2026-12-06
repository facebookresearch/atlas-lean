/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusComposition

/-!
# Coefficient composition and the canonical bounded CE comparison

The actual CE augmentation computes `L(F ⋙ G)` and `LF` through the stored
projective total. The canonical derived composition map relates these two
computations through the native counit of `LG`. For two CE models, this gives
composition coherence of their canonical mapped-total comparison, with
independent valid original bounds.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC wC uD vD wD uE vE wE

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughProjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughProjectives D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  {A : ChainComplex C ℤ}
  [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The actual CE model computation commutes with the canonical derived
composition map and the target derived counit. Projectivity of the source
total is earned from the recorded CE fields. -/
@[reassoc]
theorem leftDerivedTotalModelIso_comp_counit
    (Q : CartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (F.leftDerivedFunctorMinusComp G).app
        ((DerivedCategory.Minus.Q C).obj (originalCochainMinus A b hA)) ≫
        (Q.leftDerivedTotalModelIso (F ⋙ G) b hA).hom =
      G.leftDerivedFunctorMinus.map (Q.leftDerivedTotalModelIso F b hA).hom ≫
        G.leftDerivedFunctorMinusCounit.app
          (F.mapCochainComplexMinus.obj (Q.totalCochainMinus b hA)) := by
  letI : ∀ n : ℤ, Projective ((Q.totalCochainMinus b hA).obj.X n) :=
    Q.projective_totalCochainMinus_X b hA
  let K := Q.totalCochainMinus b hA
  let X := originalCochainMinus A b hA
  let e := Q.localizedTotalAugmentationIso b hA
  let L := F.leftDerivedFunctorMinus
  let M := G.leftDerivedFunctorMinus
  let N := (F ⋙ G).leftDerivedFunctorMinus
  let α := F.leftDerivedFunctorMinusComp G
  let cF := F.leftDerivedFunctorMinusObjIso K
  let cFG := (F ⋙ G).leftDerivedFunctorMinusObjIso K
  let cG := G.leftDerivedFunctorMinusCounit.app (F.mapCochainComplexMinus.obj K)
  have hn : α.app ((DerivedCategory.Minus.Q C).obj X) ≫ N.map e.inv =
      M.map (L.map e.inv) ≫ α.app ((DerivedCategory.Minus.Q C).obj K) :=
    (α.naturality e.inv).symm
  have hc : α.app ((DerivedCategory.Minus.Q C).obj K) ≫ cFG.hom =
      M.map cF.hom ≫ cG := F.leftDerivedFunctorMinusComp_fac_app G K
  change α.app ((DerivedCategory.Minus.Q C).obj X) ≫ (N.map e.inv ≫ cFG.hom) =
    M.map (L.map e.inv ≫ cF.hom) ≫ cG
  exact (Category.assoc (α.app ((DerivedCategory.Minus.Q C).obj X))
    (N.map e.inv) cFG.hom).symm.trans
      ((congrArg (fun f => f ≫ cFG.hom) hn).trans
        ((Category.assoc (M.map (L.map e.inv))
          (α.app ((DerivedCategory.Minus.Q C).obj K)) cFG.hom).trans
            ((congrArg (fun f => M.map (L.map e.inv) ≫ f) hc).trans
              ((Category.assoc (M.map (L.map e.inv)) (M.map cF.hom) cG).symm.trans
                (congrArg (fun f => f ≫ cG) (M.map_comp (L.map e.inv) cF.hom).symm)))))

/-- Applying the target derived functor to the canonical `F`-mapped CE
comparison commutes with the actual target counits and the comparison for
`F ⋙ G`. The two original bounds are independent. -/
@[reassoc]
theorem mappedTotalModelComparisonIso_comp_counit
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    G.leftDerivedFunctorMinus.map
        (mappedTotalModelComparisonIso F P Q bP hP).hom ≫
        G.leftDerivedFunctorMinusCounit.app
          (F.mapCochainComplexMinus.obj (Q.totalCochainMinus bQ hQ)) =
      G.leftDerivedFunctorMinusCounit.app
          (F.mapCochainComplexMinus.obj (P.totalCochainMinus bP hP)) ≫
        (mappedTotalModelComparisonIso (F ⋙ G) P Q bP hP).hom := by
  let M := G.leftDerivedFunctorMinus
  let ePF := P.leftDerivedTotalModelIso F bP hP
  let eQF := Q.leftDerivedTotalModelIso F bQ hQ
  let ePFG := P.leftDerivedTotalModelIso (F ⋙ G) bP hP
  let eQFG := Q.leftDerivedTotalModelIso (F ⋙ G) bQ hQ
  let sP := M.mapIso ePF
  let sQ := M.mapIso eQF
  let α := (F.leftDerivedFunctorMinusComp G).app
    ((DerivedCategory.Minus.Q C).obj (originalCochainMinus A bP hP))
  let cP := G.leftDerivedFunctorMinusCounit.app
    (F.mapCochainComplexMinus.obj (P.totalCochainMinus bP hP))
  let cQ := G.leftDerivedFunctorMinusCounit.app
    (F.mapCochainComplexMinus.obj (Q.totalCochainMinus bQ hQ))
  have h₁ : α ≫ ePFG.hom = sP.hom ≫ cP :=
    leftDerivedTotalModelIso_comp_counit F G P bP hP
  have h₂ : α ≫ eQFG.hom = sQ.hom ≫ cQ :=
    leftDerivedTotalModelIso_comp_counit F G Q bQ hQ
  have hAug : (sP.inv ≫ α) ≫ ePFG.hom = cP :=
    (Category.assoc sP.inv α ePFG.hom).trans
      ((congrArg (fun f => sP.inv ≫ f) h₁).trans (sP.inv_hom_id_assoc cP))
  have hInv : sP.inv ≫ α = cP ≫ ePFG.inv :=
    (Category.comp_id (sP.inv ≫ α)).symm.trans
      ((congrArg (fun f => (sP.inv ≫ α) ≫ f) ePFG.hom_inv_id.symm).trans
        ((Category.assoc (sP.inv ≫ α) ePFG.hom ePFG.inv).symm.trans
          (congrArg (fun f => f ≫ ePFG.inv) hAug)))
  change M.map (ePF.inv ≫ eQF.hom) ≫ cQ = cP ≫ (ePFG.inv ≫ eQFG.hom)
  exact (congrArg (fun f => f ≫ cQ) (M.map_comp ePF.inv eQF.hom)).trans
    ((Category.assoc sP.inv sQ.hom cQ).trans
      ((congrArg (fun f => sP.inv ≫ f) h₂.symm).trans
        ((Category.assoc sP.inv α eQFG.hom).symm.trans
          ((congrArg (fun f => f ≫ eQFG.hom) hInv).trans
            (Category.assoc cP ePFG.inv eQFG.hom)))))

end CategoryTheory.CartanEilenbergResolutionInt
