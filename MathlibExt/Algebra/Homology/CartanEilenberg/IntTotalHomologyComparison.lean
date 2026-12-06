/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalAugmentationQuasiIso
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntAugmentationMaps

/-!
# Homology comparison of actual bounded integer CE totals

The original termwise bound earns the quasi-isomorphism of each actual total
augmentation. Its native homology isomorphism compares two choices of CE data.
An original chain map and two supplied compatible bicomplex maps give the
naturality square. Source and target bounds are independent integers.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- The original augmentation induces its native homology isomorphism after
the recorded CE fields and original bound earn its quasi-isomorphism. -/
def totalAugmentationHomologyIso (Q : CartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (n : ℤ) :
    Q.totalComplex.homology n ≅ A.homology n := by
  letI : QuasiIso Q.totalAugmentation :=
    Q.quasiIso_totalAugmentation_of_termwise_bound b hA
  exact isoOfQuasiIsoAt Q.totalAugmentation n

/-- Compare the homology of two actual CE totals through their original
augmentations, without supplying a desired comparison isomorphism. -/
def totalHomologyComparisonIso (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (n : ℤ) :
    P.totalComplex.homology n ≅ Q.totalComplex.homology n :=
  P.totalAugmentationHomologyIso b hA n ≪≫
    (Q.totalAugmentationHomologyIso b hA n).symm

/-- A different valid bound changes only the proof of the actual
augmentation's quasi-isomorphism, and hence leaves its homology map unchanged. -/
theorem totalAugmentationHomologyIso_bound_independent
    (Q : CartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b b' : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p))
    (hA' : ∀ p : ℤ, p < b' → IsZero (A.X p)) (n : ℤ) :
    Q.totalAugmentationHomologyIso b hA n =
      Q.totalAugmentationHomologyIso b' hA' n := rfl

/-- The comparison commutes with the two earned augmentation
homology isomorphisms. -/
@[reassoc]
theorem totalHomologyComparisonIso_hom_augmentation
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (n : ℤ) :
    (totalHomologyComparisonIso P Q b hA n).hom ≫
        homologyMap Q.totalAugmentation n =
      homologyMap P.totalAugmentation n := by
  let eP := P.totalAugmentationHomologyIso b hA n
  let eQ := Q.totalAugmentationHomologyIso b hA n
  change (eP.hom ≫ eQ.inv) ≫ eQ.hom = eP.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp]
theorem totalHomologyComparisonIso_refl
    (P : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (n : ℤ) :
    totalHomologyComparisonIso P P b hA n = Iso.refl _ := by
  apply Iso.ext
  exact (P.totalAugmentationHomologyIso b hA n).hom_inv_id

/-- Three actual CE models satisfy the canonical comparison cocycle. -/
theorem totalHomologyComparisonIso_trans
    (P Q R : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [R.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (n : ℤ) :
    totalHomologyComparisonIso P Q b hA n ≪≫
        totalHomologyComparisonIso Q R b hA n =
      totalHomologyComparisonIso P R b hA n := by
  apply Iso.ext
  let eP := P.totalAugmentationHomologyIso b hA n
  let eQ := Q.totalAugmentationHomologyIso b hA n
  let eR := R.totalAugmentationHomologyIso b hA n
  change (eP.hom ≫ eQ.inv) ≫ (eQ.hom ≫ eR.inv) = eP.hom ≫ eR.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Every supplied bicomplex map compatible with the original augmentations
represents the earned comparison on the homology of its actual native total. -/
theorem homologyMap_totalMap_eq_totalHomologyComparisonIso
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug)
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (n : ℤ) :
    homologyMap (HomologicalComplex₂.total.map w (ComplexShape.down ℤ)) n =
      (totalHomologyComparisonIso P Q b hA n).hom := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ) n
  let eP := P.totalAugmentationHomologyIso b hA n
  let eQ := Q.totalAugmentationHomologyIso b hA n
  let t : P.totalComplex ⟶ Q.totalComplex :=
    HomologicalComplex₂.total.map w (ComplexShape.down ℤ)
  have h : H.map t ≫ eQ.hom = eP.hom := by
    have hs : colZeroMap w ≫ Q.aug = P.aug ≫ 𝟙 A :=
      hw.trans (Category.comp_id _).symm
    have hn : t ≫ Q.totalAugmentation = P.totalAugmentation :=
      (P.totalAugmentation_naturality Q (𝟙 A) w hs).trans (Category.comp_id _)
    change H.map t ≫ H.map Q.totalAugmentation = H.map P.totalAugmentation
    exact (H.map_comp t Q.totalAugmentation).symm.trans
      (congrArg (fun f : P.totalComplex ⟶ A => H.map f) hn)
  change H.map t = (totalHomologyComparisonIso P Q b hA n).hom
  apply (cancel_mono eQ.hom).1
  exact h.trans (P.totalHomologyComparisonIso_hom_augmentation Q b hA n).symm

/-- The earned comparison commutes with actual maps between source and target
CE models satisfying their original augmentation squares. -/
@[reassoc]
theorem totalHomologyComparisonIso_naturality
    (PA QA : CartanEilenbergResolutionInt A)
    (PB QB : CartanEilenbergResolutionInt B)
    [PA.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [QA.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [PB.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [QB.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget B).HasTotal (ComplexShape.down ℤ)]
    (f : A ⟶ B) (w : PA.bicomplex ⟶ PB.bicomplex)
    (z : QA.bicomplex ⟶ QB.bicomplex)
    (hw : colZeroMap w ≫ PB.aug = PA.aug ≫ f)
    (hz : colZeroMap z ≫ QB.aug = QA.aug ≫ f)
    (bA bB : ℤ)
    (hA : ∀ p : ℤ, p < bA → IsZero (A.X p))
    (hB : ∀ p : ℤ, p < bB → IsZero (B.X p)) (n : ℤ) :
    homologyMap (HomologicalComplex₂.total.map w (ComplexShape.down ℤ)) n ≫
        (totalHomologyComparisonIso PB QB bB hB n).hom =
      (totalHomologyComparisonIso PA QA bA hA n).hom ≫
        homologyMap (HomologicalComplex₂.total.map z (ComplexShape.down ℤ)) n := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ) n
  let ePA := PA.totalAugmentationHomologyIso bA hA n
  let eQA := QA.totalAugmentationHomologyIso bA hA n
  let ePB := PB.totalAugmentationHomologyIso bB hB n
  let eQB := QB.totalAugmentationHomologyIso bB hB n
  let u : H.obj PA.totalComplex ⟶ H.obj PB.totalComplex :=
    H.map (show PA.totalComplex ⟶ PB.totalComplex from
      HomologicalComplex₂.total.map w (ComplexShape.down ℤ))
  let v : H.obj QA.totalComplex ⟶ H.obj QB.totalComplex :=
    H.map (show QA.totalComplex ⟶ QB.totalComplex from
      HomologicalComplex₂.total.map z (ComplexShape.down ℤ))
  let a : H.obj A ⟶ H.obj B := H.map f
  have hP : u ≫ ePB.hom = ePA.hom ≫ a := by
    change H.map (HomologicalComplex₂.total.map w (ComplexShape.down ℤ)) ≫
        H.map PB.totalAugmentation = H.map PA.totalAugmentation ≫ H.map f
    exact (H.map_comp _ _).symm.trans
      ((H.congr_map (PA.totalAugmentation_naturality PB f w hw)).trans
        (H.map_comp _ _))
  have hQ : v ≫ eQB.hom = eQA.hom ≫ a := by
    change H.map (HomologicalComplex₂.total.map z (ComplexShape.down ℤ)) ≫
        H.map QB.totalAugmentation = H.map QA.totalAugmentation ≫ H.map f
    exact (H.map_comp _ _).symm.trans
      ((H.congr_map (QA.totalAugmentation_naturality QB f z hz)).trans
        (H.map_comp _ _))
  have hInv : eQA.inv ≫ v = a ≫ eQB.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using congrArg (fun k => eQA.inv ≫ k ≫ eQB.inv) hQ
  change u ≫ (ePB.hom ≫ eQB.inv) = (ePA.hom ≫ eQA.inv) ≫ v
  exact (Category.assoc u ePB.hom eQB.inv).symm.trans
    ((congrArg (fun k => k ≫ eQB.inv) hP).trans
      ((Category.assoc ePA.hom a eQB.inv).trans
        ((congrArg (fun k => ePA.hom ≫ k) hInv.symm).trans
          (Category.assoc ePA.hom eQA.inv v).symm)))

end CategoryTheory.CartanEilenbergResolutionInt
