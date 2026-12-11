/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModels
public import MathlibExt.Algebra.Homology.ProductTotalFunctorNaturality

/-!
# Functor comparison and the original Cartan--Eilenberg augmentation

Preservation of the actual positive diagonal products identifies the coefficient
image of the original product total with the original mapped product total.
The isomorphism preserves every projection and the augmentation from the original
horizontal complex. The negative resolution support is the given CE record field.

An arbitrary additive functor need not carry a CE resolution to a CE resolution.
Only its underlying mapped bicomplex and augmentation are used here. No injectivity,
K-injectivity, exactness or augmentation quasi-isomorphism is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (Φ : C ⥤ D) [Φ.Additive]
  [Q.bicomplex.HasTotal (.down ℤ)]
  [(Φ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
  [∀ n : ℤ, PreservesLimit
    (Discrete.functor (fun r : ℕ =>
      Opposite.unop ((Q.bicomplex.X (n - (r : ℤ))).X (r : ℤ)))) Φ]

/-- The canonical comparison uses the original product total and the original
coefficient-mapped total, with the original CE vanishing field. -/
def productTotalFunctorIso :
    (Φ.mapHomologicalComplex (.up ℤ)).obj Q.productTotalComplex ≅
      Φ.rightMappedTotalInt A Q :=
  oppositeTotalFunctorIso Φ Q.bicomplex Q.vanishes

/-- The comparison preserves every original CE total coordinate. -/
@[reassoc]
theorem productTotalFunctorIso_hom_f_πMappedTotal
    (p q n : ℤ) (h : p + q = n) :
    (Q.productTotalFunctorIso Φ).hom.f n ≫ Q.πMappedTotal Φ p q n h =
      Φ.map (Q.πTotal p q n h) :=
  oppositeTotalFunctorIso_hom_f_projection Φ Q.bicomplex Q.vanishes p q n h

/-- The inverse comparison preserves the coefficient images of the original CE
total coordinates. -/
@[reassoc]
theorem productTotalFunctorIso_inv_f_map_πTotal
    (p q n : ℤ) (h : p + q = n) :
    (Q.productTotalFunctorIso Φ).inv.f n ≫ Φ.map (Q.πTotal p q n h) =
      Q.πMappedTotal Φ p q n h :=
  oppositeTotalFunctorIso_inv_f_map_projection Φ Q.bicomplex Q.vanishes p q n h

/-- The original mapped augmentation kills every nonzero resolution coordinate. -/
@[reassoc]
theorem mappedProductTotalAugmentation_πMappedTotal_ne_zero
    (p q : ℤ) (hq : q ≠ 0) :
    (Q.mappedProductTotalAugmentation Φ).f (p + q) ≫
        Q.πMappedTotal Φ p q (p + q) rfl = 0 := by
  have h := (Φ.op.mapBicomplexInt Q.bicomplex).
    ι_totalAugmentationComponentDownInt_ne_zero
      ((Φ.op.mapHomologicalComplex (.down ℤ)).obj A.op)
      (Q.mappedAugmentation Φ.op) p q (p + q) rfl hq
  have hu := congrArg
    (fun f : ((Φ.op.mapBicomplexInt Q.bicomplex).X p).X q ⟶
      ((Φ.op.mapHomologicalComplex (.down ℤ)).obj A.op).X (p + q) => f.unop) h
  change ((Q.mappedTotalAugmentation Φ.op).f (p + q)).unop ≫
    ((Φ.op.mapBicomplexInt Q.bicomplex).ιTotal (.down ℤ) p q (p + q) rfl).unop = 0
  exact ((CategoryTheory.unop_comp (C := D)
    (f := (Φ.op.mapBicomplexInt Q.bicomplex).ιTotal (.down ℤ) p q (p + q) rfl)
    (g := (Q.mappedTotalAugmentation Φ.op).f (p + q))).symm.trans hu).trans
    (unop_zero (C := D) (((Φ.op.mapBicomplexInt Q.bicomplex).X p).X q)
      (((Φ.op.mapHomologicalComplex (.down ℤ)).obj A.op).X (p + q)))

/-- Applying the functor to the original augmentation and then the comparison
is the actual mapped augmentation. This is an equality of cochain maps. -/
@[reassoc]
theorem productTotalFunctorIso_augmentation :
    (Φ.mapHomologicalComplex (.up ℤ)).map Q.productTotalAugmentation ≫
        (Q.productTotalFunctorIso Φ).hom = Q.mappedProductTotalAugmentation Φ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ((Φ.op.mapBicomplexInt Q.bicomplex).oppositeTotalPositiveFanIsLimit
    (fun p q hq => Φ.op.map_isZero (Q.vanishes p q hq)) n).hom_ext
  intro j
  cases j with
  | mk r =>
    let p : ℤ := n - (r : ℤ)
    have h : p + (r : ℤ) = n := by dsimp [p]; omega
    change (Φ.map (Q.productTotalAugmentation.f n) ≫
        (Q.productTotalFunctorIso Φ).hom.f n) ≫ Q.πMappedTotal Φ p (r : ℤ) n h =
      (Q.mappedProductTotalAugmentation Φ).f n ≫ Q.πMappedTotal Φ p (r : ℤ) n h
    rw [Category.assoc, productTotalFunctorIso_hom_f_πMappedTotal, ← Φ.map_comp]
    by_cases hr : r = 0
    · subst r
      have hp : p = n := by dsimp [p]; omega
      simpa only [hp] using
        (congrArg Φ.map (Q.productTotalAugmentation_πTotal_zero n)).trans
          (Q.mappedProductTotalAugmentation_πMappedTotal_zero Φ n).symm
    · have hri : (r : ℤ) ≠ 0 := by exact_mod_cast hr
      have hs : Q.productTotalAugmentation.f n ≫ Q.πTotal p (r : ℤ) n h = 0 := by
        simpa only [h] using Q.productTotalAugmentation_πTotal_ne_zero p (r : ℤ) hri
      have ht : (Q.mappedProductTotalAugmentation Φ).f n ≫
          Q.πMappedTotal Φ p (r : ℤ) n h = 0 := by
        simpa only [h] using
          Q.mappedProductTotalAugmentation_πMappedTotal_ne_zero Φ p (r : ℤ) hri
      exact (congrArg Φ.map hs).trans ((Φ.map_zero _ _).trans ht.symm)

/-- Homology of the two actual coefficient-complex maps preserves the original
augmentation square. This does not identify `Φ(H(A))` with `H(Φ(A))`. -/
@[reassoc]
theorem productTotalFunctorIso_augmentation_homology (n : ℤ) :
    homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map Q.productTotalAugmentation) n ≫
        homologyMap (Q.productTotalFunctorIso Φ).hom n =
      homologyMap (Q.mappedProductTotalAugmentation Φ) n := by
  rw [← homologyMap_comp, Q.productTotalFunctorIso_augmentation Φ]

end CochainComplex.InjectiveCartanEilenbergResolutionInt
