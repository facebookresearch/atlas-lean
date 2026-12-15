/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CofacePrecomposition
public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupAssociativity
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Tactic

/-!
# Integer coface comparisons and cup coefficients

The constant cosimplicial integer module has alternating differential zero in degree
zero and identity in degree one. Doubling and tripling give actual coface comparisons;
negation gives a degreewise isomorphism. The front/back cup product takes `2 ⊗ 3` to `6`,
and its coefficient square multiplies the two comparison scalars. Forgetting scalars
exercises alternating-functor transport to abelian groups.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory
open AlgebraicTopology.CosimplicialCup
open scoped TensorProduct

namespace CofaceComparisonIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev A : CosimplicialObject C := (CategoryTheory.Functor.const SimplexCategory).obj Z
private abbrev K := AlternatingCofaceMapComplex.obj A

private def scalarComparison (k : ℤ) : CofaceComparison A A where
  app _ := k • 𝟙 Z
  coface _ _ := by
    change (𝟙 Z) ≫ (k • 𝟙 Z) = (k • 𝟙 Z) ≫ 𝟙 Z
    simp

private def negation : CofaceIso A A where
  app _ :=
    { hom := -𝟙 Z
      inv := -𝟙 Z
      hom_inv_id := by simp
      inv_hom_id := by simp }
  coface _ _ := by
    change (𝟙 Z) ≫ (-𝟙 Z) = (-𝟙 Z) ≫ 𝟙 Z
    simp

private def productPiece (n : ℕ) :
    A.obj (SimplexCategory.mk n) ⊗ A.obj (SimplexCategory.mk n) ⟶
      A.obj (SimplexCategory.mk n) :=
  ModuleCat.ofHom (TensorProduct.lid ℤ ℤ).toLinearMap

example : ((scalarComparison 2).alternatingMap.f 0).hom (1 : ℤ) = (2 : ℤ) := by
  change (2 : ℤ) • (1 : ℤ) = 2
  norm_num

example : ((scalarComparison 2).alternatingMap.f 1).hom (3 : ℤ) = (6 : ℤ) := by
  change (2 : ℤ) • (3 : ℤ) = 6
  norm_num

example : (negation.alternatingIso.hom.f 1).hom (7 : ℤ) = (-7 : ℤ) := by
  change -(7 : ℤ) = -7
  rfl

example : (negation.alternatingIso.inv.f 0).hom (-3 : ℤ) = (3 : ℤ) := by
  change -(-3 : ℤ) = 3
  norm_num

example : K.d 0 1 = 0 := by
  dsimp only [K, AlternatingCofaceMapComplex.obj]
  erw [CochainComplex.of_d]
  simp [AlternatingCofaceMapComplex.objD, A, CosimplicialObject.δ, Fin.sum_univ_succ] <;> rfl

example : K.d 1 2 = 𝟙 Z := by
  dsimp only [K, AlternatingCofaceMapComplex.obj]
  erw [CochainComplex.of_d]
  simp [AlternatingCofaceMapComplex.objD, A, CosimplicialObject.δ, Fin.sum_univ_succ]

example : (awPair A A A productPiece 0 0 0 rfl).hom
    ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = (6 : ℤ) := by
  change (TensorProduct.lid ℤ ℤ) ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = 6
  norm_num

private lemma productSquare (n : ℕ) :
    ((scalarComparison 2).app n ⊗ₘ (scalarComparison 3).app n) ≫ productPiece n =
      productPiece n ≫ (scalarComparison 6).app n := by
  have h2 : ((scalarComparison 2).app n).hom (1 : ℤ) = (2 : ℤ) := by
    change (2 : ℤ) • (1 : ℤ) = 2
    norm_num
  have h3 : ((scalarComparison 3).app n).hom (1 : ℤ) = (3 : ℤ) := by
    change (3 : ℤ) • (1 : ℤ) = 3
    norm_num
  have h6 : ((scalarComparison 6).app n).hom (1 : ℤ) = (6 : ℤ) := by
    change (6 : ℤ) • (1 : ℤ) = 6
    norm_num
  have h23 : (productPiece n).hom ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = (6 : ℤ) := by
    change (TensorProduct.lid ℤ ℤ) ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = 6
    norm_num
  have h11 : (productPiece n).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (1 : ℤ) := by
    change (TensorProduct.lid ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = 1
    norm_num
  have hLeft :
      (((scalarComparison 2).app n ⊗ₘ (scalarComparison 3).app n) ≫ productPiece n).hom
        ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (6 : ℤ) := by
    change (productPiece n).hom
      ((TensorProduct.map ((scalarComparison 2).app n).hom ((scalarComparison 3).app n).hom)
        ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = (6 : ℤ)
    calc
      _ = (productPiece n).hom
          ((((scalarComparison 2).app n).hom (1 : ℤ)) ⊗ₜ[ℤ]
            (((scalarComparison 3).app n).hom (1 : ℤ))) :=
        congrArg (productPiece n).hom
          (TensorProduct.map_tmul ((scalarComparison 2).app n).hom
            ((scalarComparison 3).app n).hom (1 : ℤ) (1 : ℤ))
      _ = (productPiece n).hom ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) := by rw [h2, h3]
      _ = (6 : ℤ) := h23
  have hRight : (productPiece n ≫ (scalarComparison 6).app n).hom
      ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (6 : ℤ) := by
    change ((scalarComparison 6).app n).hom
      ((productPiece n).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = (6 : ℤ)
    rw [h11]
    exact h6
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext x y
  exact hLeft.trans hRight.symm

example :
    ((scalarComparison 2).app 0 ⊗ₘ (scalarComparison 3).app 1) ≫
        awPair A A A productPiece 0 1 1 rfl =
      awPair A A A productPiece 0 1 1 rfl ≫ (scalarComparison 6).app 1 :=
  awPair_cofaceComparison (scalarComparison 2) (scalarComparison 3) (scalarComparison 6)
    productPiece productPiece productSquare 0 1 1 rfl

private abbrev U : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat

example : ((alternatingFunctorIso U A).hom.f 1).hom (7 : ℤ) = (7 : ℤ) := by
  rfl

private def forgetIdentityIso : U ≅ (𝟭 C) ⋙ U := (Functor.leftUnitor U).symm

private def transportedLeft :
    (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ≅
      (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K :=
  (alternatingFunctorIso U A).symm ≪≫
    (cofaceIsoWhiskerNatIso A A (𝟭 C) U U forgetIdentityIso negation).alternatingIso ≪≫
    alternatingFunctorIso U A

private def transportedRight :
    (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ≅
      (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K :=
  ((Functor.mapHomologicalComplexCompIso forgetIdentityIso.symm (ComplexShape.up ℕ)).app K).symm ≪≫
    (U.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso
      (mappedCofaceComplexIso A A (𝟭 C) negation)

private lemma transportedRoutes : transportedLeft = transportedRight :=
  coface_precomposition_complexIso_native A A (𝟭 C) U U forgetIdentityIso negation

private lemma transportedLeft_value : (transportedLeft.hom.f 1).hom (7 : ℤ) = (-7 : ℤ) := by
  change (U.map (-𝟙 Z)).hom (7 : ℤ) = (-7 : ℤ)
  rfl

example : (transportedLeft.hom.f 1).hom (7 : ℤ) = (-7 : ℤ) := transportedLeft_value

example : (transportedRight.hom.f 1).hom (7 : ℤ) = (-7 : ℤ) := by
  rw [← transportedRoutes]
  exact transportedLeft_value

end CofaceComparisonIntegerTests
