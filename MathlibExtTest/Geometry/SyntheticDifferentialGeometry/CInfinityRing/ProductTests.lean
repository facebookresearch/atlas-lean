/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.ProductPreserving
import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Free
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.Tactic.NormNum

/-!
# Consumers of product-preserving smooth-theory models

The concrete model is the actual Euclidean-carrier forgetful functor of Cartesian spaces,
not just the power functor of an already supplied C∞-ring. Its finite-product preservation
is transported along the coordinate equivalence. We test empty products, nonconstant
smooth maps, both canonical product-comparison directions, the homomorphism/natural-
transformation correspondence, and both unit and counit components of the equivalence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold
open SyntheticDifferentialGeometry SyntheticDifferentialGeometry.CInfinityRing
open SyntheticDifferentialGeometry.Smooth

namespace MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.ProductTests

universe u

private abbrev realization : CartesianSpace ⥤ Type := forget CartesianSpace

private def realizationIso : realization ≅ toFunctor real :=
  NatIso.ofComponents (fun X ↦ (WithLp.equiv 2 (Fin X.dimension → ℝ)).toIso)
    (fun h ↦ by ext x i; rfl)

private instance realization_preserves : PreservesFiniteProducts realization where
  preserves _ := preservesLimitsOfShape_of_natIso realizationIso.symm

private abbrev realizationModel : ProductModel := ⟨realization, inferInstance⟩

private def square : SmoothOperation 1 :=
  SmoothOperation.proj 1 0 * SmoothOperation.proj 1 0

private def mixed : SmoothOperation 2 :=
  SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1

private def curve : CartesianSpace.mk 1 ⟶ CartesianSpace.mk 2 :=
  SmoothOperation.tuple ![SmoothOperation.proj 1 0, square]

private def realPair : Fin 2 → real := (![3, 5] : Fin 2 → ℝ)

private def evaluatePair : Hom (free 2) real := freeLift real realPair

private lemma realization_power_symm {n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
    (powerEquiv realization n).symm a i = a i 0 := by
  exact congrArg (fun b : Fin n → EuclideanSpace ℝ (Fin 1) ↦ b i 0)
    ((powerEquiv realization n).apply_symm_apply a)

example (R : CInfinityRing.{u}) : PreservesFiniteProducts (toFunctor R) := inferInstance
example : PreservesFiniteProducts realization := inferInstance
example : Category ProductModel.{u} := inferInstance

example : (powerIsLimit 2).lift
    (Fan.mk (CartesianSpace.mk 1)
      ![(SmoothOperation.proj 1 0).toArrow, square.toArrow])
        (WithLp.toLp 2 ![3]) (1 : Fin 2) = 9 := by
  change (3 : ℝ) * 3 = 9
  norm_num

example : (powerIsLimit 0).lift
    (Fan.mk (CartesianSpace.mk 2) (fun i : Fin 0 ↦ Fin.elim0 i))
      (WithLp.toLp 2 ![3, 5]) = (0 : EuclideanSpace ℝ (Fin 0)) :=
  @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance _ _

example : powerEquiv realization 2 (WithLp.toLp 2 ![2, 5]) 0 0 = 2 :=
  congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
    (powerEquiv_apply realization 2 (WithLp.toLp 2 ![2, 5]) 0)
example : powerEquiv realization 2 (WithLp.toLp 2 ![2, 5]) 1 0 = 5 := rfl

example : (powerEquiv realization 2).symm
    ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![5]] 0 = 2 :=
  realization_power_symm _ 0

example : (powerEquiv realization 2).symm
    ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![5]] 1 = 5 :=
  realization_power_symm _ 1

example (x : EuclideanSpace ℝ (Fin 2)) :
    (powerEquiv realization 2).symm (powerEquiv realization 2 x) = x :=
  (powerEquiv realization 2).symm_apply_apply x

example : powerEquiv realization 2 ((powerEquiv realization 2).symm
    ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![5]]) =
      ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![5]] :=
  (powerEquiv realization 2).apply_symm_apply _

example : (powerEquiv realization 0).symm ![] = (0 : EuclideanSpace ℝ (Fin 0)) :=
  Subsingleton.elim _ _

example : powerEquiv realization 2 (realization.map curve (WithLp.toLp 2 ![3])) 1 0 = 9 := by
  change (3 : ℝ) * 3 = 9
  norm_num

example {F : CartesianSpace ⥤ Type u} [PreservesFiniteProducts F]
    {X Y : CartesianSpace} (h : X ⟶ Y) (x : F.obj X) (i : Fin Y.dimension) :
    powerEquiv F Y.dimension (F.map h x) i = F.map (SmoothOperation.coordinate h i).toArrow x :=
  powerEquiv_map F h x i

example : (ofFunctor realization).eval mixed
    ![WithLp.toLp 2 ![3], WithLp.toLp 2 ![5]] 0 = 15 := by
  change mixed ((powerEquiv realization 2).symm ![WithLp.toLp 2 ![3], WithLp.toLp 2 ![5]]) = 15
  change ((powerEquiv realization 2).symm ![WithLp.toLp 2 ![3], WithLp.toLp 2 ![5]] 0) *
    ((powerEquiv realization 2).symm ![WithLp.toLp 2 ![3], WithLp.toLp 2 ![5]] 1) = 15
  rw [realization_power_symm, realization_power_symm]
  norm_num

example : (ofFunctor realization).eval (SmoothOperation.constant 0 7) ![] 0 = 7 := rfl

example : (toFunctor real).map curve (show Fin 1 → real from (![3] : Fin 1 → ℝ)) 1 =
    (9 : ℝ) := by
  change (3 : ℝ) * 3 = 9
  norm_num

example : (toNatTrans evaluatePair).app (CartesianSpace.mk 2)
    ![mixed, freeCoordinate 2 1] 0 = (15 : ℝ) := by
  change (3 : ℝ) * 5 = 15
  norm_num

example : (toNatTrans evaluatePair).app (CartesianSpace.mk 2)
    ![mixed, freeCoordinate 2 1] 1 = (5 : ℝ) := rfl

example : fromNatTrans (toNatTrans evaluatePair) ![mixed] 0 = (15 : ℝ) := by
  change (3 : ℝ) * 5 = 15
  norm_num

example (a : Fin 2 → free 2) :
    powerEquiv (toFunctor real) 2
      ((toNatTrans evaluatePair).app (CartesianSpace.mk 2) a) =
        fun i ↦ (toNatTrans evaluatePair).app (CartesianSpace.mk 1)
          (powerEquiv (toFunctor (free 2)) 2 a i) :=
  powerEquiv_naturality (toNatTrans evaluatePair) 2 a

example : (ofFunctor (toFunctor real)).eval mixed
    ![fun _ : Fin 1 ↦ (3 : ℝ), fun _ : Fin 1 ↦ (5 : ℝ)] 0 = (15 : ℝ) := by
  rw [ofFunctor_toFunctor_eval]
  change (3 : ℝ) * 5 = 15
  norm_num

example : (modelUnitIso real).hom (5 : ℝ) 0 = (5 : ℝ) := rfl
example : (modelUnitIso real).inv (fun _ : Fin 1 ↦ (7 : ℝ)) = (7 : ℝ) := rfl

example (r : real) : (modelUnitIso real).inv ((modelUnitIso real).hom r) = r := rfl

example (a : Fin 1 → real) : (modelUnitIso real).hom ((modelUnitIso real).inv a) = a := by
  funext i
  exact congrArg a (Subsingleton.elim 0 i)

example : (modelCounitIso realization).hom.app (CartesianSpace.mk 2)
    ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![5]] 1 = 5 := realization_power_symm _ 1

example : (modelCounitIso realization).inv.app (CartesianSpace.mk 2)
    (WithLp.toLp 2 ![2, 5]) 1 0 = 5 := rfl

example : (show Hom real (ofFunctor (toFunctor real)) from
    equivalence.unitIso.hom.app real) (5 : ℝ) 0 = (5 : ℝ) := rfl

example : (show Hom (ofFunctor (toFunctor real)) real from
    equivalence.unitIso.inv.app real) (fun _ : Fin 1 ↦ (7 : ℝ)) = (7 : ℝ) := rfl

example : (show EuclideanSpace ℝ (Fin 2) from
    (equivalence.counitIso.hom.app realizationModel).hom.app (CartesianSpace.mk 2)
      ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![5]]) 1 = 5 := realization_power_symm _ 1

example : (show Fin 2 → EuclideanSpace ℝ (Fin 1) from
    (equivalence.counitIso.inv.app realizationModel).hom.app (CartesianSpace.mk 2)
      (WithLp.toLp 2 ![2, 5])) 1 0 = 5 := rfl

example : modelToRing.map (ringToModel.map evaluatePair) =
    fromNatTrans (toNatTrans evaluatePair) := rfl

end MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.ProductTests
