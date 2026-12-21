/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.CupCochain

/-! # Checks for the face order and coboundary sign of the singular cup product -/

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe u

variable {X : TopCat.{u}} {R : Type u}

private noncomputable abbrev generator {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :=
  (TopCat.toSSet.obj X).ιChainComplex (R := singularIntegralCoefficients) σ (ULift.up (1 : ℤ))

-- A triangle uses the edges 01 and 12 in that order, even for noncommutative coefficients.
example [NonUnitalRing R] (a b : (singularIntegralChainFunctor.obj X).X 1 ⟶ AddCommGrpCat.of R)
    (σ : (TopCat.toSSet.obj X) _⦋2⦌) :
    let S := TopCat.toSSet.obj X
    singularCochainCup a b (generator σ) = a (generator (S.δ 2 σ)) * b (generator (S.δ 0 σ)) := by
  intro S
  have h : AlexanderWhitney.frontInclusion 1 1 2 rfl = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  simpa only [AlexanderWhitney.frontFace, h, AlexanderWhitney.backFace,
    SimplicialObject.δ₀Iter_one, SimplicialObject.δ, S, generator] using
    singularCochainCup_apply_simplex a b σ

-- Both zero-cochains see the same vertex; in particular a value of one is a pointwise unit.
example [Ring R] (a b : (singularIntegralChainFunctor.obj X).X 0 ⟶ AddCommGrpCat.of R)
    (σ : (TopCat.toSSet.obj X) _⦋0⦌) (hb : b (generator σ) = 1) :
    singularCochainCup a b (generator σ) = a (generator σ) := by
  have hf : AlexanderWhitney.frontInclusion 0 0 0 rfl = 𝟙 _ := by ext i; rfl
  have hb' : AlexanderWhitney.backInclusion 0 0 0 rfl = 𝟙 _ := by ext i; rfl
  have e := singularCochainCup_apply_simplex a b σ
  change singularCochainCup a b (generator σ) = a (generator ((TopCat.toSSet.obj X).map
    (AlexanderWhitney.frontInclusion 0 0 0 rfl).op σ)) * b (generator ((TopCat.toSSet.obj X).map
    (AlexanderWhitney.backInclusion 0 0 0 rfl).op σ)) at e
  simpa [hf, hb', hb] using e

example [NonUnitalRing R] (a b : (singularIntegralChainFunctor.obj X).X 1 ⟶ AddCommGrpCat.of R) :
    let K := (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)
    K.d 2 3 (singularCochainCup a b) =
      (singularCochainCup (K.d 1 2 a) b : K.X 3) - (singularCochainCup a (K.d 1 2 b) : K.X 3) := by
  intro K
  have h := singularCochainCup_coboundary a b
  change K.d 2 3 (singularCochainCup a b) = (singularCochainCup (K.d 1 2 a) b : K.X 3) +
    (-1 : ℤ) ^ 1 • (singularCochainCup a (K.d 1 2 b) : K.X 3) at h
  simpa only [pow_one, neg_one_zsmul, sub_eq_add_neg] using h
