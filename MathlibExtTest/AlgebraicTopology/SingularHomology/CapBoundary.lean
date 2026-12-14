/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CapBoundary

/-! # Tests of the shared vertex, coboundary sign, and zero extension -/

open CategoryTheory AlgebraicTopology SingularCap
open scoped Simplicial

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

local notation "S" => TopCat.toSSet.obj X
local notation "A" => ModuleCat.of R R
local notation "K" => SSet.chainComplex S A

private noncomputable abbrev gen {n : ℕ} (σ : S _⦋n⦌) :=
  ((S).ιChainComplex (R := A) σ).hom 1

-- Capping a triangle with a one-cochain evaluates the edge 01 and retains edge 12.
example (a : (K).X 1 ⟶ A) (σ : S _⦋2⦌) :
    (cap a 2 1 rfl).hom (gen σ) = a.hom (gen ((S).δ 2 σ)) • gen (R := R) ((S).δ 0 σ) := by
  have h : AlexanderWhitney.frontInclusion 1 1 2 rfl = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have val := cap_apply_simplex a (show 1 + 1 = 2 by rfl) σ
  simp only [AlexanderWhitney.frontFace, h, AlexanderWhitney.backFace,
    SimplicialObject.δ₀Iter_one, SimplicialObject.δ] at val
  exact val

-- In odd degree the coboundary term is positive and the source-boundary term negative.
example (a : (K).X 1 ⟶ A) :
    cap a 2 1 rfl ≫ boundary 1 =
      cap ((K).d 2 1 ≫ a) 2 0 rfl - boundary 2 ≫ cap a 1 0 rfl := by
  have h := cap_boundary a 1
  simp only [pow_one, neg_one_zsmul, neg_sub] at h
  exact h

-- Degree one minus degree two is genuinely a zero module; it is not the vertex-chain module.
example (a : (K).X 2 ⟶ A) : cap a 1 (-1) (by decide) = 0 :=
  cap_of_negative_target a (by decide) (by decide)
