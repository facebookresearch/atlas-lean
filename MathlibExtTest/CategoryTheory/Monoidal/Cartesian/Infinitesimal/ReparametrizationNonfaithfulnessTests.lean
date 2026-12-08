/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Reparametrization
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Distinct scalar matrices can act identically on first-order infinitesimals. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.pairwiseInfinitesimals
open CategoryTheory.higherInfinitesimalsTuple (coord)
open scoped CommRingObj RingObj

namespace ReparametrizationNonfaithfulnessTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def scalarMatrix {q : ℕ} (a : ZMod q) : Matrix (Fin 1) (Fin 1) (ZMod q) :=
  Matrix.of fun _ _ ↦ a

private def atStage {q : ℕ} {T : Type} (a : Matrix (Fin 1) (Fin 1) (ZMod q)) :
    Fin 1 → Fin 1 → (T ⟶ ZMod q) :=
  fun j i ↦ ↾fun _ ↦ a j i

private theorem squareZero4 (a : ZMod 4) : a * a = 0 → a = 0 ∨ a = 2 := by
  intro ha
  fin_cases a
  · exact Or.inl rfl
  · exact False.elim ((by decide : (1 : ZMod 4) * 1 ≠ 0) ha)
  · exact Or.inr rfl
  · exact False.elim ((by decide : (3 : ZMod 4) * 3 ≠ 0) ha)

-- These are different one-by-one matrices, not two descriptions of the same entries.
example : scalarMatrix (1 : ZMod 4) ≠ scalarMatrix 3 := by
  intro h
  have h₀ := congrArg (fun a : Matrix (Fin 1) (Fin 1) (ZMod 4) ↦ a 0 0) h
  exact (by decide : (1 : ZMod 4) ≠ 3) h₀

-- Their original reparametrizations agree at every Type stage on every input tuple.
example (T : Type) (x : T ⟶ pairwiseInfinitesimals (ZMod 4) 1) :
    reparametrize (ZMod 4) 1 1 (atStage (scalarMatrix 1)) x =
      reparametrize (ZMod 4) 1 1 (atStage (scalarMatrix 3)) x := by
  apply higherInfinitesimalsTuple.hom_ext (ZMod 4) 1 1
  intro j
  simp only [reparametrize_coord, Fin.sum_univ_one]
  apply ConcreteCategory.hom_ext _ _
  intro t
  let d : ZMod 4 := (x ≫ coord (ZMod 4) 1 1 0) t
  have hx := ((pairwiseInfinitesimals.homEquiv (ZMod 4) 1 T) x).2 0 0
  change (x ≫ coord (ZMod 4) 1 1 0) * (x ≫ coord (ZMod 4) 1 1 0) = 0 at hx
  have hd : d * d = 0 := congrArg (fun f : T ⟶ ZMod 4 ↦ f t) hx
  change (1 : ZMod 4) * d = 3 * d
  rcases squareZero4 d hd with h | h <;> rw [h] <;> decide

private def inputCoord {q : ℕ} (a : ZMod q) : Bool ⟶ ZMod q :=
  ↾fun b ↦ if b then a else 0

private def input {q : ℕ} (a : ZMod q) (ha : a * a = 0) :
    Bool ⟶ pairwiseInfinitesimals (ZMod q) 1 :=
  liftPairwise (ZMod q) 1 (fun _ ↦ inputCoord a) fun _ _ ↦ by
    apply ConcreteCategory.hom_ext _ _
    intro b
    change (if b then a else 0) * (if b then a else 0) = 0
    cases b <;> simp [ha]

private theorem readInput {q : ℕ} (c a : ZMod q) (ha : a * a = 0) (b : Bool) :
    (reparametrize (ZMod q) 1 1 (atStage (scalarMatrix c)) (input a ha) ≫
      coord (ZMod q) 1 1 0) b = c * (if b then a else 0) := by
  simp only [reparametrize_coord, Fin.sum_univ_one, input, liftPairwise_coord]
  rfl

-- Both maps read the nonzero coordinate independently, not via their equality.
example :
    (reparametrize (ZMod 4) 1 1 (atStage (scalarMatrix 1))
      (input (2 : ZMod 4) (by decide)) ≫ coord (ZMod 4) 1 1 0) true = 2 ∧
    (reparametrize (ZMod 4) 1 1 (atStage (scalarMatrix 3))
      (input (2 : ZMod 4) (by decide)) ≫ coord (ZMod 4) 1 1 0) true = 2 := by
  constructor <;> rw [readInput] <;> decide

-- The same entries act differently on the square-zero coordinate 3 in ZMod 9.
example :
    (reparametrize (ZMod 9) 1 1 (atStage (scalarMatrix 1))
      (input (3 : ZMod 9) (by decide)) ≫ coord (ZMod 9) 1 1 0) true = 3 ∧
    (reparametrize (ZMod 9) 1 1 (atStage (scalarMatrix 3))
      (input (3 : ZMod 9) (by decide)) ≫ coord (ZMod 9) 1 1 0) true = 0 := by
  constructor <;> rw [readInput] <;> decide

end ReparametrizationNonfaithfulnessTests
