/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePolynomialComposition
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The substitutions `(Y + XY, X)` and `(Y, X + Y²)` have the same linear part, the swap.
On an order-two tuple over `ZMod 27`, their composition depends on the order and differs
from composing their linear parts.
-/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTuplePolynomialCompositionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev Pol := MvPolynomial (Fin 2) (T ⟶ R)

private def value (i : Fin 2) : R := if i = 0 then 3 else 21
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ value i

private theorem words (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ i j k : Fin 2, value i * value j * value k = 0) (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry words

private def evaluation : (T ⟶ R) →+* R where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def read (x : T ⟶ D) (i : Fin 2) : R := evaluation (x ≫ coord R 2 2 i)

private theorem read_input (i : Fin 2) : read input i = value i :=
  congrArg evaluation (higherInfinitesimalsTuple.lift_coord R 2 2 entry words i)

open MvPolynomial (X aeval bind₁ constantCoeff)

private def p (j : Fin 2) : Pol := if j = 0 then X 1 + X 0 * X 1 else X 0
private def q (j : Fin 2) : Pol := if j = 0 then X 1 else X 0 + X 1 ^ 2
private def swap (j : Fin 2) : Pol := if j = 0 then X 1 else X 0

private theorem hp (j : Fin 2) : constantCoeff (p j) = 0 := by
  unfold p
  split <;> simp

private theorem hq (j : Fin 2) : constantCoeff (q j) = 0 := by
  unfold q
  split <;> simp

private theorem hswap (j : Fin 2) : constantCoeff (swap j) = 0 := by
  unfold swap
  split <;> simp

private abbrev substTuple (f : Fin 2 → Pol) (hf : ∀ j, constantCoeff (f j) = 0) (x : T ⟶ D) :=
  pointedPolynomialSubstitution R 2 f hf x

private abbrev forward := substTuple q hq (substTuple p hp input)
private abbrev reverse := substTuple p hp (substTuple q hq input)
private abbrev composed := substTuple (fun j ↦ bind₁ p (q j))
  (fun j ↦ constantCoeff_bind₁_of_pointed p hp (q j) (hq j)) input
private abbrev linearOnly := substTuple swap hswap (substTuple swap hswap input)

example : forward = composed := pointedPolynomialSubstitution_comp R 2 p hp q hq input

example : substTuple X (fun _ ↦ by simp) input = input :=
  pointedPolynomialSubstitution_X R 2 input

private theorem read_subst (f : Fin 2 → Pol) (hf : ∀ j, constantCoeff (f j) = 0)
    (x : T ⟶ D) (i : Fin 2) : read (substTuple f hf x) i =
      evaluation (aeval (fun j ↦ x ≫ coord R 2 2 j) (f i)) :=
  congrArg evaluation (pointedPolynomialSubstitution_coord R 2 f hf x i)

private theorem read_p (x : T ⟶ D) :
    (read (substTuple p hp x) 0, read (substTuple p hp x) 1) =
      (read x 1 + read x 0 * read x 1, read x 0) := by
  rw [read_subst, read_subst]
  change (evaluation (aeval (fun i ↦ x ≫ coord R 2 2 i) (X 1 + X 0 * X 1)),
    evaluation (aeval (fun i ↦ x ≫ coord R 2 2 i) (X 0))) = _
  simp only [read, map_add, map_mul, MvPolynomial.aeval_X]

private theorem read_q (x : T ⟶ D) :
    (read (substTuple q hq x) 0, read (substTuple q hq x) 1) =
      (read x 1, read x 0 + read x 1 ^ 2) := by
  rw [read_subst, read_subst]
  change (evaluation (aeval (fun i ↦ x ≫ coord R 2 2 i) (X 1)),
    evaluation (aeval (fun i ↦ x ≫ coord R 2 2 i) (X 0 + X 1 ^ 2))) = _
  simp only [read, map_add, map_pow, MvPolynomial.aeval_X]

private theorem read_swap (x : T ⟶ D) :
    (read (substTuple swap hswap x) 0, read (substTuple swap hswap x) 1) =
      (read x 1, read x 0) := by
  rw [read_subst, read_subst]
  change (evaluation (aeval (fun i ↦ x ≫ coord R 2 2 i) (X 1)),
    evaluation (aeval (fun i ↦ x ≫ coord R 2 2 i) (X 0))) = _
  simp only [read, MvPolynomial.aeval_X]

private theorem forward_values : (read forward 0, read forward 1) = (3, 12) := by
  rw [forward, read_q]
  have h₀ : read (substTuple p hp input) 0 = read input 1 + read input 0 * read input 1 :=
    congrArg Prod.fst (read_p input)
  have h₁ : read (substTuple p hp input) 1 = read input 0 := congrArg Prod.snd (read_p input)
  rw [h₀, h₁, read_input, read_input]
  decide

/-- Evaluate the composed polynomials directly using the algebra homomorphism `bind₁`. -/
example : (read composed 0, read composed 1) = (3, 12) := by
  rw [composed, read_subst, read_subst]
  change (evaluation (aeval (fun i ↦ input ≫ coord R 2 2 i) (bind₁ p (X 1))),
    evaluation (aeval (fun i ↦ input ≫ coord R 2 2 i) (bind₁ p (X 0 + X 1 ^ 2)))) = _
  simp only [map_add, map_pow, MvPolynomial.bind₁_X_right]
  change (evaluation (aeval (fun i ↦ input ≫ coord R 2 2 i) (X 0 : Pol)),
    evaluation (aeval (fun i ↦ input ≫ coord R 2 2 i) (X 1 + X 0 * X 1 : Pol)) +
      evaluation (aeval (fun i ↦ input ≫ coord R 2 2 i) (X 0 : Pol)) ^ 2) = _
  simp only [map_add, map_mul, MvPolynomial.aeval_X]
  change (read input 0, read input 1 + read input 0 * read input 1 + read input 0 ^ 2) = _
  rw [read_input, read_input]
  decide

private theorem reverse_values : (read reverse 0, read reverse 1) = (21, 21) := by
  rw [reverse, read_p]
  have h₀ : read (substTuple q hq input) 0 = read input 1 := congrArg Prod.fst (read_q input)
  have h₁ : read (substTuple q hq input) 1 = read input 0 + read input 1 ^ 2 :=
    congrArg Prod.snd (read_q input)
  rw [h₀, h₁, read_input, read_input]
  decide

private theorem linear_values : (read linearOnly 0, read linearOnly 1) = (3, 21) := by
  rw [linearOnly, read_swap]
  have h₀ : read (substTuple swap hswap input) 0 = read input 1 :=
    congrArg Prod.fst (read_swap input)
  have h₁ : read (substTuple swap hswap input) 1 = read input 0 :=
    congrArg Prod.snd (read_swap input)
  rw [h₀, h₁, read_input, read_input]
  decide

example : forward ≠ reverse := by
  intro h
  have hf := forward_values
  rw [h, reverse_values] at hf
  exact (by decide : ((21, 21) : R × R) ≠ (3, 12)) hf

example : read forward 1 ≠ read linearOnly 1 := by
  have hf : read forward 1 = 12 := congrArg Prod.snd forward_values
  have hl : read linearOnly 1 = 21 := congrArg Prod.snd linear_values
  rw [hf, hl]
  decide

end HigherTuplePolynomialCompositionTest
