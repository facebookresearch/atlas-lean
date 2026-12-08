/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Reparametrization

/-! Two matrices on the Boolean parameter object are evaluated along different maps from a
single stage. The infinitesimal tuple at that stage depends on both variables, not just on
one of the two parameters. -/

noncomputable section

open CategoryTheory
open CategoryTheory.pairwiseInfinitesimals
open scoped CommRingObj RingObj

namespace IndependentReparametrizationTests

open ReparametrizationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev T := Bool × Bool
private def leftParameter : T ⟶ Bool := ↾Prod.fst
private def rightParameter : T ⟶ Bool := ↾Prod.snd

private def atParameter (q : T ⟶ Bool) (a : Coefficients Bool) (x : T ⟶ D₂) : T ⟶ D₂ :=
  CartesianMonoidalCategory.lift q x ≫ parameterMap K 2 2 Bool a

private theorem parameter_read (q : T ⟶ Bool) (a : Coefficients Bool) (x : T ⟶ D₂)
    (t : T) (j : Fin 2) : readCoordinate (atParameter q a x) t j =
      (a j 0) (q t) * readCoordinate x t 0 + (a j 1) (q t) * readCoordinate x t 1 := by
  rw [readCoordinate, atParameter, Category.assoc, parameterMap, reparametrize, liftPairwise_coord,
    Fin.sum_univ_two]
  rfl

private abbrev pulledLeft : Coefficients T := fun j i ↦ leftParameter ≫ firstMatrix j i
private abbrev pulledRight : Coefficients T := fun j i ↦ rightParameter ≫ secondMatrix j i
private abbrev successive :=
  atParameter rightParameter secondMatrix (atParameter leftParameter firstMatrix restrictedTuple)
private abbrev together := act (multiply pulledRight pulledLeft) restrictedTuple

-- The off-diagonal entries use different Boolean parameters at the same probe.
example : (pulledLeft 0 1 (false, true), pulledRight 0 1 (false, true)) = (2, 3) ∧
    (pulledLeft 0 1 (true, false), pulledRight 0 1 (true, false)) = (0, 0) := ⟨rfl, rfl⟩

-- The tuple is not read back from either of those parameters alone.
example : (readCoordinate restrictedTuple (false, false) 0,
    readCoordinate restrictedTuple (false, true) 0,
    readCoordinate restrictedTuple (true, false) 0) = (7, 21, 21) := by
  simp only [restricted_tuple_read]
  decide

-- This crosses the false fibre of the first matrix with the true fibre of the second.
example : (readCoordinate successive (false, true) 0, readCoordinate successive (false, true) 1) =
    (0, 21) ∧
    (readCoordinate together (false, true) 0, readCoordinate together (false, true) 1) =
      (0, 21) := by
  constructor
  · simp only [parameter_read, restricted_tuple_read]
    decide
  · simp only [act_read, restricted_tuple_read, multiply_read]
    decide

-- The other mixed probe reads a different first coordinate on both original routes.
example :
    (readCoordinate successive (true, false) 0, readCoordinate successive (true, false) 1) =
    (35, 21) ∧
    (readCoordinate together (true, false) 0, readCoordinate together (true, false) 1) =
      (35, 21) := by
  constructor
  · simp only [parameter_read, restricted_tuple_read]
    decide
  · simp only [act_read, restricted_tuple_read, multiply_read]
    decide

private abbrev reversed :=
  atParameter leftParameter firstMatrix (atParameter rightParameter secondMatrix restrictedTuple)
private abbrev sameParameter :=
  atParameter leftParameter secondMatrix (atParameter leftParameter firstMatrix restrictedTuple)

-- Reversing the matrices or taking both entries at the left parameter changes the output.
example : (readCoordinate reversed (false, true) 0,
    readCoordinate sameParameter (false, true) 0,
    readCoordinate successive (false, true) 0) = (21, 35, 0) := by
  simp only [parameter_read, restricted_tuple_read]
  decide

end IndependentReparametrizationTests
