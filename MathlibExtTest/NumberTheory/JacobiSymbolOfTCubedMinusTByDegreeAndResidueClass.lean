/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiSymbolOfTCubedMinusTByDegreeAndResidueClass

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

open MetaMathlibExt Polynomial UniqueFactorizationMonoid

open scoped Classical in
example : let splitCubic : (ZMod 3)[X] := X^3-X
    let squareModulus := (splitCubic+1)^2
    ((normalizedFactors squareModulus).map (fun π ↦ quadraticCharFun (AdjoinRoot π)
      (AdjoinRoot.mk π splitCubic))).prod=1 := by
  let splitCubic : (ZMod 3)[X] := X^3-X
  let squareModulus := (splitCubic+1)^2
  change ((normalizedFactors squareModulus).map (fun π ↦ quadraticCharFun (AdjoinRoot π)
    (AdjoinRoot.mk π splitCubic))).prod=1
  have m : squareModulus.Monic := by dsimp [squareModulus,splitCubic]; monicity!
  have d : squareModulus.natDegree=6 := by dsimp [squareModulus,splitCubic]; compute_degree!
  have c : IsCoprime squareModulus splitCubic := ⟨1,-splitCubic-2,by dsimp [squareModulus]; ring⟩
  have E := (jacobi_symbol_of_t_cubed_minus_t_by_degree_and_residue_class squareModulus m
    (by omega) c).2.2.1
  have A : ∀ a : ZMod 3, squareModulus.eval a=1 := by
    intro a; simp only [squareModulus,splitCubic,eval_pow,eval_add,eval_one,eval_sub,eval_X]
    revert a; decide
  rw [E,d,A,A,A]; simp
