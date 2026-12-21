/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OppositePairCutDispersion
import Mathlib.Tactic

/-! # Cut values from independent opposite-pair orientations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan outputs a uniformly random vertex subset as a cut. The constrained balanced coloring and its dispersion criterion are proved here. -/

open MathlibExt.Combinatorics.OppositePairCutDispersion
namespace OppositePairCutDispersionTest
-- With no pairs (`n = 0`) there are no cross-pair terms, and the score is the weight `d` alone.
example (x : BooleanCube.BoolCube 0) : score 4 (fun _ ↦ 0) (fun _ ↦ 0) x=4 := by
  simp [score]

private theorem only_pair : ∀ S : Finset (Fin 2), S.card = 2 → S = {0, 1} := by decide

-- Two pairs: equal representative signs cut `a {0, 1}`, opposite signs cut `b {0, 1}`.
example (d : ℝ) (a b : Finset (Fin 2) → ℝ) : score d a b (fun _ ↦ true) = d + a {0, 1} := by
  rw [score, Finset.sum_eq_single ({0, 1} : Finset (Fin 2))]
  · simp [BooleanCube.cubeChi, BooleanCube.cubeVal]; ring
  · intro S _ hS; exact ite_eq_right_iff.mpr fun h => absurd (only_pair S h) hS
  · simp

example (d : ℝ) (a b : Finset (Fin 2) → ℝ) : score d a b ![true, false] = d + b {0, 1} := by
  rw [score, Finset.sum_eq_single ({0, 1} : Finset (Fin 2))]
  · simp [BooleanCube.cubeChi, BooleanCube.cubeVal]; ring
  · intro S _ hS; exact ite_eq_right_iff.mpr fun h => absurd (only_pair S h) hS
  · simp
end OppositePairCutDispersionTest
