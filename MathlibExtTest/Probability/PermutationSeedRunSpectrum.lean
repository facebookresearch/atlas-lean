/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PermutationSeedRunSpectrum
import Mathlib.Tactic

/-! # Failure spectra of permutation-seed repetitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, tail inequalities and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan compares independent and pairwise independent repetitions. This exact accounting for deterministic permutation orbits is derived here. -/

open MathlibExt.Probability.PermutationSeedRunSpectrum Finset
namespace PermutationSeedRunSpectrumTest
-- In a five-cycle with three consecutive bad seeds, bad-window counts start 5,3,2,1,0.
-- The decrement from one to two steps is one run entrance.
private def rot : Equiv.Perm (Fin 5) := finRotate 5
private def B : Finset (Fin 5) := {0,1,2}
example : count rot B 2 = 2 ∧ count rot B 3 = 1 := by
  classical
  have two (i : Fin 5) : bad rot B 2 i ↔ i ∈ B ∧ rot i ∈ B := by simp [bad]
  have three (i : Fin 5) : bad rot B 3 i ↔ i ∈ B ∧ rot i ∈ B ∧ rot (rot i) ∈ B := by
    simp [bad]
  unfold count
  rw [Finset.filter_congr (fun i _ ↦ two i), Finset.filter_congr (fun i _ ↦ three i)]
  decide +kernel

-- The window of length three starting at seed zero is bad; the one of length four is not.
example : bad rot B 3 0 ∧ ¬bad rot B 4 0 := by
  simp only [bad, and_true]
  decide +kernel
end PermutationSeedRunSpectrumTest
