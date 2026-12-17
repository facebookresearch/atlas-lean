/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SeedEnumerationMajority
import Mathlib.Tactic

namespace SeedEnumerationMajorityTest
open Complexity.SeedEnumerationMajority Finset
private abbrev U := Fin 2 × Fin 2
private def E (x j : Fin 2) : U := (x,j)
private def answer (u : U) : Bool := decide (u ≠ (0,0))

-- Uniform source and seed give perfectly uniform coins. Only coin (0,0) is wrong, but its
-- row ties and returns false: majority failure is 1/2, exactly twice the uniform error 1/4.
example : (∀ T : Finset U, (∑ x : Fin 2, (1/2 : ℝ) * fraction E T x) = T.card / 4) ∧
    (univ.filter fun z : U ↦ answer z ≠ true).card = 1 ∧
    (univ.filter fun x : Fin 2 ↦ simulate E answer x ≠ true).card = 1 := by
  refine ⟨?_, by decide +kernel⟩
  intro T
  have h : (∑ x : Fin 2, (univ.filter fun j ↦ E x j ∈ T).card) = T.card := by
    revert T; decide +kernel
  simp only [fraction, Nat.cast_ofNat]
  have hc := congrArg (Nat.cast (R := ℝ)) h
  push_cast at hc
  rw [Fin.sum_univ_two] at hc ⊢; linarith

-- Exactly two calls are recorded, with a different outcome on the other source row.
example : transcript E answer 0 = [false,true] ∧ transcript E answer 1 = [true,true] ∧
    simulate E answer 0 = false ∧ simulate E answer 1 = true := by decide +kernel

-- Three out of eight seed values fail; the vote still returns the correct answer.
example : simulate (fun (_ : Unit) (j : Fin 8) ↦ j) (fun j ↦ decide (3 ≤ j.val)) () = true := by
  decide +kernel
end SeedEnumerationMajorityTest
