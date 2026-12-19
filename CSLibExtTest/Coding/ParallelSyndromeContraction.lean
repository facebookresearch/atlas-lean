/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ParallelSyndromeContraction
import Mathlib.Tactic

/-! # Parallel syndrome examples, with and without sufficient expansion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problems 4.10 and 5.5(3), pp. 126, 161–162. The finite graphs and
counterexamples below are tests of the local bounds, not examples in the book.
-/

open ParallelSyndromeContraction Finset
open scoped symmDiff

-- Three degree-12 rows, private blocks of 12 except that bits 0 and 1 share check 0.
private def sparse (x : Fin 3) := univ.filter fun r : Fin 36 =>
  if x = 1 then r = 0 ∨ (13 ≤ r.val ∧ r.val < 24) else r.val / 12 = x.val

example : (∀ x, (sparse x).card = 12) ∧ Expands sparse 12 3 24 := by unfold Expands; decide +kernel

-- The shared check has TWO erroneous neighbors, so is silent. The other 22 checks vote.
-- Both errors are corrected in one parallel round, within the certified radius 2 ≤ 21/8.
example : let E : Finset (Fin 3) := {0, 1}
    0 ∉ syndrome sparse E ∧ (syndrome sparse E).card = 22 ∧ flips sparse 12 E = E ∧
      decode sparse 12 1 E = ∅ := by decide +kernel

-- A degree-three graph with two shared checks but no such expansion. One bad bit, `0`, fools
-- the two other bits exactly at the inclusive threshold: the simultaneous round flips all three
-- bits and leaves the errors `{1, 2}`, whereas correcting bit `0` alone would clear the
-- syndrome. Two bad bits, `{0, 1}`, cancel on the shared checks: no bit reaches the threshold,
-- so the decoder stalls (a sequential decoder with the same threshold would stall as well).
private def dense (x : Fin 3) := univ.filter fun r : Fin 5 => r.val < 2 ∨ r.val = 2 + x.val
example : (∀ x, (dense x).card = 3) ∧ ¬Expands dense 3 3 24 ∧
    flips dense 3 {0} = univ ∧ decode dense 3 1 {0} = {1, 2} ∧
    flips dense 3 {0, 1} = ∅ ∧ decode dense 3 3 {0, 1} = {0, 1} := by unfold Expands; decide +kernel

-- A nonzero codeword: both variables meet one shared check. Compare syndromes after adding
-- a one-bit error to the codeword 11; using the transmitted bits as errors would be wrong.
example : let H (_ : Bool) : Finset Unit := univ
    syndrome H univ = ∅ ∧ syndrome H (univ ∆ {true}) = syndrome H {true} ∧
    syndrome H {true} ≠ ∅ := by decide +kernel

-- A certified expander where an error really does survive the first parallel round. Every bit
-- owns 23 dedicated incidences; each leaf also touches one check of the center. Nine erroneous
-- leaves cancel nine checks at the erroneous center, below its 16-vote threshold.
private def bank : Finset (Fin 24) := univ.erase 23
private def star (x : Fin 12) : Finset (Fin 12 × Fin 24) :=
  ({x} ×ˢ bank) ∪ {(0, if x = 0 then 23 else ⟨x.val, by omega⟩)}
private def ten : Finset (Fin 12) := univ.filter fun x => x.val < 10

example : (∀ x, (star x).card = 24) ∧ Expands star 24 12 24 := by
  refine ⟨by decide +kernel, fun S _ => ?_⟩
  have h : S ×ˢ bank ⊆ neighbors star S := by
    intro r hr; obtain ⟨hx, hy⟩ := mem_product.mp hr
    apply mem_filter.mpr; refine ⟨mem_univ _, card_pos.mpr ⟨r.1, mem_filter.mpr ⟨hx, ?_⟩⟩⟩
    exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, hy⟩)
  have hh := card_le_card h
  rw [card_product, show bank.card = 23 by decide] at hh; omega

set_option maxRecDepth 8192 in
example : decode star 24 1 ten = {0} ∧ decode star 24 2 ten = ∅ := by decide +kernel
