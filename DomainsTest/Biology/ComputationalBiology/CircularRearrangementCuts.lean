/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CircularRearrangementCuts
import Mathlib.Tactic.NormNum

/-!
# Tests for the cuts of rearrangements of a circular genome
-/

open Domains.Biology.ComputationalBiology.CircularRearrangementCuts Finset

/-! Example 4.3 of the source: inverting positions `2, 3, 4` of `5` cuts after positions `1`
and `4`; positions are `0`-indexed here. -/

example : cuts (inversion (1 : ZMod 5) 3 (by norm_num)).1 = {0, 3} := by decide

/-! Exchanging the first two regions of three cuts all three junctions. -/

example : cuts (segPerm (0 : ZMod 3) 1 0 1 false false (by norm_num)).1 = univ := by decide

/-! A rotation and a flip cut nothing. -/

example : cuts (dihedralPerm 5 (.r 2)) = ∅ := by decide
example : cuts (dihedralPerm 5 (.sr 1)) = ∅ := by decide

/-! Brute force over all `48` signed permutations of `3` regions, by number of cuts. -/

example : (univ.filter fun e : (ZMod 3 → Bool) × Equiv.Perm (ZMod 3) =>
    (cuts (signedEquiv.symm e).1).card = 0).card = 6 := by decide

example : (univ.filter fun e : (ZMod 3 → Bool) × Equiv.Perm (ZMod 3) =>
    (cuts (signedEquiv.symm e).1).card = 1).card = 0 := by decide

example : (univ.filter fun e : (ZMod 3 → Bool) × Equiv.Perm (ZMod 3) =>
    (cuts (signedEquiv.symm e).1).card = 2).card = 18 := by decide

example : (univ.filter fun e : (ZMod 3 → Bool) × Equiv.Perm (ZMod 3) =>
    (cuts (signedEquiv.symm e).1).card = 3).card = 24 := by decide

/-! Brute force over the `48` signed permutations of `4` regions that fix `(0, +)`, one in each
coset: `1, 0, 6, 16, 25` cosets with `0, …, 4` cuts, the row `n = 4` of the source's Table 3. -/

example : (univ.filter fun e : (ZMod 4 → Bool) × Equiv.Perm (ZMod 4) =>
    (signedEquiv.symm e).1 (0, false) = (0, false) ∧
      (cuts (signedEquiv.symm e).1).card = 0).card = 1 := by decide

example : (univ.filter fun e : (ZMod 4 → Bool) × Equiv.Perm (ZMod 4) =>
    (signedEquiv.symm e).1 (0, false) = (0, false) ∧
      (cuts (signedEquiv.symm e).1).card = 1).card = 0 := by decide

example : (univ.filter fun e : (ZMod 4 → Bool) × Equiv.Perm (ZMod 4) =>
    (signedEquiv.symm e).1 (0, false) = (0, false) ∧
      (cuts (signedEquiv.symm e).1).card = 2).card = 6 := by decide

example : (univ.filter fun e : (ZMod 4 → Bool) × Equiv.Perm (ZMod 4) =>
    (signedEquiv.symm e).1 (0, false) = (0, false) ∧
      (cuts (signedEquiv.symm e).1).card = 3).card = 16 := by decide

example : (univ.filter fun e : (ZMod 4 → Bool) × Equiv.Perm (ZMod 4) =>
    (signedEquiv.symm e).1 (0, false) = (0, false) ∧
      (cuts (signedEquiv.symm e).1).card = 4).card = 25 := by decide

/-! The formula against the source's Table 4: `1, 0, 1, 4, 25, 208, 2121, 25828`. -/

example : pureOptCount 0 = 1 ∧ pureOptCount 1 = 0 ∧ pureOptCount 2 = 1 ∧ pureOptCount 3 = 4 ∧
    pureOptCount 4 = 25 ∧ pureOptCount 5 = 208 ∧ pureOptCount 6 = 2121 ∧
    pureOptCount 7 = 25828 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! The row `n = 7` of the source's Table 3, from the theorem. -/

example : (Nat.card {q : Genome 7 // (genomeCuts q).card = 4} : ℤ) = 875 := by
  rw [card_genome_cuts_card]; decide

example : (Nat.card {q : Genome 7 // (genomeCuts q).card = 7} : ℤ) = 25828 := by
  rw [card_genome_cuts_card]; decide
