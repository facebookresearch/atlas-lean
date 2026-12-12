/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Complexity.ListDecodingPredicateReduction
import Mathlib.Tactic.NormNum

/-! # Finite checks for the list-decoding reduction

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Algorithm 24.3.1 and Lemma 24.3.7, pp. 469–470; the repetition code, swapped messages, decoder lists and numerical boundary tests here are independent diagnostics, not book examples.
-/

open Complexity.ListPredicate Finset

private def swapBits : Equiv.Perm Bool := Equiv.swap false true
private def rep (x : Bool) (_ : Fin 4) := x
private def predictor (z : Bool × Fin 4) : Bool := !z.1 && decide (2 ≤ z.2.val)
private def decoder (u : Fin 4 → Bool) : List Bool :=
  [false, true].filter fun b ↦ decide (hammingDist (rep b) u ≤ 1)

-- Closed distance-one coverage holds on every word, not just the two predictor outputs.
private lemma complete : Covers rep decoder (1 / 4) 2 := by
  intro u; refine ⟨(List.length_filter_le ..).trans (by decide), ?_⟩
  intro x hx; norm_num at hx
  simp [decoder, show x = false ∨ x = true from Bool.dichotomy x, hx]

-- The six correct padded predictions out of eight yield three quarters overall.
-- The second input has exactly two correct bits and is not within distance one.
example : predicted rep swapBits predictor = 3 / 4 ∧
    inverted swapBits (fun y ↦ (invert swapBits predictor decoder y).1) = 1 / 2 := by
  have hp : (univ.filter fun z ↦ predictor z = bit rep ((padded swapBits 4).symm z)).card = 6 :=
    by decide
  have hi : (univ.filter fun y ↦ (invert swapBits predictor decoder y).1 =
      some (swapBits.symm y)).card = 1 := by decide
  rw [predicted, hp, inverted, hi]; norm_num

-- Forward verification skips a spurious candidate, stops early on a match, and rejects
-- an empty list. Here it never guesses uniformly from the two candidates.
example : invert swapBits predictor (fun _ ↦ [false, true]) false = (some true, 2) ∧
    invert swapBits predictor (fun _ ↦ [false, true]) true = (some false, 1) ∧
    invert swapBits predictor decoder false = (none, 0) := by decide

-- For m=3, the bound on correct pairs is attained: one input reaches the cutoff, so
-- the upper bound is (3−1)·2 + (4−2)·1 = 6. Lowering the closed cutoff to 2 admits both.
example : let hits (x : Bool) := (univ.filter fun i ↦ predictor (swapBits x, i) = rep x i).card
    (univ.filter fun x ↦ 3 ≤ hits x).card = 1 ∧ (univ.filter fun x ↦ 2 ≤ hits x).card = 2 := by
  decide

-- Three hits out of four are enough. Use the general pointwise theorem, rather than
-- computing the inverter a second time; equality at the closed boundary matters here.
example : let A (z : Bool × Fin 4) := !z.1 && decide (z.2.val ≠ 0)
    (invert swapBits A decoder (swapBits true)).1 = some true := by
  intro A
  have hc : Covers rep decoder (1 - 3 / 4) 2 := by convert complete using 1; norm_num
  apply (recover rep swapBits swapBits.injective A decoder hc true ?_).1
  have he : (univ.filter fun i ↦ A (swapBits true, i) = rep true i).card = 3 := by decide
  rw [accuracy, he]; norm_num
