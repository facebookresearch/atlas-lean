/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.LocalKmerSelectionDensity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Examples of local word selection -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open Cslib.Bioinformatics.LocalKmerSelectionDensity
open scoped BigOperators

private def rankLetter (x : Fin 1 → ℕ) := x 0

-- Three overlapping width-two windows choose starts 1, 1, and 2. The tie goes left.
example : (minimizer (by decide : 0 < 1) 1 rankLetter).positions ![4, 1, 1, 3] = {1, 2} := by
  decide

-- A proper prefix of one minimizer window yields no selection.
example : (minimizer (by decide : 0 < 1) 2 rankLetter).positions ![2, 1] = ∅ := by decide

-- On the two overlapping triples, only the first has its least letter in the middle.
example : (syncmer (by decide : 0 < 1) (by decide : 0 < 2) rankLetter {1}).positions
    ![3, 0, 2, 1] = {0} := by decide

example : (syncmer (by decide : 0 < 1) (by decide : 0 < 2) rankLetter {0, 2}).positions
    ![3, 0, 2, 1] = {1} := by decide

example : ¬ WindowGuarantee (syncmer (by decide : 0 < 1) (by decide : 0 < 2) rankLetter {1}) 7 :=
  open_no_windowGuarantee 0 _ _ _ (by decide) _

-- A minimum in the middle survives the shift; a new smaller last score replaces it.
private def scores : ℕ → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | _ => 0

example : (pick scores 1 0, pick scores 1 1, pick scores 1 2) = (1, 1, 3) := by decide

-- Equal word values at distinct selected starts remain distinct occurrences.
example : (bottomLetters 1).positions ![2, 0, 1, 0] = {1, 3} := by decide

-- In a binary word of length two, only the pair (1,0) has its leftmost minimum at offset one.
-- This tests the limiting density of the overlapping-window method, not just a local count.
open Finset in
example : HasDensity (fun _ : Unit => syncmer (by decide : 0 < 1) (by decide : 0 < 1)
    (fun w : Fin 1 → Fin 2 => w 0) {1}) (1 / 4) := by
  let P (_ : Unit) (w : Fin 2 → Fin 2) :=
    firstMin (by decide : 0 < 2) ((fun x : Fin 1 → Fin 2 => x 0) ∘ mers 1 1 w) ∈ ({1} : Finset _)
  let : ∀ u, DecidablePred (P u) := fun u w => by unfold P; infer_instance
  have hp (u : Unit) : (𝔼 W, if P u W then (1 : ℝ) else 0) = 1 / 4 := by
    rw [expect_eq_sum_div_card, sum_boole, card_univ]
    have hc : (univ.filter (P u)).card = 1 := by decide +revert
    norm_num [hc, Fintype.card_fun]
  have h := hasDensity_pointwise (by decide : 0 < 2) P
  simp only [hp, expect_const univ_nonempty] at h
  exact h
