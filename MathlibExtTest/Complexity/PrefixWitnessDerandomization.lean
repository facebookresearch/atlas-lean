/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrefixWitnessDerandomization
import Mathlib.Tactic

/-! # Ambiguous prefix decisions and an off-promise witness

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.5, Problem 2.11(2)–(3), pp. 45–46. The thresholds, Boolean oracles,
transcripts and verifier below are finite test cases supplied here.
-/

open PrefixWitnessDerandomization Finset
open scoped BigOperators

private def good (p : List Bool) : ℝ := if p = [false, false] then 0 else 1
private noncomputable def cut (k : ℕ) : ℝ :=
  if k = 0 then 1 / 4 else if k = 1 then 1 / 2 else 2 / 3
private def reply (b : Bool) (k : ℕ) (q : List Bool) :=
  if k = 0 then decide (q ≠ [false, false]) else if q = [false] then b else true

private theorem leaf (f : List Bool → ℝ) (p : List Bool) : density f 0 p = f p := by
  simp [density]

-- The false child at the root has density exactly one half. Both choices are legal, including
-- answering no on [false] and then yes on its extension [false,true].
private theorem legal (b : Bool) : Admissible 2 good cut (reply b) := by
  intro k hk q hq
  interval_cases k
  · by_cases h : q = [false, false] <;> norm_num [leaf, good, cut, reply, h]
  · cases q with
    | nil => simp at hq
    | cons x xs =>
      have hx : xs = [] := by simpa using hq
      subst xs
      cases x <;> cases b <;> norm_num [PrefixWitnessDerandomization.split, leaf, good, cut, reply]

example : walk (reply true) 2 [] = ([false, true], [(1, [false]), (0, [false, false])]) ∧
    walk (reply false) 2 [] = ([true, false], [(1, [false]), (0, [true, false])]) := by decide

example (b : Bool) : 1 / 4 ≤ good (walk (reply b) 2 []).1 := by
  apply preserve (legal b) 2 [] (by decide)
  norm_num [PrefixWitnessDerandomization.split, leaf, good, cut]

private def candidate (p : List Bool) : Fin 3 :=
  if p = [false, false, false] then 1 else if p = [true, true, true] then 0 else 2
private def verify (y : Fin 3) (r : Bool) : Bool :=
  if y = 0 then false else if y = 1 then r else true
private def maReply (k : ℕ) (q : List Bool) : Bool := decide (k ≠ 0 ∨ q ≠ [true, true, true])

-- Six of eight search seeds land in the yes set {2}, and a no witness {0} really can occur.
-- The chosen leaf 000 is instead the unpromised witness 1; its verifier accepts on one fair coin.
example : #{z : Fin 3 → Bool | candidate (List.ofFn z) = 2} = 6 ∧
    #{z : Fin 3 → Bool | candidate (List.ofFn z) = 0} = 1 ∧
    candidate (walk maReply 3 []).1 = 1 ∧ #{r | verify 1 r = true} = 1 := by decide

-- The oracle producing the off-promise witness is legal for the *actual* randomized verifier.
example : Admissible 3 (fun p => 𝔼 c, if verify (candidate p) c then (1 : ℝ) else 0)
    (floorAt 3) maReply := by
  have hv (y : Fin 3) : (𝔼 c, if verify y c then (1 : ℝ) else 0) =
      (if y = 0 then 0 else if y = 1 then 1 / 2 else 1) := by
    simp only [expect, card_univ, Fintype.card_bool, Fintype.sum_bool]
    fin_cases y <;> norm_num [verify, NNRat.smul_def]
  simp_rw [hv]
  intro k hk q hq
  rcases q with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, ts⟩⟩⟩⟩ <;> simp at hq <;> try omega
  all_goals interval_cases k <;> try omega
  all_goals cases x
  all_goals try cases y
  all_goals try cases z
  all_goals norm_num [maReply, floorAt, PrefixWitnessDerandomization.split, leaf, candidate]
