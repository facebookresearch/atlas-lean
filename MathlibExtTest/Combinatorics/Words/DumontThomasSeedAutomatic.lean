/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasSeedAutomatic
import MathlibExt.Combinatorics.Words.DumontThomasNegativeOffset
import Mathlib.Order.Filter.AtTopBot.Basic

open MetaMathlibExt MathlibExt.Combinatorics.Words.DumontThomasSeedAutomatic

private def double (a : Bool) : List Bool := [a, a]

private def word (n : ℤ) : Bool := if 0 ≤ n then true else false

private theorem branch_grows (a : Bool) :
    Filter.Tendsto (fun k => (morphIterate double k [a]).length) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun L => ⟨L, fun n hn => ?_⟩
  rw [morphIterate_length_of_uniform (k := 2) (fun _ => rfl), List.length_singleton, mul_one]
  exact hn.trans (Nat.lt_two_pow_self (n := n)).le

private theorem double_iterate_one (n : ℕ) (a : Bool) :
    morphIterate double 1 (List.replicate n a) = List.replicate (2 * n) a := by
  rw [morphIterate_succ, morphIterate_zero]
  induction n with
  | zero => simp [morphExtend_nil]
  | succ n ih =>
    rw [List.replicate_succ, show a :: List.replicate n a = [a] ++ List.replicate n a from rfl,
      morphExtend_append, morphExtend_singleton, ih, Nat.mul_succ]
    simp [double, List.replicate_succ]

private theorem word_growing : IsPeriodicPointWithGrowingSeed double word 1 := by
  apply IsPeriodicPointWithGrowingSeed.of_least_period
    (IsSubstitution.of_nonempty_images (a := true) (fun _ => by simp [double]) (branch_grows true))
    (IsTwoSidedPeriodicPoint.of_prefix_suffix (by decide) ?_ ?_)
    (fun _ hq => hq.one_le) (branch_grows _) (branch_grows _)
  · intro n i hi
    have he : ((List.range n).map fun j : ℕ => word j) = List.replicate n true := by
      simp [word]
    have h := (congrArg (morphIterate double 1) he).trans (double_iterate_one n true)
    rw [List.getElem_of_eq h]
    simp [word]
  · intro n i hi
    have hm : (List.range n).map (fun j : ℕ => word (-1 - (j : ℤ))) =
        List.replicate n false := by
      calc
        _ = (List.range n).map (fun _ => false) := by
          apply List.map_congr_left
          intro j _
          simp [word]; omega
        _ = _ := by simp
    have he : ((List.range n).reverse.map fun j : ℕ => word (-1 - (j : ℤ))) =
        List.replicate n false := by
      rw [List.map_reverse, hm, List.reverse_replicate]
    have h := (congrArg (morphIterate double 1) he).trans (double_iterate_one n false)
    rw [List.getElem_of_eq h]
    simp [word]; omega

private theorem rep_one : IsDumontThomasRep double word 1 1 [0, 1] := by
  let s : ℕ → List Bool × Bool := fun _ => ([true], true)
  apply IsDumontThomasRep.of_pos (k := 1) (s := s) (by decide) (by decide)
  · exact IsLetterAdmissibleSequence.of_top_prefix (isAdmissibleSequence_zero double s)
      (by simp [s, double, word])
  · simp [s]
  · simp [s, word, morphIterate_zero]

private theorem rep_neg_two : IsDumontThomasRep double word 1 (-2) [1, 0] := by
  let s : ℕ → List Bool × Bool := fun _ => ([], false)
  have hadm : IsLetterAdmissibleSequence double (word (-1)) s 0 :=
    IsLetterAdmissibleSequence.of_top_prefix (isAdmissibleSequence_zero double s)
      (by simp [s, double, word, List.prefix_cons_iff])
  have h := IsDumontThomasRep.of_neg_offset (k := 1) (s := s)
    word_growing.isTwoSidedPeriodicPoint (by decide) (by decide) hadm
  simp only [s, List.range_one, List.reverse_singleton, List.map_singleton, List.flatten_singleton,
    Nat.reduceSub, morphIterate_zero, morphIterate_succ,
    morphExtend_singleton, double, word, List.nil_append, List.length_nil, List.length_cons] at h
  exact h (by decide) (by decide)

-- Each signed word is exhibited independently of the automaticity theorem, and the run
-- is evaluated with the seed transitions and letter transitions, not with that theorem.
example : IsDumontThomasRep double word 1 0 [0] ∧
    seedAutomaton double (word (-1)) (word 0) [0] = some true := by
  exact ⟨isDumontThomasRep_zero .., by rw [seedAutomaton_zero_cons, substitutionAutomaton_nil]; rfl⟩

example : IsDumontThomasRep double word 1 (-1) [1] ∧
    seedAutomaton double (word (-1)) (word 0) [1] = some false := by
  exact ⟨isDumontThomasRep_neg_one .., by rw [seedAutomaton_one_cons, substitutionAutomaton_nil]; rfl⟩

example : IsDumontThomasRep double word 1 1 [0, 1] ∧
    seedAutomaton double (word (-1)) (word 0) [0, 1] = some true := by
  refine ⟨rep_one, ?_⟩
  rw [seedAutomaton_zero_cons, substitutionAutomaton_cons]
  simp [word, double, substitutionAutomaton_nil]

example : IsDumontThomasRep double word 1 (-2) [1, 0] ∧
    seedAutomaton double (word (-1)) (word 0) [1, 0] = some false := by
  refine ⟨rep_neg_two, ?_⟩
  rw [seedAutomaton_one_cons, substitutionAutomaton_cons]
  simp [word, double, substitutionAutomaton_nil]

example : seedAutomaton double (word (-1)) (word 0) [0, 1] = some (word 1) :=
  (seedAutomaton_dumontThomasRep double word 1 word_growing 1).2 _ rep_one
