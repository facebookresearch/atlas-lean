/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SmoothCodeRetrieval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two correlated smooth queries

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(1)–(2), pp. 272–273; the exercise asks only for separate-server privacy and a local radius. The two-coordinate code, coalition distinction, tight exposure and null-coin checks below are finite diagnostics devised here.
-/

open Coding.SmoothRetrieval Cslib.Crypto.PrivateInformationRetrieval Finset
open scoped ENNReal

private def ask (i r s : Fin 2) : Fin 2 := if i = 0 ∨ s = 0 then r else 1 - r

-- The first message bit is replicated; the second is the parity of two second components.
private noncomputable def toy : Decoder 2 2 2 (Bool × Bool) (Fin 2) where
  encode x j := (x 0, (j != 0) && x 1)
  coins := PMF.uniformFintype (Fin 2)
  query := ask
  combine i _ a := if i = 0 then (a 0).1 else (a 0).2 ^^ (a 1).2

private lemma smooth_toy : Smooth toy := by
  constructor
  · have eq : ∀ x i r, run toy (toy.encode x) i r = x i := by decide
    intro x i; exact (toy.coins.toOuterMeasure_apply_eq_one_iff _).mpr fun r _ ↦ eq x i r
  · intro i s; ext j : 1
    simp only [toy, PMF.map_apply, tsum_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply,
      Fintype.card_fin]; fin_cases i <;> fin_cases s <;> fin_cases j <;> norm_num [ask]

-- Both query marginals are uniform, and the four-symbol answers cost two bits each.
example : (scheme toy).PerfectlyCorrect ∧ (scheme toy).PerfectlyPrivate ∧
    (scheme toy).communication = 6 := by
  have H := retrieval toy smooth_toy
  exact ⟨H.1, H.2.2.1, H.2.2.2.trans (by decide)⟩

private abbrev both := (univ : Finset (Fin 2))
private def same (f : both → Fin 2) := decide (f ⟨0, mem_univ _⟩ = f ⟨1, mem_univ _⟩)

-- Testing query equality perfectly distinguishes the diagonal law from the shifted law.
private lemma observed (i : Fin 2) : ((scheme toy).coalitionLaw both i).map same =
    PMF.pure (decide (i = 0)) := by
  rw [coalition, PMF.map_comp]
  have he : (same ∘ (fun r (s : both) ↦ toy.query i r s)) = Function.const _ (decide (i = 0)) := by
    funext r
    exact (show ∀ j t, same (fun s : both ↦ toy.query j t s) = decide (j = 0) by decide) i r
  rw [he, PMF.map_const]

example : ¬ (scheme toy).TPrivate 2 := by
  intro H; have eq := congrArg (PMF.map same) (H both (by decide) 0 1)
  rw [observed, observed] at eq; have hh := congrArg (fun p : PMF Bool ↦ p true) eq
  norm_num [PMF.pure_apply] at hh

-- Transmit the zero database and change both components only at position zero. Request 0
-- reads twice at the same position; request 1 always reads both. The latter attains qδ=1.
private def damagedWord (j : Fin 2) := (decide (j = 0), decide (j = 0))
example : hammingDist damagedWord (toy.encode fun _ ↦ false) = 1 ∧
    chance toy.coins {r | run toy damagedWord 0 r ≠ false} = 1 / 2 ∧
    chance toy.coins {r | run toy damagedWord 1 r ≠ false} = 1 := by
  refine ⟨by decide, ?_, ?_⟩ <;>
    norm_num [chance, PMF.toOuterMeasure_apply_fintype, Set.indicator_apply, Fin.sum_univ_two,
      toy, run, ask, damagedWord, Bool.xor]
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]; norm_num

-- The same damaged set attains both marginal-only exposure bounds, at different indices.
example : touch toy 0 {0} = 1 / 2 ∧ touch toy 1 {0} = 1 := by
  have lo : {r | ∃ s, toy.query 0 r s ∈ ({0} : Finset (Fin 2))} = ({0} : Set (Fin 2)) := by
    ext r; fin_cases r <;> decide
  have hi : {r | ∃ s, toy.query 1 r s ∈ ({0} : Finset (Fin 2))} = Set.univ := by
    ext r; fin_cases r <;> decide
  rw [touch, touch, lo, hi]; norm_num [chance, toy, PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_apply_fintype, Fin.sum_univ_two]

-- With one code position, a pure coin can ignore a second, incorrect null branch. The
-- constructed scheme is still correct for that branch in the API's all-coins sense.
private noncomputable def nullBranch : Decoder 1 1 1 Bool Bool where
  coins := PMF.pure false
  query _ _ _ := 0
  encode x _ := x 0
  combine _ r a := if r then !(a 0) else a 0

example : (scheme nullBranch).PerfectlyCorrect ∧
    run nullBranch (nullBranch.encode fun _ ↦ false) 0 true = true := by
  refine ⟨(retrieval nullBranch ⟨?_, ?_⟩).1, by decide⟩
  · intro x i; simp [nullBranch, run, Subsingleton.elim i 0]
  · intro i s; ext j : 1; rw [Subsingleton.elim j 0]; simp [nullBranch, PMF.pure_apply]
