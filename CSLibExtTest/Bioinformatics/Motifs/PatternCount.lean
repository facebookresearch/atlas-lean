/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.PatternCount.MarkovSource

/-!
# Pattern counts under Markov sources: tests

The checks cover the pattern count (overlapping occurrences, several words ending at one
position, the empty word), a three-state automaton for the texts ending with `ab` that is not non
`2`-ambiguous, the window refinement that makes an automaton non `d`-ambiguous, the truncation
`T_{n+1}` of a polynomial, the cost of the truncated binary powers, the algorithms on an empty
list of sequences, and an order-`1` Markov chain (the constant text under a Dirac measure), which
shows that the hypotheses of the main theorem can hold.
-/

@[expose] public section

set_option autoImplicit false

open Cslib.Bioinformatics.Motifs.PatternCount
open MeasureTheory Polynomial

/-! ### Pattern counts -/

/-- `aa` ends at positions `2`, `3` and `4` of `aaaa`: overlapping occurrences all count. -/
example : patternCount {[0, 0]} [0, 0, 0, 0] = 3 := by decide

/-- `a` and `ba` both end at position `2` of `ba`, which counts once. -/
example : patternCount {[0], [1, 0]} [1, 0] = 1 := by decide

/-- The empty word ends at every position `1 ≤ i ≤ n`. -/
example : patternCount {[]} [0, 1, 2] = 3 := by decide

/-- With every word longer than `d`, no occurrence ends within the first `d` letters. -/
example : countFrom 1 {[0, 0]} [0, 0, 0] = patternCount {[0, 0]} [0, 0, 0] :=
  countFrom_eq_patternCount (by decide) _

/-! ### Non-ambiguous automata -/

/-- The three-state automaton for the texts over `{a, b} = {0, 1}` that end with `ab`: the state
counts how much of `ab` has just been read. -/
private def abAutomaton : DFA (Fin 2) (Fin 3) where
  step q c := if c = 0 then 1 else if q = 1 then 2 else 0
  start := 0
  accept := {2}

private theorem suffix_append_singleton_iff {l x : List (Fin 2)} {a c : Fin 2} :
    l ++ [a] <:+ x ++ [c] ↔ l <:+ x ∧ a = c := by
  rw [← List.reverse_prefix]
  simp [and_comm]

private theorem abAutomaton_eval (x : List (Fin 2)) :
    (abAutomaton.eval x = 2 ↔ [0, 1] <:+ x) ∧ (abAutomaton.eval x = 1 ↔ [0] <:+ x) := by
  induction x using List.reverseRecOn with
  | nil => decide
  | append_singleton x c ih =>
    have h1 : [0, 1] <:+ x ++ [c] ↔ [0] <:+ x ∧ 1 = c :=
      suffix_append_singleton_iff (l := [0]) (a := 1)
    have h2 : [0] <:+ x ++ [c] ↔ 0 = c := by
      simp
    rw [DFA.eval_append_singleton, h1, h2, ← ih.2]
    generalize abAutomaton.eval x = q
    fin_cases q <;> fin_cases c <;> decide

/-- The automaton recognizes the texts that end with `ab`. -/
example : abAutomaton.accepts = patternLanguage {[0, 1]} := by
  ext x
  rw [DFA.mem_accepts, mem_patternLanguage]
  simpa [abAutomaton] using (abAutomaton_eval x).1

/-- Both `aa` and `ba` lead the start state to the state `1`, so the automaton is not non
`2`-ambiguous. -/
example : ¬ IsNonAmbiguous abAutomaton 2 := by
  intro h
  have h00 : ([0, 0] : List (Fin 2)) ∈
      {a : List (Fin 2) | a.length = 2 ∧ ∃ p, abAutomaton.evalFrom p a = 1} :=
    ⟨rfl, 0, by decide⟩
  have h10 : ([1, 0] : List (Fin 2)) ∈
      {a : List (Fin 2) | a.length = 2 ∧ ∃ p, abAutomaton.evalFrom p a = 1} :=
    ⟨rfl, 0, by decide⟩
  exact absurd (h 1 h00 h10) (by decide)

/-- Keeping the last `2` letters in the state makes it non `2`-ambiguous, with the same language. -/
example : IsNonAmbiguous (withWindow abAutomaton 2) 2 ∧
    (withWindow abAutomaton 2).accepts = abAutomaton.accepts :=
  ⟨isNonAmbiguous_withWindow _ _, withWindow_accepts _ _⟩

/-- The window holds the last letters read: after `abba` with `d = 2`, it holds `ba`. -/
example : ((withWindow abAutomaton 2).eval [0, 1, 1, 0]).2.1 = [1, 0] := by decide

/-! ### Truncation and binary powers -/

/-- `T₂(1 + y + y² + y³) = 1 + y + 2 y²`: the terms of degree above `1` are lumped in degree `2`. -/
example : (truncate 1 (1 + X + X ^ 2 + X ^ 3 : ℝ[X])).coeff 0 = 1 ∧
    (truncate 1 (1 + X + X ^ 2 + X ^ 3 : ℝ[X])).coeff 1 = 1 ∧
    (truncate 1 (1 + X + X ^ 2 + X ^ 3 : ℝ[X])).coeff 2 = 2 ∧
    (truncate 1 (1 + X + X ^ 2 + X ^ 3 : ℝ[X])).coeff 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_truncate_of_le (by norm_num)]
    simp [coeff_X, coeff_X_pow]
  · rw [coeff_truncate_of_le le_rfl]
    simp [coeff_X, coeff_one, coeff_X_pow]
  · rw [coeff_truncate_succ]
    simp [coeff_X, coeff_one, coeff_X_pow, Finset.sum_range_succ]
    norm_num
  · rw [coeff_truncate]
    simp

/-- The binary powers of a `1 × 1` matrix: `A⁷` costs `6` products, the bound `2 ⌊log₂ 7⌋ + 2`,
and `A⁸` costs `5`. -/
example (A : Matrix (Fin 1) (Fin 1) ℝ[X]) :
    (truncPow 3 A 7).time = 6 ∧ (truncPow 3 A 8).time = 5 := by
  constructor <;> simp [truncPow_time, truncPow_zero]

/-- With no sequence, every algorithm returns `1`. -/
example (n : ℕ) (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    propagate (ι := Fin 2) n [] = 1 ∧ recyclePowers n P Q 0 [] = 1 ∧
      (recycleBinaryPowers n P Q 0 []).ret = 1 := by
  refine ⟨rfl, rfl, rfl⟩

/-! ### An order-`1` Markov chain -/

/-- The constant text `X₁ X₂ ⋯ = 1 1 ⋯` over the alphabet `{0, 1}`. -/
private def constText : ℕ → Unit → Fin 2 := fun _ _ => 1

private theorem textPrefix_constText (i : ℕ) (ω : Unit) :
    textPrefix constText i ω = List.replicate i 1 := by
  simp [textPrefix, constText, List.ofFn_const]

private theorem measureReal_dirac_unit (p : Prop) [Decidable p] :
    (Measure.dirac ()).real {_ω : Unit | p} = if p then 1 else 0 := by
  split_ifs with h <;> simp [h]

/-- Under the Dirac measure, the constant text is an order-`1` Markov chain of length `3`, with
the starting distribution and the transition probabilities of the letter `1`. -/
example : IsOrderMarkovChain (Measure.dirac ()) constText 1 3
    (fun a => if a.toList = [1] then 1 else 0) (fun _ _ b => if b = 1 then 1 else 0) := by
  refine ⟨fun _ => measurable_const, fun a => ?_, fun x h hx b => ?_, fun _ _ _ _ b => ?_,
    fun _ _ _ _ => by simp⟩
  · simp only [textPrefix_constText, measureReal_dirac_unit, List.replicate_one]
    simp [eq_comm]
  · simp only [textPrefix_constText, measureReal_dirac_unit]
    by_cases hx' : List.replicate x.length (1 : Fin 2) = x
    · rw [ite_eq_left hx', one_mul, List.replicate_succ', ← hx']
      by_cases hb : b = 1 <;> simp [hb, eq_comm]
    · rw [ite_eq_right hx', zero_mul, ite_eq_right]
      intro heq
      rw [List.replicate_succ'] at heq
      exact hx' (List.append_inj' heq rfl).1
  · split_ifs <;> norm_num
