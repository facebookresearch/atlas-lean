/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesSumExpectationMemIcc

/-!
# Tests for `sum_expectation_mem_Icc`
-/

namespace Cslib.Automata.WordProbability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

/-- From the initial state, emit one letter before reaching the state that can stop. -/
private noncomputable def oneLetter : StoppingSource Bool Bool where
  initial := some false
  row s := if s then PMF.pure none else PMF.pure (some (true, true))
  reachesStop s := by
    cases s
    · refine ⟨true, Relation.ReflTransGen.single ⟨true, ?_⟩, ?_⟩ <;> simp [PMF.pure_apply]
    · exact ⟨true, .refl, by simp [PMF.pure_apply]⟩

private theorem oneLetter_wordMass (w : List Bool) :
    oneLetter.wordMass w = if w = [true] then 1 else 0 := by
  cases w with
  | nil => simp [StoppingSource.wordMass, oneLetter, pathMass, PMF.pure_apply]
  | cons a w =>
    cases a <;> cases w <;>
      simp [StoppingSource.wordMass, oneLetter, pathMass, PMF.pure_apply]

private theorem expectedLength_of_single_word (M : StoppingSource Bool Bool) (u : List Bool)
    (mass : ∀ w, M.wordMass w = if w = u then 1 else 0) :
    M.expectedLength = (u.length : ℝ≥0∞) := by
  rw [StoppingSource.expectedLength, lintegral_countable']
  simp only [StoppingSource.wordLaw_singleton, mass]
  rw [tsum_eq_single u]
  · simp
  · intro w hw
    simp [hw]

/-- The only accepted word traverses the single enabled edge once. -/
private def oneEdge (c : ℚ) : WeightedNFA Bool Bool where
  step s a := {t | s = false ∧ a = true ∧ t = true}
  start := {false}
  accept := {true}
  weight _ _ _ _ := c

private theorem oneEdge_mean (c : ℚ) :
    signedMean oneLetter.wordLaw (oneEdge c).sumValue = ((c : ℝ) : EReal) := by
  have bounds : ∀ s a t (h : t ∈ (oneEdge c).step s a), (oneEdge c).weight s a t h ∈
      Set.Icc c c := fun _ _ _ _ => ⟨le_rfl, le_rfl⟩
  have accepts (w : List Bool) (hw : 0 < oneLetter.wordMass w) : w ∈ (oneEdge c).toNFA.accepts := by
    have h : w = [true] := by simpa [oneLetter_wordMass, ite_eq_right_iff] using hw.ne'
    subst w
    apply NFA.mem_accepts.mpr
    exact ⟨true, rfl, NFA.mem_evalFrom_iff_exists.mpr
      ⟨false, rfl, NFA.mem_evalFrom_iff_nonempty_path.mpr
        ⟨.cons true false true true [] ⟨rfl, rfl, rfl⟩ (.nil true)⟩⟩⟩
  have hlength : oneLetter.expectedLength = 1 := by
    simpa using expectedLength_of_single_word oneLetter [true] oneLetter_wordMass
  simpa [hlength, Set.Icc_self] using
    sum_expectation_mem_Icc (oneEdge c) oneLetter c c bounds accepts

example : signedMean oneLetter.wordLaw (oneEdge 2).sumValue = ((2 : ℝ) : EReal) := by
  simpa using oneEdge_mean 2

example : signedMean oneLetter.wordLaw (oneEdge (-2)).sumValue = ((-2 : ℝ) : EReal) := by
  simpa using oneEdge_mean (-2)

/-- With no enabled edges, there is still an accepting path on the empty word. -/
private def emptyWordOnly : WeightedNFA Bool Unit where
  step _ _ := ∅
  start := Set.univ
  accept := Set.univ
  weight _ _ _ h := h.elim

example : signedMean ({ oneLetter with initial := none } : StoppingSource Bool Bool).wordLaw
    emptyWordOnly.sumValue = 0 := by
  let M : StoppingSource Bool Bool := { oneLetter with initial := none }
  have mass (w : List Bool) : M.wordMass w = if w = [] then 1 else 0 := rfl
  have hlength : M.expectedLength = 0 := by
    simpa using expectedLength_of_single_word M [] mass
  have accepts (w : List Bool) (hw : 0 < M.wordMass w) :
      w ∈ emptyWordOnly.toNFA.accepts := by
    have h : w = [] := by simpa [mass, ite_eq_right_iff] using hw.ne'
    subst w
    exact NFA.mem_accepts.mpr ⟨(), trivial, NFA.mem_evalFrom_iff_exists.mpr
      ⟨(), trivial, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨.nil ()⟩⟩⟩
  simpa [hlength, Set.Icc_self] using
    sum_expectation_mem_Icc emptyWordOnly M 1 (-1) (fun _ _ _ h => h.elim) accepts

end Cslib.Automata.WordProbability
