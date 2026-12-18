/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesNullMeasurableLimAvgValue

/-!
# Tests for null measurability of the limit-average word value

Instances of `Cslib.Automata.WordProbability.nullMeasurable_limAvgValue` under the uniform
binary source. The first automaton tracks the last letter and pays one for each `true`, so its
value is the upper frequency of `true`; the second automaton only reads `true`, so a word has a
run exactly when it never contains `false`. The corollaries give almost-everywhere
measurability, null measurability of the distribution events, and of the event that a word
has no run.
-/

namespace CSLibExtTest.TheoryOfComputation.WeightedWordProbabilitiesNullMeasurableLimAvgValue

open MeasureTheory Cslib.Automata.WordProbability

/-- Track the last letter, paying one for each `true`. -/
private def lastLetter : WeightedNFA Bool Bool where
  step _ a := {a}
  start := Set.univ
  accept := Set.univ
  weight _ a _ _ := if a then 1 else 0

/-- Only the letter `true` is enabled; each step pays two. -/
private def onlyTrue : WeightedNFA Bool Unit where
  step _ a := {_u | a = true}
  start := Set.univ
  accept := Set.univ
  weight _ _ _ _ := 2

/-- The upper frequency of `true` is null measurable under the uniform source. -/
example : NullMeasurable lastLetter.limAvgValue (MarkovSource.uniform Bool).wordLaw :=
  nullMeasurable_limAvgValue lastLetter (MarkovSource.uniform Bool)

/-- The same value is almost everywhere measurable. -/
example : AEMeasurable lastLetter.limAvgValue (MarkovSource.uniform Bool).wordLaw :=
  (nullMeasurable_limAvgValue lastLetter (MarkovSource.uniform Bool)).aemeasurable

/-- The distribution event at threshold one half is null measurable. -/
example : NullMeasurableSet {w | lastLetter.limAvgValue w ≤ ((1 / 2 : ℝ) : EReal)}
    (MarkovSource.uniform Bool).wordLaw :=
  nullMeasurable_limAvgValue lastLetter (MarkovSource.uniform Bool) measurableSet_Iic

/-- The event that a word has no run of `onlyTrue` is null measurable. -/
example : NullMeasurableSet {w | ¬ Nonempty (onlyTrue.InfiniteRun w)}
    (MarkovSource.uniform Bool).wordLaw := by
  have h := nullMeasurable_limAvgValue onlyTrue (MarkovSource.uniform Bool)
    (measurableSet_singleton (⊤ : EReal))
  simpa only [Set.preimage, Set.mem_singleton_iff, WeightedNFA.limAvgValue_eq_top_iff] using h

/-- On the all-`true` word, `onlyTrue` has value two, so its value is not constantly infinite. -/
example : onlyTrue.limAvgValue (fun _ => true) = ((2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · exact onlyTrue.limAvgValue_le 2 2 (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) _
      ⟨fun _ => (), trivial, fun _ => rfl⟩
  · exact onlyTrue.le_limAvgValue 2 2 (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) _

end CSLibExtTest.TheoryOfComputation.WeightedWordProbabilitiesNullMeasurableLimAvgValue
