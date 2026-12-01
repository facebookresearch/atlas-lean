/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.InformationFlow.OutputNoninterference

/-! Regression tests for output observations and termination-insensitive noninterference. -/

namespace Cslib.Security.InformationFlow.Tests

private inductive Stage where
  | start | middle | done

private abbrev Config := Stage × (Bool × Bool)

-- Every run first emits its low input. The `false` secret then emits `false`. The `true`
-- secret either stops or emits a second value, as specified by `secondHigh` at that low input.
private def next (secondHigh : Bool → Option Bool) : Config → Option (Bool × Config)
  | (.start, low, high) => some (low, .middle, low, high)
  | (.middle, low, false) => some (false, .done, low, false)
  | (.middle, low, true) => (secondHigh low).map fun out => (out, .done, low, true)
  | (.done, _, _) => none

private def system (secondHigh : Bool → Option Bool) : LTS Config Bool where
  Tr q o t := next secondHigh q = some (o, t)

@[local simp] private theorem tr_iff {secondHigh : Bool → Option Bool} {q t : Config} {o : Bool} :
    (system secondHigh).Tr q o t ↔ next secondHigh q = some (o, t) := Iff.rfl

private theorem deterministic (secondHigh : Bool → Option Bool) (q : Config) :
    Set.Subsingleton {p : Bool × Config | (system secondHigh).Tr q p.1 p.2} := by
  rintro ⟨a, t⟩ ha ⟨b, u⟩ hb
  exact Option.some.inj (ha.symm.trans hb)

private def stops (_ : Bool) : Option Bool := none
private def leaks (low : Bool) : Option Bool := if low then some true else none

-- Invert the first step of a run when the test fixture gives a specific transition.
private theorem run_cons {secondHigh : Bool → Option Bool} {s t q : Config} {out a : Bool}
    {trace : List Bool} (h : next secondHigh s = some (out, t)) :
    (system secondHigh).MTr s (a :: trace) q ↔ a = out ∧ (system secondHigh).MTr t trace q := by
  constructor
  · intro run
    obtain ⟨u, hu, hrest⟩ := LTS.MTr.cons_iff.mp run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((tr_iff.mp hu).symm.trans h))
    exact ⟨rfl, hrest⟩
  · rintro ⟨rfl, hrest⟩
    exact .stepL (tr_iff.mpr h) hrest

-- The empty unmarked observation is possible for both secrets; the empty marked one is not.
example (low : Bool) : outputKnowledge (system stops) .start low ([], false) = Set.univ := by
  ext high
  simp [mem_outputKnowledge_unmarked_iff]

example (low : Bool) : outputKnowledge (system stops) .start low ([], true) = ∅ := by
  ext high
  rw [mem_outputKnowledge_marked_iff]
  simp only [LTS.MTr.nil_iff, exists_eq_left', LTS.IsTerminal, Set.mem_empty_iff_false]
  exact ⟨fun h => h low (.middle, low, high) rfl, False.elim⟩

-- With fixed low input, both secrets produce the first output. Only `true` then has no
-- further output. The second output `false` is possible only for the `false` secret.
example (low : Bool) : outputKnowledge (system stops) .start low ([low], false) = Set.univ := by
  ext high
  simp [mem_outputKnowledge_unmarked_iff, next]

example (low : Bool) : outputKnowledge (system stops) .start low ([low], true) = {true} := by
  ext high
  simp only [mem_outputKnowledge_marked_iff,
    run_cons (secondHigh := stops) (s := (.start, low, high)) (t := (.middle, low, high)) rfl,
    true_and, LTS.MTr.nil_iff, exists_eq_left']
  cases high with
  | false =>
    simp only [Set.mem_singleton_iff, Bool.false_eq_true]
    exact ⟨fun h => h false (.done, low, false) (tr_iff.mpr rfl), False.elim⟩
  | true => simp [LTS.IsTerminal, next, stops]

example (low : Bool) : outputKnowledge (system stops) .start low ([low, false], false) = {false} := by
  ext high
  rw [mem_outputKnowledge_unmarked_iff]
  cases high <;> simp [LTS.MTr.cons_iff, next, stops]

example (low : Bool) : outputKnowledge (system stops) .start low ([low, false], true) = {false} := by
  ext high
  simp only [mem_outputKnowledge_marked_iff,
    run_cons (secondHigh := stops) (s := (.start, low, high)) (t := (.middle, low, high)) rfl,
    true_and]
  cases high with
  | false =>
    simp only [run_cons (secondHigh := stops) (s := (.middle, low, false))
      (t := (.done, low, false)) rfl, true_and, LTS.MTr.nil_iff, exists_eq_left']
    simp [LTS.IsTerminal, next]
  | true => simp [next, stops]

private theorem stops_next {low high a : Bool} {trace : List Bool} {q : Config}
    (h : (system stops).MTr (.start, low, high) (trace ++ [a]) q) :
    (trace = [] ∧ a = low) ∨ (trace = [low] ∧ a = false) := by
  cases trace with
  | nil => exact Or.inl ⟨rfl, ((run_cons (t := (.middle, low, high)) rfl).mp h).1⟩
  | cons first rest =>
    obtain ⟨hfirst, hrest⟩ := (run_cons (t := (.middle, low, high)) rfl).mp h
    cases high with
    | true => cases rest <;> simp [LTS.MTr.cons_iff, next, stops] at hrest
    | false =>
      cases rest with
      | nil =>
        exact Or.inr ⟨congrArg List.singleton hfirst,
          ((run_cons (t := (.done, low, false)) rfl).mp hrest).1⟩
      | cons second rest =>
        have hlast := ((run_cons (t := (.done, low, false)) rfl).mp hrest).2
        cases rest <;> simp [LTS.MTr.cons_iff, next] at hlast

-- Knowing that there was a second output rules out one secret, but its value is forced.
example : TerminationInsensitiveNoninterference ⟨system stops, deterministic stops⟩ .start := by
  apply (terminationInsensitiveNoninterference_iff _ _).mpr
  rintro low trace a b ⟨_, _, ha⟩ ⟨_, _, hb⟩
  rcases stops_next ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> symm <;> simpa using stops_next hb

-- At low input `true`, the two possible second outputs identify distinct secrets.
example : outputKnowledge (system leaks) .start true ([true, false], false) = {false} := by
  ext high
  rw [mem_outputKnowledge_unmarked_iff]
  cases high <;> simp [LTS.MTr.cons_iff, next, leaks]

example : outputKnowledge (system leaks) .start true ([true, true], false) = {true} := by
  ext high
  rw [mem_outputKnowledge_unmarked_iff]
  cases high <;> simp [LTS.MTr.cons_iff, next, leaks]

-- Client: use the public criterion to refute security with two explicit runs.
example : ¬ TerminationInsensitiveNoninterference ⟨system leaks, deterministic leaks⟩ .start := by
  intro h
  have h₀ : (system leaks).MTr (.start, true, false) [true, false] (.done, true, false) :=
    .stepL (s2 := (.middle, true, false)) (tr_iff.mpr rfl) (LTS.MTr.single _ (tr_iff.mpr rfl))
  have h₁ : (system leaks).MTr (.start, true, true) [true, true] (.done, true, true) :=
    .stepL (s2 := (.middle, true, true)) (tr_iff.mpr rfl) (LTS.MTr.single _ (tr_iff.mpr rfl))
  have contra := (terminationInsensitiveNoninterference_iff _ _).mp h true [true] false true
    ⟨false, _, h₀⟩ ⟨true, _, h₁⟩
  cases contra

-- A command with no possible nonempty trace satisfies the condition vacuously.
example : TerminationInsensitiveNoninterference ⟨system leaks, deterministic leaks⟩ .done := by
  apply (terminationInsensitiveNoninterference_iff _ _).mpr
  rintro low trace a _ ⟨high, q, h⟩ _
  cases trace <;> simp [LTS.MTr.cons_iff, next] at h

end Cslib.Security.InformationFlow.Tests
