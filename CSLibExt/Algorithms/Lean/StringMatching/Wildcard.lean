/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# Wildcard prefix matching

A pattern matches from the start of a list. A literal consumes one equal symbol, a star
consumes any finite sequence, and an end anchor requires the remaining input to be empty.
Once the pattern is exhausted, any remaining input is accepted.

Adapted from the Lean formalization of RFC 9309, sections 2.2.2 and 2.2.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StringMatching.Wildcard

universe u

/-- A single literal symbol, a star wildcard, or an end-of-input anchor. -/
inductive Atom (α : Type u) where
  /-- Match one occurrence of the given symbol. -/
  | literal (symbol : α)
  /-- Match any finite sequence of symbols. -/
  | star
  /-- Require the remaining input to be empty. -/
  | endOfInput
  deriving DecidableEq, Repr

/-- Relational semantics of prefix patterns with stars and end anchors. -/
inductive Matches {α : Type u} : List (Atom α) → List α → Prop where
  /-- An exhausted pattern accepts the remaining input. -/
  | done (cs : List α) : Matches [] cs
  /-- A literal consumes an equal leading symbol. -/
  | literal {ps : List (Atom α)} {cs : List α} (b : α) :
      Matches ps cs → Matches (.literal b :: ps) (b :: cs)
  /-- A star can be skipped without consuming input. -/
  | starZero {ps : List (Atom α)} {cs : List α} :
      Matches ps cs → Matches (.star :: ps) cs
  /-- A star can consume a leading symbol and stay in the pattern. -/
  | starMore {ps : List (Atom α)} {cs : List α} (b : α) :
      Matches (.star :: ps) cs → Matches (.star :: ps) (b :: cs)
  /-- At empty input, proceed with the rest of the pattern. -/
  | endOfInput {ps : List (Atom α)} :
      Matches ps [] → Matches (.endOfInput :: ps) []

/-! ### Executable matcher

The states of the automaton are pattern suffixes. Each input symbol advances all live states
and duplicate states are merged. -/

/-- The pattern suffixes reachable without consuming input by skipping leading wildcards. -/
def epsClosure {α : Type u} : List (Atom α) → List (List (Atom α))
  | [] => [[]]
  | .literal b :: ps => [.literal b :: ps]
  | .star :: ps => (.star :: ps) :: epsClosure ps
  | .endOfInput :: ps => [.endOfInput :: ps]

/-- The states reached when a state consumes the symbol `c`. An exhausted pattern accepts
any remaining input. A wildcard can consume `c` and stay live. -/
def consume {α : Type u} [DecidableEq α] (c : α) : List (Atom α) → List (List (Atom α))
  | [] => [[]]
  | .literal b :: ps => if b = c then [ps] else []
  | .star :: ps => [.star :: ps]
  | .endOfInput :: _ => []

/-- Whether a state matches the empty remaining input. -/
def acceptsEmpty {α : Type u} : List (Atom α) → Bool
  | [] => true
  | .literal _ :: _ => false
  | .star :: ps => acceptsEmpty ps
  | .endOfInput :: ps => acceptsEmpty ps

/-- The live states after the symbol `c`, without duplicates. -/
def advance {α : Type u} [DecidableEq α] (c : α) (qs : List (List (Atom α))) : List (List (Atom α)) :=
  (qs.flatMap fun q => (epsClosure q).flatMap (consume c)).eraseDups

/-- Run the automaton from the live states `qs`. An exhausted pattern accepts any remaining input. -/
def runStates {α : Type u} [DecidableEq α] : List (List (Atom α)) → List α → Bool
  | qs, [] => qs.any acceptsEmpty
  | qs, c :: cs => qs.any List.isEmpty || runStates (advance c qs) cs

/-- Whether the pattern matches from the beginning of the input. -/
def matchPattern {α : Type u} [DecidableEq α] (ps : List (Atom α)) (cs : List α) : Bool :=
  runStates [ps] cs

/-- `acceptsEmpty` decides matching of the empty input. -/
theorem acceptsEmpty_iff {α : Type u} (ps : List (Atom α)) : acceptsEmpty ps = true ↔ Matches ps [] := by
  induction ps with
  | nil => exact ⟨fun _ => .done [], fun _ => rfl⟩
  | cons a ps ih =>
    cases a with
    | literal b =>
      simp only [acceptsEmpty, Bool.false_eq_true, false_iff]
      intro h
      cases h
    | star =>
      rw [acceptsEmpty, ih]
      refine ⟨.starZero, fun h => ?_⟩
      cases h with
      | starZero h => exact h
    | endOfInput =>
      rw [acceptsEmpty, ih]
      refine ⟨.endOfInput, fun h => ?_⟩
      cases h with
      | endOfInput h => exact h

/-- A state in the closure of `q` matches only inputs that `q` matches. -/
theorem epsClosure_sound {α : Type u} {q q' : List (Atom α)} {cs : List α} (hq : q' ∈ epsClosure q)
    (h : Matches q' cs) : Matches q cs := by
  induction q with
  | nil =>
    simp only [epsClosure, List.mem_singleton] at hq
    exact hq ▸ h
  | cons a ps ih =>
    cases a with
    | literal b =>
      simp only [epsClosure, List.mem_singleton] at hq
      exact hq ▸ h
    | star =>
      simp only [epsClosure, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h
      · exact .starZero (ih hq)
    | endOfInput =>
      simp only [epsClosure, List.mem_singleton] at hq
      exact hq ▸ h

/-- A state reached by consuming `c` matches the rest of the input only if its source state
matches the input with `c` in front. -/
theorem consume_sound {α : Type u} [DecidableEq α] {c : α} {q q' : List (Atom α)}
    {cs : List α} (hq : q' ∈ consume c q) (h : Matches q' cs) : Matches q (c :: cs) := by
  match q, hq with
  | [], hq =>
    simp only [consume, List.mem_singleton] at hq
    subst hq
    exact .done _
  | .literal b :: ps, hq =>
    simp only [consume] at hq
    split at hq
    · next hb =>
      simp only [List.mem_singleton] at hq
      subst hq hb
      exact .literal _ h
    · simp at hq
  | .star :: ps, hq =>
    simp only [consume, List.mem_singleton] at hq
    subst hq
    exact .starMore c h
  | .endOfInput :: ps, hq => simp [consume] at hq

/-- Every match of an input that starts with `c` passes through a state reached by consuming
`c` from the closure of the start state. -/
theorem step_complete {α : Type u} [DecidableEq α] {q : List (Atom α)} {c : α} {cs : List α}
    (h : Matches q (c :: cs)) :
    ∃ q₁ ∈ epsClosure q, ∃ q' ∈ consume c q₁, Matches q' cs := by
  generalize hs : c :: cs = s at h
  induction h with
  | done _ => exact ⟨[], by simp [epsClosure], [], by simp [consume], .done cs⟩
  | @literal ps s' b hps _ =>
    injection hs with hc hrest
    subst hc hrest
    exact ⟨.literal c :: ps, by simp [epsClosure], ps, by simp [consume], hps⟩
  | @starZero ps s' _ ih =>
    obtain ⟨q₁, hq₁, q', hq', hm⟩ := ih hs
    exact ⟨q₁, by simp [epsClosure, hq₁], q', hq', hm⟩
  | @starMore ps s' b hps _ =>
    injection hs with hc hrest
    subst hc hrest
    exact ⟨.star :: ps, by simp [epsClosure], .star :: ps, by simp [consume], hps⟩
  | endOfInput _ _ => exact absurd hs (List.cons_ne_nil c cs)

/-- The automaton accepts exactly when some live state matches the remaining input. -/
theorem runStates_iff {α : Type u} [DecidableEq α] (qs : List (List (Atom α))) (cs : List α) :
    runStates qs cs = true ↔ ∃ q ∈ qs, Matches q cs := by
  induction cs generalizing qs with
  | nil => simp [runStates, List.any_eq_true, acceptsEmpty_iff]
  | cons c cs ih =>
    simp only [runStates, Bool.or_eq_true, List.any_eq_true, List.isEmpty_iff, ih, advance,
      List.mem_eraseDups, List.mem_flatMap]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q', ⟨q, hq, q₁, hq₁, hq'⟩, hm⟩)
      · exact ⟨[], hq, .done _⟩
      · exact ⟨q, hq, epsClosure_sound hq₁ (consume_sound hq' hm)⟩
    · rintro ⟨q, hq, hm⟩
      obtain ⟨q₁, hq₁, q', hq', hm'⟩ := step_complete hm
      exact Or.inr ⟨q', ⟨q, hq, q₁, hq₁, hq'⟩, hm'⟩

/-- The executable matcher accepts exactly the inputs in the relational semantics. -/
theorem matchPattern_iff {α : Type u} [DecidableEq α] (ps : List (Atom α)) (cs : List α) :
    matchPattern ps cs = true ↔ Matches ps cs := by
  simp [matchPattern, runStates_iff]

/-- Every Boolean match has a derivation in the relational semantics. -/
theorem matchPattern_sound {α : Type u} [DecidableEq α] (ps : List (Atom α)) (cs : List α) :
    matchPattern ps cs = true → Matches ps cs :=
  (matchPattern_iff ps cs).mp

/-- A relational match is always found by the executable matcher, including every wildcard split. -/
theorem matchPattern_complete {α : Type u} [DecidableEq α] {ps : List (Atom α)} {cs : List α} (h : Matches ps cs) :
    matchPattern ps cs = true :=
  (matchPattern_iff ps cs).mpr h

private theorem matches_literals {α : Type u} (ps cs : List α) :
    Matches (ps.map Atom.literal) cs ↔ ps <+: cs := by
  induction ps generalizing cs with
  | nil => exact ⟨fun _ => List.nil_prefix, fun _ => .done cs⟩
  | cons b ps ih =>
    cases cs with
    | nil =>
      simp only [List.map_cons, List.prefix_nil, reduceCtorEq, iff_false]
      intro h
      cases h
    | cons c cs =>
      rw [List.map_cons, List.cons_prefix_cons, ← ih]
      constructor
      · intro h
        cases h with
        | literal _ h => exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩
        exact .literal _ h

/-- Literal patterns coincide with Lean's canonical list-prefix relation. -/
theorem matchPattern_literals {α : Type u} [DecidableEq α] (ps cs : List α) :
    matchPattern (ps.map Atom.literal) cs = true ↔ ps <+: cs := by
  rw [matchPattern_iff, matches_literals]

/-- A wildcard can consume an arbitrary finite prefix, including zero symbols. -/
theorem matchPattern_star_append {α : Type u} [DecidableEq α] (ps : List (Atom α))
    (skip cs : List α) (h : matchPattern ps cs = true) : matchPattern (.star :: ps) (skip ++ cs) = true := by
  apply matchPattern_complete
  induction skip with
  | nil => exact .starZero (matchPattern_sound ps cs h)
  | cons b skip ih => exact .starMore b ih

/-- An end anchor succeeds exactly at the end of the input. -/
theorem matchPattern_end {α : Type u} [DecidableEq α] (cs : List α) :
    matchPattern [.endOfInput] cs = cs.isEmpty := by
  cases cs with
  | nil => exact matchPattern_complete (.endOfInput (.done []))
  | cons c cs =>
    rw [List.isEmpty_cons, Bool.eq_false_iff]
    intro h
    cases matchPattern_sound _ _ h

end Cslib.Algorithms.Lean.StringMatching.Wildcard

end
