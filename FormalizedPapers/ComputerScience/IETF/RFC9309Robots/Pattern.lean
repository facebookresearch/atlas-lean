/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Octets

/-!
# Path-pattern semantics

Operators are recognized before percent normalization. Only a terminal raw `$` is an end
anchor; nonterminal `$` is literal data in this explicitly chosen profile. `*` consumes zero
or more comparison octets, including URI delimiters. The executable matcher runs the pattern as a
nondeterministic automaton over pattern suffixes, so matching takes time polynomial in the
pattern and input lengths.
-/

set_option autoImplicit false

namespace Robots

/-- A comparison octet, a wildcard, or an end anchor (RFC 9309 section 2.2.3). -/
inductive Atom where
  | literal (byte : UInt8)
  | star
  | endOfInput
  deriving DecidableEq, Repr

private def compileLexemes (policy : PercentPolicy) : List Lexeme → List Atom
  | [] => []
  | x :: xs =>
    if x == .raw 0x2a then .star :: compileLexemes policy xs
    else if x == .raw 0x24 && xs.isEmpty then [.endOfInput]
    else (normalizeLexeme policy true x).map Atom.literal ++ compileLexemes policy xs

/-- Compile raw rule bytes, preserving escaped `*` and `$` as data, not operators. -/
def compilePattern (policy : PercentPolicy) (bs : List UInt8) : List Atom :=
  compileLexemes policy (lexOctets bs)

/-- Relational anchored-prefix semantics, independent of the Boolean evaluation strategy. -/
inductive PathMatches : List Atom → List UInt8 → Prop where
  | done (cs : List UInt8) : PathMatches [] cs
  | literal {ps : List Atom} {cs : List UInt8} (b : UInt8) :
      PathMatches ps cs → PathMatches (.literal b :: ps) (b :: cs)
  | starZero {ps : List Atom} {cs : List UInt8} :
      PathMatches ps cs → PathMatches (.star :: ps) cs
  | starMore {ps : List Atom} {cs : List UInt8} (b : UInt8) :
      PathMatches (.star :: ps) cs → PathMatches (.star :: ps) (b :: cs)
  | endOfInput {ps : List Atom} :
      PathMatches ps [] → PathMatches (.endOfInput :: ps) []

/-! ### Executable matcher

The states of the automaton are pattern suffixes. Every input octet advances all live states at
once and duplicate states are merged, so at most one state per suffix is live. A backtracking
search over wildcard splits can instead take time exponential in the number of wildcards. -/

/-- The pattern suffixes reachable from a state without consuming input: a wildcard may match
zero octets. -/
def epsClosure : List Atom → List (List Atom)
  | [] => [[]]
  | .literal b :: ps => [.literal b :: ps]
  | .star :: ps => (.star :: ps) :: epsClosure ps
  | .endOfInput :: ps => [.endOfInput :: ps]

/-- The states that follow a state when it consumes the octet `c`. A finished pattern stays
finished, because matching is by prefix; a wildcard consumes `c` and stays live. -/
def consume (c : UInt8) : List Atom → List (List Atom)
  | [] => [[]]
  | .literal b :: ps => if b = c then [ps] else []
  | .star :: ps => [.star :: ps]
  | .endOfInput :: _ => []

/-- Whether a state matches the empty remaining input. -/
def acceptsEmpty : List Atom → Bool
  | [] => true
  | .literal _ :: _ => false
  | .star :: ps => acceptsEmpty ps
  | .endOfInput :: ps => acceptsEmpty ps

/-- The live states after the octet `c`, without duplicates. -/
def advance (c : UInt8) (qs : List (List Atom)) : List (List Atom) :=
  (qs.flatMap fun q => (epsClosure q).flatMap (consume c)).eraseDups

/-- Run the automaton from the live states `qs`; a finished state accepts any remaining input. -/
def runStates : List (List Atom) → List UInt8 → Bool
  | qs, [] => qs.any acceptsEmpty
  | qs, c :: cs => qs.any List.isEmpty || runStates (advance c qs) cs

/-- Executable anchored-prefix matching, equivalent to `PathMatches` (`matchPattern_iff`). -/
def matchPattern (ps : List Atom) (cs : List UInt8) : Bool :=
  runStates [ps] cs

/-- `acceptsEmpty` decides matching of the empty input. -/
theorem acceptsEmpty_iff (ps : List Atom) : acceptsEmpty ps = true ↔ PathMatches ps [] := by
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
theorem epsClosure_sound {q q' : List Atom} {cs : List UInt8} (hq : q' ∈ epsClosure q)
    (h : PathMatches q' cs) : PathMatches q cs := by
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
theorem consume_sound {c : UInt8} {q q' : List Atom} {cs : List UInt8} (hq : q' ∈ consume c q)
    (h : PathMatches q' cs) : PathMatches q (c :: cs) := by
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
theorem step_complete {q : List Atom} {c : UInt8} {cs : List UInt8}
    (h : PathMatches q (c :: cs)) :
    ∃ q₁ ∈ epsClosure q, ∃ q' ∈ consume c q₁, PathMatches q' cs := by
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
theorem runStates_iff (qs : List (List Atom)) (cs : List UInt8) :
    runStates qs cs = true ↔ ∃ q ∈ qs, PathMatches q cs := by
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

/-- Kernel-checked equivalence of the executable and relational path matchers. -/
theorem matchPattern_iff (ps : List Atom) (cs : List UInt8) :
    matchPattern ps cs = true ↔ PathMatches ps cs := by
  simp [matchPattern, runStates_iff]

/-- Every Boolean match has a derivation in the relational semantics. -/
theorem matchPattern_sound (ps : List Atom) (cs : List UInt8) :
    matchPattern ps cs = true → PathMatches ps cs :=
  (matchPattern_iff ps cs).mp

/-- A relational match is always found by the executable matcher, including every wildcard split. -/
theorem matchPattern_complete {ps : List Atom} {cs : List UInt8} (h : PathMatches ps cs) :
    matchPattern ps cs = true :=
  (matchPattern_iff ps cs).mpr h

private theorem pathMatches_literals (ps cs : List UInt8) :
    PathMatches (ps.map Atom.literal) cs ↔ ps <+: cs := by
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
theorem matchPattern_literals (ps cs : List UInt8) :
    matchPattern (ps.map Atom.literal) cs = true ↔ ps <+: cs := by
  rw [matchPattern_iff, pathMatches_literals]

/-- A wildcard can consume an arbitrary finite prefix, including zero octets. -/
theorem matchPattern_star_append (ps : List Atom) (skip cs : List UInt8)
    (h : matchPattern ps cs = true) : matchPattern (.star :: ps) (skip ++ cs) = true := by
  apply matchPattern_complete
  induction skip with
  | nil => exact .starZero (matchPattern_sound ps cs h)
  | cons b skip ih => exact .starMore b ih

/-- An end anchor succeeds exactly at the end of the input. -/
theorem matchPattern_end (cs : List UInt8) :
    matchPattern [.endOfInput] cs = cs.isEmpty := by
  cases cs with
  | nil => exact matchPattern_complete (.endOfInput (.done []))
  | cons c cs =>
    rw [List.isEmpty_cons, Bool.eq_false_iff]
    intro h
    cases matchPattern_sound _ _ h

end Robots
