/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.EffectiveSynthesisBounds
meta import CSLibExt.Computability.Automata.Register.EffectiveSynthesisBounds

/-!
# Tests for the effective synthesis of DRA

The `#guard` checks run the compiled deciders and the synthesis search; their correctness
theorems (`RADesc.nonemptyB_iff`, `RADesc.interNonemptyB_iff`, `RADesc.notSubsetB_iff`,
`test_eq_true_iff_separates`, `synthesize_language`, ...) say what each result means about the
languages over the atoms `ℕ`. A few cheap checks are also proved in the kernel.
-/

namespace Cslib.Automata.Register.EffectiveSynthesis.Tests

open Cslib.Automata.Register Cslib.Nominal

/-! ### Automata -/

/-- Paper Example 1 as a 1-DRA: the first atom appears again at some later position. -/
def firstRepeats : RADesc Unit (Fin 3) 1 where
  init := [0]
  accept := [2]
  rules := [⟨0, (), .top, some 0, 1⟩, ⟨1, (), .neg (.eq none (some 0)), none, 1⟩,
    ⟨1, (), .eq none (some 0), none, 2⟩, ⟨2, (), .top, none, 2⟩]

/-- The complement of Paper Example 1 as a 1-DRA: the word is empty or its first atom never
appears again. -/
def firstUnique : RADesc Unit (Fin 2) 1 where
  init := [0]
  accept := [0, 1]
  rules := [⟨0, (), .top, some 0, 1⟩, ⟨1, (), .neg (.eq none (some 0)), none, 1⟩]

/-- A genuinely nondeterministic 1-NRA: some atom appears twice (guess its first occurrence). -/
def someRepeats : RADesc Unit (Fin 3) 1 where
  init := [0]
  accept := [2]
  rules := [⟨0, (), .top, none, 0⟩, ⟨0, (), .top, some 0, 1⟩,
    ⟨1, (), .neg (.eq none (some 0)), none, 1⟩, ⟨1, (), .eq none (some 0), none, 2⟩,
    ⟨2, (), .top, none, 2⟩]

/-- A 1-register automaton with the empty language (no accepting state). -/
def emptyNRA : RADesc Unit (Fin 1) 1 := ⟨[0], [], []⟩

/-- A 1-register automaton with the universal language. -/
def univNRA : RADesc Unit (Fin 1) 1 := ⟨[0], [0], [⟨0, (), .top, none, 0⟩]⟩

/-! ### Guards: small models (kernel-checked) -/

-- `x = r₀ ∧ x ≠ r₀` is unsatisfiable over `ℕ`.
example : ¬Register.QFFormula.Satisfiable (eqStructure ℕ)
    (.and (.eq none (some 0)) (.neg (.eq none (some 0))) : Register.QFFormula eqSig 1) := by
  decide +kernel

-- Three pairwise distinct values (two registers and the input) are satisfiable over `ℕ`.
example : Register.QFFormula.Satisfiable (eqStructure ℕ)
    (.and (.neg (.eq none (some 0)))
      (.and (.neg (.eq none (some 1))) (.neg (.eq (some 0) (some 1)))) :
      Register.QFFormula eqSig 2) := by
  decide +kernel

/-! ### Determinism -/

example : (firstRepeats.toRA ℕ).IsDeterministic := by decide +kernel

#guard decide (firstUnique.toRA ℕ).IsDeterministic
#guard !decide (someRepeats.toRA ℕ).IsDeterministic

/-! ### Emptiness, intersection, and inclusion in a DRA -/

-- Nonemptiness (`nonemptyB_iff`).
#guard firstRepeats.nonemptyB
#guard someRepeats.nonemptyB
#guard firstUnique.nonemptyB
#guard !emptyNRA.nonemptyB

-- Intersection (`interNonemptyB_iff`): Paper Example 1 and its complement are disjoint.
#guard !firstRepeats.interNonemptyB firstUnique
#guard firstRepeats.interNonemptyB someRepeats
#guard someRepeats.interNonemptyB firstUnique

-- Inclusion in a DRA (`notSubsetB_iff`, for a deterministic second argument): some word has a
-- repeated atom that is not its first one, while every word whose first atom repeats has a
-- repeated atom.
#guard someRepeats.notSubsetB firstRepeats
#guard !firstRepeats.notSubsetB firstRepeats
#guard firstRepeats.notSubsetB firstUnique
#guard !emptyNRA.notSubsetB firstUnique
#guard univNRA.notSubsetB firstUnique

/-! ### The synthesis test -/

-- `firstRepeats` is a DRA separating Paper Example 1 from its complement.
#guard test firstRepeats firstUnique ⟨3, 1, firstRepeats⟩
-- `firstUnique` does not contain `L(firstRepeats)`.
#guard !test firstRepeats firstUnique ⟨2, 1, firstUnique⟩
-- The nondeterministic `someRepeats` is rejected.
#guard !test someRepeats firstUnique ⟨3, 1, someRepeats⟩

-- The bounded search with fuel `0` finds nothing: the size-`0` candidates have no state.
#guard (searchUpTo firstRepeats firstUnique 0).isNone

/-! ### Running the synthesis on a complementary pair -/

theorem univNRA_run (w : List (Unit × ℕ)) :
    (univNRA.toRA ℕ).Run (Config.init 0) w (Config.init 0) := by
  induction w with
  | nil => exact .nil _
  | cons p w ih =>
    exact .cons ⟨⟨0, (), .top, none, 0⟩, List.mem_singleton_self _, rfl, rfl, rfl,
      ⟨by simp [Register.QFFormula.usedRegs], trivial⟩, rfl⟩ ih

/-- `emptyNRA` and `univNRA` have complementary languages. -/
theorem univNRA_compl : (univNRA.toRA ℕ).language = (emptyNRA.toRA ℕ).languageᶜ := by
  ext w
  constructor
  · rintro - ⟨c, -, hc⟩
    exact List.not_mem_nil hc
  · intro _
    exact ⟨Config.init 0, ⟨0, List.mem_singleton_self _, univNRA_run w⟩,
      List.mem_singleton_self _⟩

/-- The DRA computed from the complementary pair (`emptyNRA`, `univNRA`). -/
def synthEmpty : Candidate Unit :=
  synthesize emptyNRA univNRA Nat.one_pos Nat.one_pos univNRA_compl

-- It is a DRA with at least one register recognizing `L(emptyNRA) = ∅`
-- (`synthesize_isDeterministic`, `synthesize_r_pos`, `synthesize_language`).
example : (synthEmpty.desc.toRA ℕ).IsDeterministic ∧ 0 < synthEmpty.r ∧
    (synthEmpty.desc.toRA ℕ).language = (emptyNRA.toRA ℕ).language :=
  ⟨synthesize_isDeterministic _ _ _ _ _, synthesize_r_pos _ _ _ _ _,
    synthesize_language _ _ _ _ _⟩

-- At runtime: the one-state, one-register automaton without accepting states or rules.
#guard synthEmpty.n == 1 && synthEmpty.r == 1 && synthEmpty.desc.accept.isEmpty &&
  synthEmpty.desc.rules.isEmpty
#guard test emptyNRA univNRA synthEmpty
#guard !synthEmpty.desc.nonemptyB

-- The opposite pair: the search returns a one-state automaton accepting every word.
#guard match searchUpTo univNRA emptyNRA 1 with
  | some c => c.n == 1 && c.r == 1 && c.desc.accept.length == 1 && c.desc.rules.length == 1 &&
      test univNRA emptyNRA c && !univNRA.notSubsetB c.desc
  | none => false

/-! ### Bounded synthesis (Section 9 budgets) -/

-- The budgets of the pair: `l = 1 * 2 ^ 1 + 1 * 2 ^ 1 = 4`, `d = 1`, register budget `36`.
#guard orbitParam emptyNRA univNRA == 4
#guard registerBudget emptyNRA univNRA == 36
-- The control budget `2 ^ 148 * 36 ^ 36` is only compared lazily.
#guard leControlBudget 4 1 36 1
#guard leControlBudget 4 1 36 148
#guard leControlBudget 4 1 36 (2 ^ 148 * 36 ^ 36)
#guard !leControlBudget 4 1 36 (2 ^ 148 * 36 ^ 36 + 1)
-- A pair of larger dimension: the doubly exponential budget is never computed for small `n`.
#guard leControlBudget 1000 6 (detRegisterBound 1000 6) 10

/-- The DRA computed with the Section 9 budgets from the complementary pair
(`emptyNRA`, `univNRA`). -/
def synthEmptyBounded : Candidate Unit :=
  synthesizeBounded emptyNRA univNRA univNRA_compl

-- Proved properties of the actual output: a DRA recognizing `L(emptyNRA)`, with between `1` and
-- `registerBudget` registers, at most `controlBudget` states, at most `2 ^ registerExponent n`
-- registers and at most `2 ^ (2 ^ configExponent n)` orbits of configurations.
example : (synthEmptyBounded.desc.toRA ℕ).IsDeterministic ∧
    (synthEmptyBounded.desc.toRA ℕ).language = (emptyNRA.toRA ℕ).language ∧
    0 < synthEmptyBounded.r ∧ synthEmptyBounded.r ≤ registerBudget emptyNRA univNRA ∧
    synthEmptyBounded.n ≤ controlBudget emptyNRA univNRA ∧
    synthEmptyBounded.r ≤ 2 ^ registerExponent (sizeParam emptyNRA univNRA) :=
  ⟨synthesizeBounded_isDeterministic _ _ _, synthesizeBounded_language _ _ _,
    synthesizeBounded_r_pos _ _ _, synthesizeBounded_r_le _ _ _, synthesizeBounded_n_le _ _ _,
    synthesizeBounded_r_le_elementary _ _ _⟩

example : HasAtMostOrbits (Equiv.Perm ℕ)
    (Set.univ : Set (Config (Fin synthEmptyBounded.n) ℕ synthEmptyBounded.r))
    (2 ^ (2 ^ configExponent (sizeParam emptyNRA univNRA))) :=
  synthesizeBounded_hasAtMostOrbits _ _ _

-- At runtime: one state, one register, no accepting state, no rule; within budget and passing the
-- test; its language is empty.
#guard synthEmptyBounded.n == 1 && synthEmptyBounded.r == 1 &&
  synthEmptyBounded.desc.accept.isEmpty && synthEmptyBounded.desc.rules.isEmpty
#guard boundedTest emptyNRA univNRA synthEmptyBounded
#guard !synthEmptyBounded.desc.nonemptyB

-- Direct `guardDepth` check on a nested formula with unequal branch depths.
example : guardDepth (r := 2) (.and (.neg .top) (.or .top (.neg .bot))) = 3 := rfl
#guard guardDepth (r := 2) (.and (.neg .top) (.or .top (.neg .bot))) == 3

end Cslib.Automata.Register.EffectiveSynthesis.Tests
