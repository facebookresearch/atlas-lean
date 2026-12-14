/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Adding a prophecy variable

Abadi and Lamport's prophecy variable is the time reversal of a history variable: where a
history variable records what has happened, a prophecy variable guesses what will happen.
`IsProphecyVariable` says that one specification is obtained from another by adding one.

A specification is `(Σ, F, N, L)`: a state space `Σ ⊆ Σ_E × Σ_I` of pairs of a visible and an
internal component, initial states `F`, a next-state relation `N`, and a supplementary property
`L`, a set of behaviors. The specification with the prophecy variable has state space
`Σ^p ⊆ Σ × P`, which, as the source does for history variables, is read as a state space over
the same visible component by identifying `(Σ_E × Σ_I) × P` with `Σ_E × (Σ_I × P)`; so its
states are `statesP : Set (E × (I × P))` and the projection `Π_P` onto `Σ` is the map
`(e, (i, p)) ↦ (e, i)`, carried here by the parameter `π` and pinned down by the field `proj`.
That `π` lands in `Σ` is the source's condition P1.

The source's conditions P2 and P4 come in two forms: the simple ones of its Section 5.2 and the
ones of its Section 5.3, which let the added variable introduce stuttering. This file states
the latter, as the page it formalizes does. A chain of steps that leave the `Σ`-component fixed
is `Relation.ReflTransGen` of `ProphecyStutter`.

The specification vocabulary follows `Cslib.AbadiLamport` of
`WantedExt.ComputerScience.RefinementMappingsWanted`, which states their refinement-mapping
result over the same shape, without depending on it: this file defines when a prophecy variable
is added, and proves nothing about what adding one preserves.

Source: M. Abadi and L. Lamport, "The existence of refinement mappings", Theoretical Computer
Science 82(2):253–284, 1991; the locators refer to the research report version, SRC Research
Report 29, Digital Equipment Corporation, 1988, Section 5.2 (conditions P1, P3, P5 and P6) and
Section 5.3 (conditions P2 and P4, which allow stuttering).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AbadiLamport

variable {E I P : Type*}

/-- A step of the extended state machine that leaves the `Σ`-component fixed, so that it
simulates a stuttering step of the original machine: a `NP` step whose two states have the same
image under the projection `π`.

Source: introduced here, for the chains of steps in conditions P2(b) and P4 of Section 5.3 of
M. Abadi and L. Lamport, "The existence of refinement mappings", SRC Research Report 29,
Digital Equipment Corporation, 1988. -/
def ProphecyStutter {states : Set (E × I)} {statesP : Set (E × (I × P))}
    (NP : statesP → statesP → Prop) (π : statesP → states) (a b : statesP) : Prop :=
  NP a b ∧ π a = π b

/-- **Adding a prophecy variable** (Abadi and Lamport). The specification
`(statesP, FP, NP, LP)` is obtained from `(states, F, N, L)` by adding a prophecy variable,
with projection `π`, when:

* `proj`: `π` is the projection `(e, (i, p)) ↦ (e, i)` of `Σ^p ⊆ Σ × P` onto `Σ` (P1, with the
  source's identification of `(Σ_E × Σ_I) × P` with `Σ_E × (Σ_I × P)`);
* `initial_proj`: every initial state of the extension projects to an initial state (P2(a));
* `initial_reach`: every state of the extension whose projection is initial is reached from an
  initial state of the extension by steps that leave the `Σ`-component fixed (P2(b));
* `step`: every step of the extension projects to a step of the original or to a stutter (P3);
* `back`: every step `s → t` of the original and every state `b` of the extension over `t` are
  simulated backwards: some state over `s` steps to a state from which steps that leave the
  `Σ`-component fixed reach `b` (P4);
* `supplementary`: a behavior of the extension is in `LP` exactly when its projection is in `L`
  (P5);
* `fiber_finite` and `fiber_nonempty`: every state of the original has finitely many, and at
  least one, state of the extension above it (P6).

Condition P6 has no counterpart for history variables; the source needs it because every
behavior has a first state but only a terminating one has a last state.

Source: M. Abadi and L. Lamport, "The existence of refinement mappings", Theoretical Computer
Science 82(2):253–284, 1991; the locators refer to the research report version, SRC Research
Report 29, Digital Equipment Corporation, 1988, Section 5.2 (conditions P1, P3, P5 and P6) and
Section 5.3 (conditions P2 and P4, which allow stuttering). -/
structure IsProphecyVariable (states : Set (E × I)) (F : Set states)
    (N : states → states → Prop) (L : Set (ℕ → states))
    (statesP : Set (E × (I × P))) (FP : Set statesP) (NP : statesP → statesP → Prop)
    (LP : Set (ℕ → statesP)) (π : statesP → states) : Prop where
  /-- P1: `π` is the projection of `Σ^p ⊆ Σ × P` onto `Σ`. -/
  proj : ∀ a : statesP, (π a).val = (a.val.1, a.val.2.1)
  /-- P2(a): initial states of the extension project to initial states. -/
  initial_proj : ∀ a : statesP, a ∈ FP → π a ∈ F
  /-- P2(b): a state over an initial state is reached from an initial state of the extension by
  steps that leave the `Σ`-component fixed. -/
  initial_reach : ∀ a : statesP, π a ∈ F →
    ∃ a₀ ∈ FP, Relation.ReflTransGen (ProphecyStutter NP π) a₀ a
  /-- P3: every step of the extension simulates a step of the original or a stutter. -/
  step : ∀ a b : statesP, NP a b → N (π a) (π b) ∨ π a = π b
  /-- P4: every backward step of the original is simulated, followed by steps that leave the
  `Σ`-component fixed. -/
  back : ∀ s t : states, N s t → ∀ b : statesP, π b = t →
    ∃ a b₀ : statesP, π a = s ∧ NP a b₀ ∧
      Relation.ReflTransGen (ProphecyStutter NP π) b₀ b
  /-- P5: `LP` is the set of behaviors whose projection lies in `L`. -/
  supplementary : ∀ σ : ℕ → statesP, σ ∈ LP ↔ (fun i => π (σ i)) ∈ L
  /-- P6: every state of the original has finitely many states of the extension above it. -/
  fiber_finite : ∀ s : states, {a : statesP | π a = s}.Finite
  /-- P6: every state of the original has at least one state of the extension above it. -/
  fiber_nonempty : ∀ s : states, {a : statesP | π a = s}.Nonempty

/-- A step that leaves the `Σ`-component fixed is a step of the extension.

Source: derived here. -/
theorem ProphecyStutter.transition {states : Set (E × I)} {statesP : Set (E × (I × P))}
    {NP : statesP → statesP → Prop} {π : statesP → states} {a b : statesP}
    (h : ProphecyStutter NP π a b) : NP a b := h.1

/-- A chain of steps that leave the `Σ`-component fixed leaves it fixed.

Source: derived here. -/
theorem ProphecyStutter.proj_eq_of_reflTransGen {states : Set (E × I)}
    {statesP : Set (E × (I × P))} {NP : statesP → statesP → Prop} {π : statesP → states}
    {a b : statesP} (h : Relation.ReflTransGen (ProphecyStutter NP π) a b) : π a = π b := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.2

/-- Under a prophecy variable, the state of the extension in condition P4 that takes the
simulating step lies over the source of the original step, and the state it steps to lies over
its target.

Source: derived here. -/
theorem IsProphecyVariable.back_proj {states : Set (E × I)} {F : Set states}
    {N : states → states → Prop} {L : Set (ℕ → states)} {statesP : Set (E × (I × P))}
    {FP : Set statesP} {NP : statesP → statesP → Prop} {LP : Set (ℕ → statesP)}
    {π : statesP → states}
    (h : IsProphecyVariable states F N L statesP FP NP LP π) {s t : states} (hst : N s t)
    (b : statesP) (hb : π b = t) :
    ∃ a b₀ : statesP, π a = s ∧ π b₀ = t ∧ NP a b₀ ∧
      Relation.ReflTransGen (ProphecyStutter NP π) b₀ b := by
  obtain ⟨a, b₀, ha, hstep, hchain⟩ := h.back s t hst b hb
  exact ⟨a, b₀, ha, (ProphecyStutter.proj_eq_of_reflTransGen hchain).trans hb, hstep, hchain⟩

/-- Under a prophecy variable, every state of the original specification has a state of the
extension above it, and the states above it are finitely many (condition P6).

Source: derived here. -/
theorem IsProphecyVariable.exists_above {states : Set (E × I)} {F : Set states}
    {N : states → states → Prop} {L : Set (ℕ → states)} {statesP : Set (E × (I × P))}
    {FP : Set statesP} {NP : statesP → statesP → Prop} {LP : Set (ℕ → statesP)}
    {π : statesP → states}
    (h : IsProphecyVariable states F N L statesP FP NP LP π) (s : states) :
    ∃ a : statesP, π a = s :=
  h.fiber_nonempty s

/-- Under a prophecy variable, the visible component is unchanged along the projection: the
state of the extension and its projection have the same visible component.

Source: derived here; it is the identification of `(Σ_E × Σ_I) × P` with `Σ_E × (Σ_I × P)` that
condition P1 rests on, as the source states it for history variables. -/
theorem IsProphecyVariable.visible_eq {states : Set (E × I)} {F : Set states}
    {N : states → states → Prop} {L : Set (ℕ → states)} {statesP : Set (E × (I × P))}
    {FP : Set statesP} {NP : statesP → statesP → Prop} {LP : Set (ℕ → statesP)}
    {π : statesP → states}
    (h : IsProphecyVariable states F N L statesP FP NP LP π) (a : statesP) :
    (π a).val.1 = a.val.1 := by
  rw [h.proj a]

end Cslib.AbadiLamport
