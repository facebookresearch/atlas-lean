/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.OperationalSemantics
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

/-!
# Behaviour of deterministic operational semantics

In a deterministic operational semantics, every configuration reduces to exactly one final
configuration, reaches a stuck configuration, or diverges along an infinite transition
sequence. A terminal configuration is exactly one without an unlabelled successor, so a
reachable terminal configuration is either final or stuck; when no terminal configuration is
reachable, choosing one successor at every reachable configuration and iterating the choice
yields a diverging execution. Determinism forces every infinite execution from a configuration
to pass through each configuration reachable from it, so divergence excludes both other
behaviours. Determinism also makes a reachable terminal configuration unique, so evaluation
and stuckness exclude each other.

## Main results

- `Cslib.LTS.deterministic_behavior_trichotomy`: every configuration of a deterministic
  operational semantics has exactly one of the three behaviours above: finite reduction to
  exactly one final configuration, finite reduction to a stuck configuration, or divergence.

Source: G. D. Plotkin, *A structural approach to operational semantics*, Journal of Logic and
Algebraic Programming 60–61 (2004), 17–139, §1.2, Definitions 1–2, and §1.3, Note 3 and
Definition 6: https://homepages.inf.ed.ac.uk/gdp/publications/sos_jlap.pdf. The cited passages
give the transition-system definitions and determinism condition; they do not prove the
exhaustive, pairwise-exclusive trichotomy stated here.
-/

@[expose] public section

namespace Cslib.LTS

open Cslib.Languages.OperationalSemantics

/-- A configuration is terminal exactly when it has no unlabelled successor. -/
private theorem terminal_iff_forall_not_step {Config Action : Type*} (S : OpSem Config Action)
    {r : Config} : S.lts.IsTerminal r ↔ ∀ y, ¬ S.Step r y := by
  constructor
  · intro h y hy
    obtain ⟨μ, hμ⟩ := hy
    exact h μ y hμ
  · intro h μ y hμ
    exact h y ⟨μ, hμ⟩

/-- Finite reachability is reflexive. -/
private theorem steps_refl {Config Action : Type*} (S : OpSem Config Action) (c : Config) :
    S.Steps c c :=
  S.steps_iff_reflTransGen.mpr Relation.ReflTransGen.refl

/-- Finite reachability extends along one unlabelled step. -/
private theorem steps_of_steps_of_step {Config Action : Type*} (S : OpSem Config Action)
    {c x y : Config} (hcx : S.Steps c x) (hxy : S.Step x y) : S.Steps c y :=
  S.steps_iff_reflTransGen.mpr ((S.steps_iff_reflTransGen.mp hcx).tail hxy)

/-- In a deterministic semantics, every infinite unlabelled chain from `c` passes through each
configuration reachable from `c`. -/
private theorem exists_hit_of_steps_of_chain {Config Action : Type*} (S : OpSem Config Action)
    (hdet : S.Deterministic) {c r : Config} (hsteps : S.Steps c r) {f : ℕ → Config}
    (h0 : f 0 = c) (hchain : ∀ i, S.Step (f i) (f (i + 1))) : ∃ n, f n = r := by
  rw [S.steps_iff_reflTransGen] at hsteps
  induction hsteps with
  | refl => exact ⟨0, h0⟩
  | tail _ hbr ih =>
    obtain ⟨n, hn⟩ := ih
    subst hn
    exact ⟨n + 1, hdet (hchain n) hbr⟩

/-- No configuration diverges when a terminal configuration is reachable from it in a
deterministic semantics. -/
private theorem not_diverges_of_steps_of_terminal {Config Action : Type*}
    (S : OpSem Config Action) (hdet : S.Deterministic) {c r : Config} (hsteps : S.Steps c r)
    (hterm : S.lts.IsTerminal r) : ¬ S.Diverges c := by
  intro hdiv
  obtain ⟨f, h0, hchain⟩ := S.diverges_iff.mp hdiv
  obtain ⟨n, hn⟩ := exists_hit_of_steps_of_chain S hdet hsteps h0 hchain
  subst hn
  exact (terminal_iff_forall_not_step S).mp hterm _ (hchain n)

/-- Iterating a successor choice that is defined on every configuration reachable from `c`
diverges from `c`. -/
private theorem diverges_of_choice {Config Action : Type*} (S : OpSem Config Action) {c : Config}
    (next : Config → Config) (hnext : ∀ x, S.Steps c x → S.Step x (next x)) :
    S.Diverges c := by
  have hreach : ∀ n, S.Steps c (next^[n] c) := by
    intro n
    induction n with
    | zero =>
      change S.Steps c c
      exact steps_refl S c
    | succ n ih =>
      rw [Function.iterate_succ_apply' next n c]
      exact steps_of_steps_of_step S ih (hnext _ ih)
  rw [S.diverges_iff]
  refine ⟨fun n => next^[n] c, rfl, fun n => ?_⟩
  change S.Step (next^[n] c) (next^[n + 1] c)
  rw [Function.iterate_succ_apply' next n c]
  exact hnext _ (hreach n)

/-- When no terminal configuration is reachable from `c`, some infinite execution diverges
from `c`. -/
private theorem diverges_of_no_reachable_terminal {Config Action : Type*}
    (S : OpSem Config Action) {c : Config}
    (hterm : ¬ ∃ r, S.Steps c r ∧ S.lts.IsTerminal r) : S.Diverges c := by
  have hsucc : ∀ x, S.Steps c x → ∃ y, S.Step x y := by
    intro x hx
    by_contra hnone
    exact hterm ⟨x, hx, fun μ y hμ => hnone ⟨y, μ, hμ⟩⟩
  have hchoice : ∀ x, ∃ y, S.Steps c x → S.Step x y := by
    intro x
    by_cases hx : S.Steps c x
    · obtain ⟨y, hy⟩ := hsucc x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨c, fun hxc => absurd hxc hx⟩
  obtain ⟨next, hnext⟩ := Classical.skolem.mp hchoice
  exact diverges_of_choice S next hnext

/-- **Deterministic behaviour trichotomy.** In a deterministic operational semantics, every
configuration has exactly one of three behaviours: finite reduction (in zero or more steps) to
exactly one final configuration, finite reduction to a stuck configuration (a terminal
configuration that is not final), or divergence along an infinite transition sequence
(configurations may repeat). Determinism means that the underlying unlabelled transition relation
has at most one successor, regardless of labels. Final configurations have no outgoing
transitions. No finiteness, decidability, totality or nonempty-final-set assumption is required.

Source: G. D. Plotkin, *A structural approach to operational semantics*, Journal of Logic and
Algebraic Programming 60–61 (2004), 17–139, §1.2, Definitions 1–2, and §1.3, Note 3 and
Definition 6: https://homepages.inf.ed.ac.uk/gdp/publications/sos_jlap.pdf. The cited passages
give the transition-system definitions and determinism condition; they do not prove the
exhaustive, pairwise-exclusive trichotomy stated here. -/
public theorem deterministic_behavior_trichotomy {Config Action : Type*}
    (S : OpSem Config Action) (hdet : S.Deterministic) (c : Config) :
    let evaluates := ∃! r, S.Steps c r ∧ S.Final r
    let stuck := ∃ r, S.Steps c r ∧ S.Stuck r
    let diverges := S.Diverges c
    (evaluates ∨ stuck ∨ diverges) ∧
      ¬ (evaluates ∧ stuck) ∧ ¬ (evaluates ∧ diverges) ∧ ¬ (stuck ∧ diverges) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hterm : ∃ r, S.Steps c r ∧ S.lts.IsTerminal r
    · obtain ⟨r, hr, htermr⟩ := hterm
      by_cases hfin : S.Final r
      · exact Or.inl ⟨r, ⟨hr, hfin⟩, fun y hy => S.eq_of_steps_of_final hdet hy.1 hr hy.2 hfin⟩
      · exact Or.inr (Or.inl ⟨r, hr, S.stuck_iff.mpr ⟨hfin, htermr⟩⟩)
    · exact Or.inr (Or.inr (diverges_of_no_reachable_terminal S hterm))
  · rintro ⟨⟨r, hr, -⟩, r', hr', hstuck'⟩
    have heq :=
      S.eq_of_steps_of_terminal hdet hr.1 hr' (S.final_terminal hr.2)
        (S.stuck_iff.mp hstuck').2
    subst heq
    exact (S.stuck_iff.mp hstuck').1 hr.2
  · rintro ⟨⟨r, hr, -⟩, hdiv⟩
    exact not_diverges_of_steps_of_terminal S hdet hr.1 (S.final_terminal hr.2) hdiv
  · rintro ⟨⟨r, hr, hstuck⟩, hdiv⟩
    exact not_diverges_of_steps_of_terminal S hdet hr (S.stuck_iff.mp hstuck).2 hdiv

end Cslib.LTS
