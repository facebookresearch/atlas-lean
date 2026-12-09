/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.Language
public import PhyslibExt.QuantumInfo.Channels

/-!
# One-way quantum finite automata

Source: A. Ambainis and A. Yakaryılmaz, "Automata and quantum computing", in
J.-É. Pin (ed.), *Handbook of Automata Theory*, EMS Press, 2021;
https://arxiv.org/abs/1507.01988, Section 4, before Section 4.1.
-/

@[expose] public section

namespace Cslib.Automata.OneWayQuantumFiniteAutomataWanted

open scoped BigOperators Computability

/-- The marked input, with `false` the left end-marker and `true` the right end-marker. -/
def markedWord {α : Type*} (w : List α) : List (α ⊕ Bool) :=
  Sum.inr false :: w.map Sum.inl ++ [Sum.inr true]

/-- The three models: measure-once, measure-many, and mixed-state channels.
In the measure-many model the non-halting states are the complement of the two disjoint
halting sets. -/
inductive Dynamics (α Q : Type*) [Fintype Q] [DecidableEq Q] (accepting : Finset Q) where
  | measureOnce (transition : (α ⊕ Bool) → Matrix.unitaryGroup Q ℂ)
  | measureMany (transition : (α ⊕ Bool) → Matrix.unitaryGroup Q ℂ)
      (rejecting : Finset Q) (disjoint : Disjoint accepting rejecting)
  | mixed (transition : (α ⊕ Bool) → CPTPMap Q Q)

/-- A one-way quantum finite automaton with finite input alphabet and finite basis.
The initial basis state also witnesses that the basis is nonempty. -/
structure OneWayQFA (α Q : Type*) [Fintype α] [Fintype Q] [DecidableEq Q] where
  initial : Q
  accepting : Finset Q
  dynamics : Dynamics α Q accepting

/-- Born weight of a set of basis outcomes; vectors may be unnormalized. -/
noncomputable def basisWeight {Q : Type*} (accepting : Finset Q) (v : Q → ℂ) : ℝ :=
  ∑ q ∈ accepting, Complex.normSq (v q)

/-- Acceptance accumulated by a measure-many computation. The surviving vector is
unnormalized, so its squared norm already carries the probability of reaching the next step.
A non-halting branch remaining after the final symbol rejects, contributing zero. -/
noncomputable def measureManyWeight {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (transition : (α ⊕ Bool) → Matrix.unitaryGroup Q ℂ)
    (accepting rejecting : Finset Q) : List (α ⊕ Bool) → (Q → ℂ) → ℝ
  | [], _ => 0
  | σ :: rest, v =>
      let v' := (transition σ).val.mulVec v
      basisWeight accepting v' +
        measureManyWeight transition accepting rejecting rest
          (fun q => if q ∈ accepting ∨ q ∈ rejecting then 0 else v' q)

/-- The acceptance weight obtained by reading the marked word from the initial basis state.
Measure-once uses only a final standard-basis measurement; measure-many adds the acceptance
weights of the halting branches at every step; mixed states evolve by CPTP superoperators
and are measured in the standard basis at the end. -/
noncomputable def OneWayQFA.acceptanceWeight {α Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : OneWayQFA α Q) (w : List α) : ℝ :=
  match M.dynamics with
  | .measureOnce transition =>
      basisWeight M.accepting
        ((markedWord w).foldl (fun v σ => (transition σ).val.mulVec v)
          (Ket.basis M.initial).vec)
  | .measureMany transition rejecting _ =>
      measureManyWeight transition M.accepting rejecting (markedWord w)
        (Ket.basis M.initial).vec
  | .mixed transition =>
      let ρ := (markedWord w).foldl (fun ρ σ => transition σ ρ)
        (MState.pure (Ket.basis M.initial))
      ∑ q ∈ M.accepting, (ρ.m q q).re

/-- Bounded-error recognition: one uniform error bound strictly below one half separates
members from nonmembers. The error bound is nonnegative, as in the source's convention. -/
def OneWayQFA.RecognizesWithBoundedError {α Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : OneWayQFA α Q) (L : Language α) : Prop :=
  ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w : List α, w ∈ L → 1 - ε ≤ M.acceptanceWeight w) ∧
    (∀ w : List α, w ∉ L → M.acceptanceWeight w ≤ ε)

/-- **Acceptance probabilities of one-way quantum finite automata.** For a finite alphabet
`α` and finite, nonempty basis `Q`, an automaton starts at `|initial⟩` and reads the left
end-marker, the input symbols in order, and the right end-marker. Its acceptance function
`f_M` takes values in `[0, 1]` and equals `acceptanceWeight` on every word.

`Dynamics.measureOnce` is the Moore–Crutchfield model: all transitions are unitary and
the final Born weight on `accepting` is the acceptance probability.
`Dynamics.measureMany` is the Kondacs–Watrous model: each unitary is followed by the
projective measurement into accepting, rejecting and non-halting subspaces. Acceptance
and rejection halt immediately, only the non-halting branch continues, and any such branch
left after the right end-marker rejects. `Dynamics.mixed` permits CPTP superoperators on
density operators, followed by final standard-basis measurement.

`RecognizesWithBoundedError` requires some `0 ≤ ε < 1/2`, uniformly over all words, with
`f_M(w) ≥ 1 - ε` on the language and `f_M(w) ≤ ε` off it. Finiteness of the input alphabet,
normalization of quantum states, nonnegativity of the error, and the final rejection
convention for the measure-many model follow the source.

Source: A. Ambainis and A. Yakaryılmaz, "Automata and quantum computing", in J.-É. Pin
(ed.), *Handbook of Automata Theory*, EMS Press, 2021; https://arxiv.org/abs/1507.01988,
Section 4 (before Section 4.1), models (1), (2), and (5), and the acceptance criteria. -/
def_wanted acceptance_probability {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA α Q) :
    {f : List α → Prob //
      (∀ w : List α, (f w : ℝ) = M.acceptanceWeight w) ∧
      (∀ L : Language α, M.RecognizesWithBoundedError L ↔
        ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
          (∀ w : List α, w ∈ L → 1 - ε ≤ (f w : ℝ)) ∧
          (∀ w : List α, w ∉ L → (f w : ℝ) ≤ ε))}

end Cslib.Automata.OneWayQuantumFiniteAutomataWanted
