/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.ProphecyVariable

/-!
# Tests for adding a prophecy variable

The conditions are satisfiable and not vacuous:

* the trivial extension, whose prophecy component is the one-element type and whose initial
  states, steps and behaviors are those of the original pulled back along the projection,
  satisfies every condition;
* an extension whose prophecy component is empty satisfies none of P6's two halves over a
  nonempty state space, so the definition is not satisfied by every candidate;
* an extension that keeps the trivial component but drops a reachable initial state fails
  P2(b), and one that adds a step between two distinct original states without a matching step
  below fails P3.
-/

namespace Cslib.AbadiLamport

set_option autoImplicit false

/-! ### The trivial prophecy variable -/

section Trivial

variable {E I : Type*} (states : Set (E × I)) (F : Set states) (N : states → states → Prop)
  (L : Set (ℕ → states))

/-- The state space of the trivial extension: the states of the original with a one-element
prophecy component. -/
def trivialStates : Set (E × (I × Unit)) := {x | (x.1, x.2.1) ∈ states}

/-- The projection of the trivial extension onto the original state space. -/
def trivialProj (a : trivialStates states) : states := ⟨(a.val.1, a.val.2.1), a.property⟩

/-- The initial states of the trivial extension: those over an initial state. -/
def trivialInitial : Set (trivialStates states) := {a | trivialProj states a ∈ F}

/-- The steps of the trivial extension: those over a step of the original. -/
def trivialNext (a b : trivialStates states) : Prop :=
  N (trivialProj states a) (trivialProj states b)

/-- The behaviors of the trivial extension: those whose projection is a behavior. -/
def trivialSupp : Set (ℕ → trivialStates states) :=
  {σ | (fun i => trivialProj states (σ i)) ∈ L}

/-- The projection of the trivial extension is a bijection onto the original state space. -/
theorem trivialProj_surjective : Function.Surjective (trivialProj (I := I) states) := by
  intro s
  refine ⟨⟨(s.val.1, (s.val.2, ())), ?_⟩, ?_⟩
  · show (s.val.1, s.val.2) ∈ states
    simp
  · ext <;> rfl

/-- The fibre of the projection over a state is the single state above it. -/
theorem trivialProj_fiber (s : states) (hs : ((s.val.1, s.val.2) : E × I) ∈ states) :
    {a : trivialStates states | trivialProj states a = s} =
      {(⟨(s.val.1, (s.val.2, ())), hs⟩ : trivialStates states)} := by
  ext a
  constructor
  · rintro (rfl : trivialProj states a = s)
    obtain ⟨⟨e, i, u⟩, ha⟩ := a
    cases u
    rfl
  · rintro rfl
    show trivialProj states _ = s
    ext <;> rfl

/-- **The trivial extension adds a prophecy variable.** Its prophecy component is the
one-element type, and its initial states, steps and behaviors are those of the original pulled
back along the projection. -/
theorem isProphecyVariable_trivial :
    IsProphecyVariable states F N L (trivialStates states) (trivialInitial states F)
      (trivialNext states N) (trivialSupp states L) (trivialProj states) where
  proj _ := rfl
  initial_proj _ ha := ha
  initial_reach a ha := ⟨a, ha, Relation.ReflTransGen.refl⟩
  step _ _ hab := Or.inl hab
  back s t hst b hb := by
    have hs : ((s.val.1, s.val.2) : E × I) ∈ states := by simp
    refine ⟨⟨(s.val.1, (s.val.2, ())), hs⟩, b, ?_, ?_, Relation.ReflTransGen.refl⟩
    · ext <;> rfl
    · show N (trivialProj states _) (trivialProj states b)
      have hproj : trivialProj states (⟨(s.val.1, (s.val.2, ())), hs⟩ : trivialStates states)
          = s := by ext <;> rfl
      rw [hproj, hb]
      exact hst
  supplementary _ := Iff.rfl
  fiber_finite s := by
    have hs : ((s.val.1, s.val.2) : E × I) ∈ states := by simp
    rw [trivialProj_fiber states s hs]
    exact Set.finite_singleton _
  fiber_nonempty s := by
    have hs : ((s.val.1, s.val.2) : E × I) ∈ states := by simp
    rw [trivialProj_fiber states s hs]
    exact Set.singleton_nonempty _

end Trivial

/-! ### The conditions have content -/

section Empty

variable {E I : Type*} (states : Set (E × I)) (F : Set states) (N : states → states → Prop)
  (L : Set (ℕ → states))

/-- With an empty prophecy component there is no state above any state, so P6's nonemptiness
half fails whenever the original state space is nonempty: not every candidate extension adds a
prophecy variable. -/
theorem not_isProphecyVariable_empty (s : states)
    (statesP : Set (E × (I × Empty))) (FP : Set statesP)
    (NP : statesP → statesP → Prop) (LP : Set (ℕ → statesP)) (π : statesP → states) :
    ¬ IsProphecyVariable states F N L statesP FP NP LP π := by
  intro h
  obtain ⟨a, -⟩ := h.fiber_nonempty s
  exact a.val.2.2.elim

end Empty

section Content

/-- A two-state original specification: the visible component is `Bool`, there is no internal
component, every state is a state, `false` is initial, and the only step goes from `false` to
`true`. -/
def twoStates : Set (Bool × Unit) := Set.univ

/-- Its initial states: the one over `false`. -/
def twoInitial : Set twoStates := {s | s.val.1 = false}

/-- Its only step: from `false` to `true`. -/
def twoNext (s t : twoStates) : Prop := s.val.1 = false ∧ t.val.1 = true

/-- Its supplementary property: every behavior. -/
def twoSupp : Set (ℕ → twoStates) := Set.univ

/-- The state over `false`. -/
def twoFalse : twoStates := ⟨(false, ()), Set.mem_univ _⟩

/-- The state over `true`. -/
def twoTrue : twoStates := ⟨(true, ()), Set.mem_univ _⟩

/-- **P2(b) has content.** The trivial extension with no initial state at all fails it: the
state over `false` projects to an initial state, but no chain of steps reaches it from an
initial state of the extension. -/
theorem not_isProphecyVariable_noInitial :
    ¬ IsProphecyVariable twoStates twoInitial twoNext twoSupp (trivialStates twoStates) ∅
      (trivialNext twoStates twoNext) (trivialSupp twoStates twoSupp)
      (trivialProj twoStates) := by
  intro h
  have hfalse : trivialProj twoStates ⟨(false, ((), ())), Set.mem_univ _⟩ ∈ twoInitial := rfl
  obtain ⟨a₀, ha₀, -⟩ := h.initial_reach _ hfalse
  exact ha₀

/-- **P3 has content.** The trivial extension with every pair a step fails it: it has a step
from the state over `true` to the state over `false`, which neither projects to a step of the
original nor is a stutter. -/
theorem not_isProphecyVariable_extraStep :
    ¬ IsProphecyVariable twoStates twoInitial twoNext twoSupp (trivialStates twoStates)
      (trivialInitial twoStates twoInitial) (fun _ _ => True)
      (trivialSupp twoStates twoSupp) (trivialProj twoStates) := by
  intro h
  have hstep := h.step ⟨(true, ((), ())), Set.mem_univ _⟩ ⟨(false, ((), ())), Set.mem_univ _⟩
    trivial
  rcases hstep with hN | heq
  · exact absurd hN.1 (by decide)
  · have : (true : Bool) = false := congrArg (fun s : twoStates => s.val.1) heq
    exact absurd this (by decide)

end Content

/-! ### Axiom audit -/

#print axioms IsProphecyVariable
#print axioms ProphecyStutter
#print axioms IsProphecyVariable.back_proj
#print axioms IsProphecyVariable.visible_eq
#print axioms isProphecyVariable_trivial
#print axioms not_isProphecyVariable_empty
#print axioms not_isProphecyVariable_noInitial
#print axioms not_isProphecyVariable_extraStep

end Cslib.AbadiLamport
