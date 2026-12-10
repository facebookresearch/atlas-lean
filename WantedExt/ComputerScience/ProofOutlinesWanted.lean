/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace ProofOutlines

/-- Sequential commands with arbitrary state transformers and set-valued guards. -/
inductive SequentialCommand (State : Type*) where
  | basic (f : State → State)
  | seq (c₁ c₂ : SequentialCommand State)
  | cond (b : Set State) (c₁ c₂ : SequentialCommand State)
  | loop (b : Set State) (c : SequentialCommand State)

/-- Terminating executions; the absence of a derivation does not invalidate a Hoare triple. -/
inductive Executes {State : Type*} : SequentialCommand State → State → State → Prop where
  | basic (f : State → State) (s : State) : Executes (.basic f) s (f s)
  | seq {c₁ c₂ : SequentialCommand State} {s t u : State} :
      Executes c₁ s t → Executes c₂ t u → Executes (.seq c₁ c₂) s u
  | cond_true {b : Set State} {c₁ c₂ : SequentialCommand State} {s t : State} :
      s ∈ b → Executes c₁ s t → Executes (.cond b c₁ c₂) s t
  | cond_false {b : Set State} {c₁ c₂ : SequentialCommand State} {s t : State} :
      s ∉ b → Executes c₂ s t → Executes (.cond b c₁ c₂) s t
  | loop_false {b : Set State} {c : SequentialCommand State} {s : State} :
      s ∉ b → Executes (.loop b c) s s
  | loop_true {b : Set State} {c : SequentialCommand State} {s t u : State} :
      s ∈ b → Executes c s t → Executes (.loop b c) t u →
      Executes (.loop b c) s u

/-- Validity of a partial-correctness triple for a sequential command. -/
def ValidTriple {State : Type*} (p : Set State) (c : SequentialCommand State)
    (q : Set State) : Prop :=
  ∀ s t, s ∈ p → Executes c s t → t ∈ q

/-- Commands annotated by assertions, with sequential bodies inside atomic regions. -/
inductive AnnotatedCommand (State : Type*) where
  | basic (r : Set State) (f : State → State)
  | seq (c₁ c₂ : AnnotatedCommand State)
  | cond (r b : Set State) (c₁ c₂ : AnnotatedCommand State)
  | loop (r b inv : Set State) (c : AnnotatedCommand State)
  | await (r b : Set State) (c : SequentialCommand State)

/-- A component's command and postcondition. -/
abbrev ProofOutline (State : Type*) := AnnotatedCommand State × Set State

/-- A terminated component retains its postcondition and has command `none`. -/
abbrev Component (State : Type*) := Option (AnnotatedCommand State) × Set State

/-- Finite derivations using precisely the six annotated Hoare rules. -/
inductive LocalDerivation {State : Type*} (pre : AnnotatedCommand State → Set State) :
    AnnotatedCommand State → Set State → Prop where
  | basic {r q : Set State} {f : State → State} :
      r ⊆ f ⁻¹' q → LocalDerivation pre (.basic r f) q
  | seq {c₁ c₂ : AnnotatedCommand State} {q : Set State} :
      LocalDerivation pre c₁ (pre c₂) → LocalDerivation pre c₂ q →
      LocalDerivation pre (.seq c₁ c₂) q
  | cond {r b q : Set State} {c₁ c₂ : AnnotatedCommand State} :
      r ∩ b ⊆ pre c₁ → r \ b ⊆ pre c₂ →
      LocalDerivation pre c₁ q → LocalDerivation pre c₂ q →
      LocalDerivation pre (.cond r b c₁ c₂) q
  | loop {r b inv q : Set State} {c : AnnotatedCommand State} :
      r ⊆ inv → inv ∩ b ⊆ pre c → LocalDerivation pre c inv → inv \ b ⊆ q →
      LocalDerivation pre (.loop r b inv c) q
  | await {r b q : Set State} {c : SequentialCommand State} :
      ValidTriple (r ∩ b) c q → LocalDerivation pre (.await r b c) q
  | consequence {c : AnnotatedCommand State} {q q' : Set State} :
      LocalDerivation pre c q → q ⊆ q' → LocalDerivation pre c q'

/-- The operations and defining laws of proof outlines and interference freedom. -/
structure Definitions (State : Type*) where
  pre : AnnotatedCommand State → Set State
  assertions : AnnotatedCommand State → Set (Set State)
  atomics : AnnotatedCommand State → Set (Set State × SequentialCommand State)
  locallyCorrect : ProofOutline State → Prop
  noninterfering : ProofOutline State → Set State → Prop
  interferenceFree : (n : Nat) → (Fin n → Component State) → Prop
  pre_spec : ∀ c, pre c = match c with
    | .basic r _ | .cond r _ _ _ | .loop r _ _ _ | .await r _ _ => r
    | .seq c₁ _ => pre c₁
  assertions_spec : ∀ c, assertions c = match c with
    | .basic r _ | .await r _ _ => {r}
    | .seq c₁ c₂ => assertions c₁ ∪ assertions c₂
    | .cond r _ c₁ c₂ => {r} ∪ assertions c₁ ∪ assertions c₂
    | .loop r _ inv c => {r, inv} ∪ assertions c
  atomics_spec : ∀ c, atomics c = match c with
    | .basic r f => {(r, .basic f)}
    | .seq c₁ c₂ | .cond _ _ c₁ c₂ => atomics c₁ ∪ atomics c₂
    | .loop _ _ _ c => atomics c
    | .await r b c => {(r ∩ b, c)}
  locallyCorrect_spec : ∀ c q, locallyCorrect (c, q) ↔ LocalDerivation pre c q
  noninterfering_spec : ∀ c q p,
    noninterfering (c, q) p ↔ ∀ r a, (r, a) ∈ atomics c → ValidTriple (p ∩ r) a p
  interferenceFree_spec : ∀ n (components : Fin n → Component State),
    interferenceFree n components ↔
      ∀ i j, i ≠ j → ∀ cⱼ, (components j).1 = some cⱼ →
        noninterfering (cⱼ, (components j).2) (components i).2 ∧
          ∀ cᵢ, (components i).1 = some cᵢ →
            ∀ p ∈ assertions cᵢ, noninterfering (cⱼ, (components j).2) p

/-- Proof outlines over arbitrary states: their first annotations, contained assertions and
atomic actions, local correctness generated by all six annotated Hoare rules, directional
preservation of assertions, and interference freedom for every ordered pair of distinct
components. Terminated components retain protected postconditions. Hoare validity is partial
correctness and imposes no termination requirement.

Source: L. Prensa Nieto, *Hoare Logic for Parallel Programs*, Isabelle/HOL
HOL-Hoare_Parallel, May 23, 2024, §§1.1, 1.3, 1.4; S. Owicki and D. Gries,
“An axiomatic proof technique for parallel programs I”, *Acta Informatica* 6 (1976),
319–340; K. R. Apt, F. S. de Boer and E.-R. Olderog, *Verification of Sequential and
Concurrent Programs*, 3rd ed., Springer, 2009. -/
def_wanted proofOutlineDefinitions (State : Type*) : Definitions State

end ProofOutlines
