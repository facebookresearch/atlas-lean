/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Range

/-!
# Late transition semantics of the π-calculus

Literal-name agents, defining equations, capture-avoiding substitution, and the least
labelled transition relation of Milner, Parrow and Walker, *A calculus of mobile processes, II*,
Information and Computation 100(1):41–77 (1992), Sections 1.1–1.3 and Tables 1–2.
The de Bruijn reduction syntax is not used here: displayed binders and their freshness matter.
-/

@[expose] public section

namespace Cslib.PiCalculus.Late

universe u v

/-- An infinite enumerated set of names and identifiers with nonnegative arities. -/
structure Signature where
  Name : Type u
  enumeration : ℕ ≃ Name
  Identifier : Type v
  arity : Identifier → ℕ

/-- Agents as written; `input x y P` and `restrict y P` bind `y` in `P`. -/
inductive Agent (s : Signature.{u, v}) where
  | nil
  | output (x y : s.Name) (P : Agent s)
  | input (x y : s.Name) (P : Agent s)
  | silent (P : Agent s)
  | restrict (y : s.Name) (P : Agent s)
  | matchName (x y : s.Name) (P : Agent s)
  | parallel (P Q : Agent s)
  | choice (P Q : Agent s)
  | call (A : s.Identifier) (args : Fin (s.arity A) → s.Name)

/-- Names with a free occurrence, with input and restriction binding only their continuation. -/
def Agent.freeNames {s : Signature} : Agent s → Set s.Name
  | .nil => ∅
  | .output x y P => {x, y} ∪ P.freeNames
  | .input x y P => {x} ∪ (P.freeNames \ {y})
  | .silent P => P.freeNames
  | .restrict y P => P.freeNames \ {y}
  | .matchName x y P => {x, y} ∪ P.freeNames
  | .parallel P Q => P.freeNames ∪ Q.freeNames
  | .choice P Q => P.freeNames ∪ Q.freeNames
  | .call _ args => Set.range args

/-- Bound occurrences, including those reached by finitely unfolding defining bodies. -/
inductive BoundOccurrence {s : Signature} (body : s.Identifier → Agent s) :
    s.Name → Agent s → Prop where
  | output {z x y : s.Name} {P : Agent s} :
      BoundOccurrence body z P → BoundOccurrence body z (.output x y P)
  | inputBinder (x y : s.Name) (P : Agent s) : BoundOccurrence body y (.input x y P)
  | inputBody {z x y : s.Name} {P : Agent s} :
      BoundOccurrence body z P → BoundOccurrence body z (.input x y P)
  | silent {z : s.Name} {P : Agent s} :
      BoundOccurrence body z P → BoundOccurrence body z (.silent P)
  | restrictBinder (y : s.Name) (P : Agent s) : BoundOccurrence body y (.restrict y P)
  | restrictBody {z y : s.Name} {P : Agent s} :
      BoundOccurrence body z P → BoundOccurrence body z (.restrict y P)
  | matchName {z x y : s.Name} {P : Agent s} :
      BoundOccurrence body z P → BoundOccurrence body z (.matchName x y P)
  | parallelLeft {z : s.Name} {P Q : Agent s} :
      BoundOccurrence body z P → BoundOccurrence body z (.parallel P Q)
  | parallelRight {z : s.Name} {P Q : Agent s} :
      BoundOccurrence body z Q → BoundOccurrence body z (.parallel P Q)
  | choiceLeft {z : s.Name} {P Q : Agent s} :
      BoundOccurrence body z P → BoundOccurrence body z (.choice P Q)
  | choiceRight {z : s.Name} {P Q : Agent s} :
      BoundOccurrence body z Q → BoundOccurrence body z (.choice P Q)
  | call {z : s.Name} (A : s.Identifier) (args : Fin (s.arity A) → s.Name) :
      BoundOccurrence body z (body A) → BoundOccurrence body z (.call A args)

/-- The set of names with a bound occurrence; calls use their defining body. -/
def Agent.boundNames {s : Signature} (body : s.Identifier → Agent s) (P : Agent s) :
    Set s.Name := {z | BoundOccurrence body z P}

/-- One defining equation per identifier, with distinct formals and finite bound-name sets. -/
structure Equations (s : Signature) where
  parameters : (A : s.Identifier) → Fin (s.arity A) → s.Name
  body : s.Identifier → Agent s
  distinct : ∀ A, Function.Injective (parameters A)
  freeNames : ∀ A, (body A).freeNames ⊆ Set.range (parameters A)
  finiteBoundNames : ∀ A, ((body A).boundNames body).Finite

/-- All free and bound names of an agent. -/
def Agent.names {s : Signature} (d : Equations s) (P : Agent s) : Set s.Name :=
  P.freeNames ∪ P.boundNames d.body

/-- The union of all names of several agents. -/
def agentsNames {s : Signature} (d : Equations s) (agents : List (Agent s)) : Set s.Name :=
  {z | ∃ P ∈ agents, z ∈ P.names d}

/-- A name substitution that fixes all but finitely many names. -/
structure Substitution (s : Signature) where
  map : s.Name → s.Name
  finiteSupport : Set.Finite {x | map x ≠ x}

/-- Simultaneous tuple replacement; the formal tuple is distinct when used in an equation. -/
noncomputable def tupleSubstitution {s : Signature} {n : ℕ}
    (xs ys : Fin n → s.Name) : Substitution s := by
  classical
  let f := fun z => if h : ∃ i, xs i = z then ys (Classical.choose h) else z
  refine ⟨f, (Set.finite_range xs).subset ?_⟩
  intro z hz
  by_contra h
  have hn : ¬ ∃ i, xs i = z := h
  exact hz (by simp [f, hn])

/-- The singleton replacement `{y/x}`. -/
noncomputable def singleSubstitution {s : Signature} (x y : s.Name) : Substitution s :=
  tupleSubstitution (fun _ : Fin 1 => x) (fun _ => y)

/-- The name map for `{w/y}σ` when `σ` fixes `w`: replace `y` by `w`, otherwise use `σ`. -/
noncomputable def composite {s : Signature} (y w : s.Name) (σ : Substitution s) :
    Substitution s := by
  classical
  let f := fun z => if z = y then w else σ.map z
  refine ⟨f, ((Set.finite_singleton y).union σ.finiteSupport).subset ?_⟩
  intro z hz
  by_cases h : z = y
  · exact Or.inl h
  · exact Or.inr (by simpa [f, h] using hz)

/-- The first name outside `fn((y)P, Q)` that is fixed by the substitution. -/
def FirstFresh {s : Signature} (σ : Substitution s) (y : s.Name)
    (P Q : Agent s) (w : s.Name) : Prop :=
  w ∉ (.restrict y P : Agent s).freeNames ∪ Q.freeNames ∧ σ.map w = w ∧
    ∀ z, s.enumeration.symm z < s.enumeration.symm w →
      z ∈ (.restrict y P : Agent s).freeNames ∪ Q.freeNames ∨ σ.map z ≠ z

/-- Simultaneous free-name replacement, with the source's exact change-of-binder convention. -/
structure SubstitutionLaws {s : Signature}
    (substitute : Agent s → Substitution s → Agent s) : Prop where
  freeNames : ∀ P σ, (substitute P σ).freeNames = σ.map '' P.freeNames
  nil : ∀ σ, substitute .nil σ = .nil
  output : ∀ x y P σ,
    substitute (.output x y P) σ = .output (σ.map x) (σ.map y) (substitute P σ)
  input : ∀ x y P σ, ∃ w,
    FirstFresh σ y P (substitute P σ) w ∧
      substitute (.input x y P) σ =
        .input (σ.map x) w (substitute P (composite y w σ))
  silent : ∀ P σ, substitute (.silent P) σ = .silent (substitute P σ)
  restrict : ∀ y P σ, ∃ w,
    FirstFresh σ y P (substitute P σ) w ∧
      substitute (.restrict y P) σ =
        .restrict w (substitute P (composite y w σ))
  matchName : ∀ x y P σ,
    substitute (.matchName x y P) σ = .matchName (σ.map x) (σ.map y) (substitute P σ)
  parallel : ∀ P Q σ,
    substitute (.parallel P Q) σ = .parallel (substitute P σ) (substitute Q σ)
  choice : ∀ P Q σ,
    substitute (.choice P Q) σ = .choice (substitute P σ) (substitute Q σ)
  call : ∀ A args σ, substitute (.call A args) σ = .call A (σ.map ∘ args)

/-- Silent actions, free outputs, inputs and bound outputs; the latter two bind their object. -/
inductive Action (s : Signature) where
  | silent
  | output (x y : s.Name)
  | input (x y : s.Name)
  | boundOutput (x y : s.Name)

/-- Bound names of an action. -/
def Action.boundNames {s : Signature} : Action s → Set s.Name
  | .silent | .output _ _ => ∅
  | .input _ y | .boundOutput _ y => {y}

/-- All names of an action, including its bound object. -/
def Action.names {s : Signature} : Action s → Set s.Name
  | .silent => ∅
  | .output x y | .input x y | .boundOutput x y => {x, y}

/-- Closure under Table 2, with symmetric choice, propagation and communication rules. -/
structure RulesClosed {s : Signature} (d : Equations s)
    (substitute : Agent s → Substitution s → Agent s)
    (R : Agent s → Action s → Agent s → Prop) : Prop where
  silent : ∀ P, R (.silent P) .silent P
  output : ∀ x y P, R (.output x y P) (.output x y) P
  input : ∀ x z w P, w ∉ (.restrict z P : Agent s).freeNames →
    R (.input x z P) (.input x w) (substitute P (singleSubstitution z w))
  choiceLeft : ∀ P Q α P', R P α P' → R (.choice P Q) α P'
  choiceRight : ∀ P Q α Q', R Q α Q' → R (.choice P Q) α Q'
  matchName : ∀ x P α P', R P α P' → R (.matchName x x P) α P'
  call : ∀ A args α P',
    R (substitute (d.body A) (tupleSubstitution (d.parameters A) args)) α P' →
      R (.call A args) α P'
  parallelLeft : ∀ P Q α P', R P α P' → Disjoint α.boundNames Q.freeNames →
    R (.parallel P Q) α (.parallel P' Q)
  parallelRight : ∀ P Q α Q', R Q α Q' → Disjoint α.boundNames P.freeNames →
    R (.parallel P Q) α (.parallel P Q')
  communicationLeft : ∀ P Q P' Q' x y z,
    R P (.output x y) P' → R Q (.input x z) Q' →
      R (.parallel P Q) .silent (.parallel P' (substitute Q' (singleSubstitution z y)))
  communicationRight : ∀ P Q P' Q' x y z,
    R P (.input x z) P' → R Q (.output x y) Q' →
      R (.parallel P Q) .silent (.parallel (substitute P' (singleSubstitution z y)) Q')
  closingLeft : ∀ P Q P' Q' x w,
    R P (.boundOutput x w) P' → R Q (.input x w) Q' →
      R (.parallel P Q) .silent (.restrict w (.parallel P' Q'))
  closingRight : ∀ P Q P' Q' x w,
    R P (.input x w) P' → R Q (.boundOutput x w) Q' →
      R (.parallel P Q) .silent (.restrict w (.parallel P' Q'))
  restrict : ∀ P P' α y, R P α P' → y ∉ α.names →
    R (.restrict y P) α (.restrict y P')
  openOutput : ∀ P P' x y w, R P (.output x y) P' → y ≠ x →
    w ∉ (.restrict y P' : Agent s).freeNames →
      R (.restrict y P) (.boundOutput x w) (substitute P' (singleSubstitution y w))

/-- Substitution and the least relation closed under the late transition rules. -/
structure Semantics {s : Signature} (d : Equations s) where
  substitute : Agent s → Substitution s → Agent s
  substitutionLaws : SubstitutionLaws substitute
  transition : Agent s → Action s → Agent s → Prop
  closed : RulesClosed d substitute transition
  least : ∀ R : Agent s → Action s → Agent s → Prop,
    RulesClosed d substitute R → ∀ P α P', transition P α P' → R P α P'

/-- **Late transition semantics of the π-calculus.** For any infinite, enumerated name set
and identifiers of arbitrary nonnegative arity (`s`), with one defining equation per identifier,
distinct formal parameters, free names contained in those parameters, and finite bound-name sets
(`d`), construct simultaneous finitely supported capture-avoiding substitution and the least
labelled transition relation satisfying all of Table 2, including symmetric rules.

The syntax retains literal binders, without quotienting by alpha-conversion. Substitution chooses
the first name in the fixed enumeration outside `fn((y)P, Pσ)` and fixed by `σ`. In both binder
laws, `P{w/y}σ` is one application of the composite name substitution: `y` maps to `w`
(which equals `σ.map w`), and every other `z` maps to `σ.map z`. Its support is contained in
`{y} ∪ {z | σ.map z ≠ z}`. Input only renames
the displayed binder; the transmitted name is instantiated in the free communication rule.
Bound communication, restriction and opening use precisely the stated name conditions.

Source: R. Milner, J. Parrow and D. Walker, *A calculus of mobile processes, II*, Information and
Computation 100(1):41–77 (1992), Section 1.1, Definitions 1–7; Sections 1.2–1.3, Definition 8,
Tables 1–2 and the discussion of late instantiation following Table 2. The fixed enumeration
is represented by `s.enumeration : ℕ ≃ s.Name`.
-/
def_wanted lateTransitionSemantics (s : Signature.{u, v}) (d : Equations s) : Semantics d

end Cslib.PiCalculus.Late
