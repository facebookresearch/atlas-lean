/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Iterate

public section

namespace Cslib.Databases.FunctionalDependencyChaseWanted

/-- A relation name together with a tuple of its schema's arity; constants have the left tag. -/
abbrev Atom {N : Type*} (arity : N → ℕ) (C V : Type*) :=
  (R : N) × (Fin (arity R) → C ⊕ V)

/-- A finite set of schema-indexed atoms, including the empty set. -/
abbrev AtomSet {N : Type*} (arity : N → ℕ) (C V : Type*) :=
  {I : Set (Atom arity C V) // I.Finite}

/-- The tuples of a specified relation. -/
def extent {N C V : Type*} {arity : N → ℕ} (I : AtomSet arity C V) (R : N) :
    Set (Fin (arity R) → C ⊕ V) := {u | ⟨R, u⟩ ∈ I.val}

/-- Apply a term map to every occurrence in every relation, discarding duplicate atoms. -/
def mapTerms {N C V : Type*} {arity : N → ℕ} (h : C ⊕ V → C ⊕ V)
    (I : AtomSet arity C V) : AtomSet arity C V :=
  ⟨(fun a : Atom arity C V => (⟨a.1, h ∘ a.2⟩ : Atom arity C V)) '' I.val,
    I.property.image (fun a : Atom arity C V => (⟨a.1, h ∘ a.2⟩ : Atom arity C V))⟩

/-- Decompose each right-hand side into singleton dependencies, retaining its left side. -/
def singletonDeps {N : Type*} {arity : N → ℕ}
    (deps : (R : N) → Set (FD (Fin (arity R)))) :
    (R : N) → Set (FD (Fin (arity R))) :=
  fun R => {g | ∃ f ∈ deps R, ∃ i ∈ f.rhs, g = ⟨f.lhs, {i}⟩}

/-- A finite-state Post–Turing machine decides the order on injective bit-string encodings.
`none` is blank, `some none` separates the inputs, and `some (some b)` encodes a bit.
The machine halts with its answer under the head within a polynomial number of transitions.
This is a bound for term comparison, not for the entire chase. -/
def PolynomialComparison {C V : Type*} [LinearOrder (C ⊕ V)]
    (encode : C ⊕ V → List Bool) : Prop :=
  Function.Injective encode ∧
    ∃ (q k d : ℕ) (M : Turing.TM0.Machine (Option (Option Bool)) (Fin (q + 1))),
      ∀ a b : C ⊕ V, ∃ (n : ℕ)
        (final : Turing.TM0.Cfg (Option (Option Bool)) (Fin (q + 1))),
        n ≤ k * ((encode a).length + (encode b).length + 1) ^ d ∧
        (fun c => c.bind (Turing.TM0.step M))^[n]
          (some (Turing.TM0.init
            ((encode a).map (fun bit => some (some bit)) ++ [some none] ++
              (encode b).map (fun bit => some (some bit))))) = some final ∧
        Turing.TM0.step M final = none ∧
        final.Tape.head = some (some (decide (a < b)))

/-- Replace the first term by the second, fixing every other term. -/
def replace {C V : Type*} [LinearOrder (C ⊕ V)]
    (p : (C ⊕ V) × (C ⊕ V)) : C ⊕ V → C ⊕ V :=
  Function.update id p.1 p.2

/-- On unequal entries, two constants cause failure; otherwise the larger term is replaced. -/
def replacementOf {C V : Type*} [LinearOrder (C ⊕ V)]
    (a b : C ⊕ V) : Option ((C ⊕ V) × (C ⊕ V)) :=
  match a, b with
  | .inl _, .inl _ => none
  | _, _ => some (max a b, min a b)

/-- One dependency application selects one right-side position in one relation.
A `none` label records a constant conflict; a `some` label records the global replacement. -/
def Step {N C V : Type*} {arity : N → ℕ} [LinearOrder (C ⊕ V)]
    (deps : (R : N) → Set (FD (Fin (arity R)))) (I : AtomSet arity C V)
    (p : Option ((C ⊕ V) × (C ⊕ V))) : Prop :=
  ∃ (R : N) (f : FD (Fin (arity R))), f ∈ deps R ∧
    ∃ i ∈ f.rhs, ∃ u ∈ extent I R, ∃ v ∈ extent I R,
      (∀ j ∈ f.lhs, u j = v j) ∧ u i ≠ v i ∧ p = replacementOf (u i) (v i)

/-- Finite runs may stop at any instance. Failure requires a final failing application,
which is not included in the list of replacements. Lists record execution order. -/
inductive Run {N C V : Type*} {arity : N → ℕ} [LinearOrder (C ⊕ V)]
    (deps : (R : N) → Set (FD (Fin (arity R)))) :
    AtomSet arity C V → List ((C ⊕ V) × (C ⊕ V)) → Option (AtomSet arity C V) → Prop
  | nil (I) : Run deps I [] (some I)
  | fail {I} : Step deps I none → Run deps I [] none
  | next {I p ps outcome} : Step deps I (some p) →
      Run deps (mapTerms (replace p) I) ps outcome → Run deps I (p :: ps) outcome

/-- An infinite run starts at the input and makes an applicable non-failing replacement
at every index. This definition does not assert that an infinite run exists. -/
def InfiniteRun {N C V : Type*} {arity : N → ℕ} [LinearOrder (C ⊕ V)]
    (deps : (R : N) → Set (FD (Fin (arity R)))) (I : AtomSet arity C V)
    (states : ℕ → AtomSet arity C V)
    (replacements : ℕ → (C ⊕ V) × (C ⊕ V)) : Prop :=
  states 0 = I ∧ ∀ n, Step deps (states n) (some (replacements n)) ∧
    states (n + 1) = mapTerms (replace (replacements n)) (states n)

/-- An instance is saturated when no application, including a failing one, is possible. -/
def Saturated {N C V : Type*} {arity : N → ℕ} [LinearOrder (C ⊕ V)]
    (deps : (R : N) → Set (FD (Fin (arity R)))) (I : AtomSet arity C V) : Prop :=
  ¬ ∃ p, Step deps I p

/-- Compose replacements in execution order: the head of the list acts first. -/
def compose {C V : Type*} [LinearOrder (C ⊕ V)]
    (ps : List ((C ⊕ V) × (C ⊕ V))) : C ⊕ V → C ⊕ V :=
  ps.foldr (fun p h => h ∘ replace p) id

/-- The specification of completed FD chase sequences and their associated maps and outcome.
The result selector is available only under existence and uniqueness of completed outcomes. -/
structure Chase {N C V : Type*} (arity : N → ℕ) [LinearOrder (C ⊕ V)]
    (deps : (R : N) → Set (FD (Fin (arity R)))) (I : AtomSet arity C V) where
  sequences : List ((C ⊕ V) × (C ⊕ V)) → Option (AtomSet arity C V) → Prop
  completed_iff : ∀ ps outcome, sequences ps outcome ↔
    Run deps I ps outcome ∧ ∀ J, outcome = some J → Saturated deps J
  singleton_equivalence : ∀ (R : N) (f : FD (Fin (arity R)))
    (r : Set (Fin (arity R) → C ⊕ V)),
    f.HoldsIn r ↔ ∀ i ∈ f.rhs, (FD.mk f.lhs {i}).HoldsIn r
  step_normalization : ∀ (J : AtomSet arity C V) p,
    Step deps J p ↔ Step (singletonDeps deps) J p
  run_normalization : ∀ (J : AtomSet arity C V) ps outcome,
    Run deps J ps outcome ↔ Run (singletonDeps deps) J ps outcome
  infinite_normalization : ∀ (J : AtomSet arity C V) states replacements,
    InfiniteRun deps J states replacements ↔
      InfiniteRun (singletonDeps deps) J states replacements
  hom : (ps : List ((C ⊕ V) × (C ⊕ V))) → (J : AtomSet arity C V) →
    sequences ps (some J) → C ⊕ V → C ⊕ V
  hom_eq : ∀ ps J (success : sequences ps (some J)), hom ps J success = compose ps
  hom_image : ∀ ps J (success : sequences ps (some J)), mapTerms (hom ps J success) I = J
  result : (∃! outcome, ∃ ps, sequences ps outcome) → Option (AtomSet arity C V)
  result_eq : ∀ (unique : ∃! outcome, ∃ ps, sequences ps outcome) ps outcome,
    sequences ps outcome → result unique = outcome
  result_image : ∀ (unique : ∃! outcome, ∃ ps, sequences ps outcome) ps J
    (success : sequences ps (some J)),
    some (mapTerms (hom ps J success) I) = result unique

/-- **The chase for functional dependencies on sets of atoms.** For a finite set of atoms
with tagged constants and variables, fix a strict total term order with constants first and
polynomial-time comparison on injective encodings. `Chase` specifies the completed sequences:
each step selects one right-side position of an existing `FD`, checks left-side agreement and
right-side disagreement, and either fails on distinct constants or replaces the larger term
by the smaller throughout every relation. Arbitrary right sides have the same step and run
semantics as their singleton decomposition.

Finite runs stopping before saturation are partial; a completed sequence ends in failure or
saturation. Infinite runs are described by `InfiniteRun`. Failure (`none`) is distinct from a
successful empty set (`some ∅`). A successful sequence's homomorphism composes its replacements
in execution order. Under an explicit unique-existence hypothesis, every
completed sequence has the selected result, and every successful choice maps the input onto
that result. No equality between different choices of homomorphism on individual terms is
required. The comparison bound uses a finite-state Post–Turing machine; no termination or
uniqueness theorem for the chase is assumed here.

M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*,
preliminary version of 19 August 2022, Definitions 10.2, 10.3 and 10.5 and the chase
homomorphism (pp. 70–73), <https://github.com/pdm-book/community>. -/
def_wanted functionalDependencyChase {N C V : Type*} (arity : N → ℕ)
    [LinearOrder (C ⊕ V)] (constantsFirst : ∀ (c : C) (v : V),
      (Sum.inl c : C ⊕ V) < Sum.inr v)
    (encode : C ⊕ V → List Bool) (comparisonPolynomial : PolynomialComparison encode)
    (deps : (R : N) → Set (FD (Fin (arity R)))) (I : AtomSet arity C V) :
    Chase arity deps I

end Cslib.Databases.FunctionalDependencyChaseWanted
