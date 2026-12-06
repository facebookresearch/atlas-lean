/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.CSP.AC3
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GeneralizedArcConsistency

open Cslib.Algorithms.Lean.ArcConsistency (BinaryCSP ArcConsistent)

/-- An allowed tuple within the domains whose value at coordinate `i` is `v`. -/
def HasSupport {V : Type*} {k : ℕ} (C : Set (Fin k → V))
    (dom : Fin k → Finset V) (i : Fin k) (v : V) : Prop :=
  ∃ t ∈ C, t i = v ∧ ∀ j, t j ∈ dom j

/-- Every value in every coordinate domain has a support on the constraint. -/
def GAC {V : Type*} {k : ℕ} (C : Set (Fin k → V))
    (dom : Fin k → Finset V) : Prop :=
  ∀ i, ∀ v ∈ dom i, HasSupport C dom i v

/-- A constraint of positive finite arity, with its scope of distinct CSP variables. -/
structure ScopedConstraint (X V : Type*) where
  arity : ℕ
  arity_pos : 1 ≤ arity
  scope : Fin arity ↪ X
  allowed : Set (Fin arity → V)

/-- Every constraint is GAC on the restriction of the global domains to its scope. -/
def CSPGAC {X V : Type*} (constraints : List (ScopedConstraint X V))
    (dom : X → Finset V) : Prop :=
  ∀ c ∈ constraints, GAC c.allowed (fun i => dom (c.scope i))

/-- The two orientations of one binary relation, with the reverse orientation transposed. -/
noncomputable def binaryCSP {V : Type*} (C : Set (Fin 2 → V)) : BinaryCSP (Fin 2) V := by
  classical
  exact {
    arcs := [(0, 1), (1, 0)]
    allowed := fun x y a b =>
      if x = 0 ∧ y = 1 then decide (![a, b] ∈ C)
      else if x = 1 ∧ y = 0 then decide (![b, a] ∈ C)
      else false }

/-- **Generalized arc consistency and its closure.** A constraint of arity `k ≥ 1` is
GAC (domain consistent) when every remaining coordinate value extends to an allowed tuple
within the finite domains. A finite CSP is GAC constraint by constraint on each scope.
For a binary constraint this is consistency of both directed arcs. An empty coordinate
domain eliminates all supports; GAC then holds exactly for the totally empty domain, a
domain wipe-out with no allowed tuple. Support is equivalent to an allowed tuple after
restricting its coordinate to the given singleton. Componentwise unions preserve GAC.
Every initial domain has a unique largest GAC subdomain, retaining exactly its supported
values; this is the output specified for a GAC propagator for the single constraint.

Sources: Bessiere, Hebrard, Hnich and Walsh, *The complexity of reasoning with global
constraints*, Constraints 12 (2007), §§2 and 3.1 of arXiv:0903.1139v1,
doi:10.1007/s10601-006-9007-3; Régin, *A filtering algorithm for constraints of difference
in CSPs*, AAAI-94 (1994), Definition 1, p. 363. The value type need not be finite. -/
theorem_wanted gac_specification {V : Type*} [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (C : Set (Fin k → V)) (D₀ : Fin k → Finset V) :
    (∀ (dom : Fin k → Finset V) (i : Fin k) (v : V),
      HasSupport C dom i v ↔ ∃ t ∈ C, t i = v ∧ t ∈ Fintype.piFinset dom) ∧
    (∀ dom : Fin k → Finset V,
      GAC C dom ↔ ∀ i, ∀ v ∈ dom i,
        ∃ t ∈ C, t i = v ∧ t ∈ Fintype.piFinset dom) ∧
    (∀ (X : Type*) [Finite X] (constraints : List (ScopedConstraint X V))
        (dom : X → Finset V),
      CSPGAC constraints dom ↔ ∀ c ∈ constraints, ∀ i, ∀ v ∈ dom (c.scope i),
        HasSupport c.allowed (fun j => dom (c.scope j)) i v) ∧
    (∀ (B : Set (Fin 2 → V)) (dom : Fin 2 → Finset V),
      GAC B dom ↔ ArcConsistent (binaryCSP B) dom (0, 1) ∧
        ArcConsistent (binaryCSP B) dom (1, 0)) ∧
    (∀ (dom : Fin k → Finset V) (i : Fin k), dom i = ∅ →
      (∀ (j : Fin k) (v : V), ¬HasSupport C dom j v) ∧
      (GAC C dom ↔ ∀ j, dom j = ∅) ∧
      ¬∃ t ∈ C, t ∈ Fintype.piFinset dom) ∧
    (∀ (dom : Fin k → Finset V) (i : Fin k) (v : V), v ∈ dom i →
      (HasSupport C dom i v ↔
        ∃ t ∈ C, t ∈ Fintype.piFinset (Function.update dom i {v}))) ∧
    (∀ D₁ D₂ : Fin k → Finset V,
      (∀ i, D₁ i ⊆ D₀ i) → (∀ i, D₂ i ⊆ D₀ i) →
      GAC C D₁ → GAC C D₂ → GAC C (fun i => D₁ i ∪ D₂ i)) ∧
    (∃! D : Fin k → Finset V,
      (∀ i, D i ⊆ D₀ i) ∧ GAC C D ∧
      (∀ E : Fin k → Finset V, (∀ i, E i ⊆ D₀ i) → GAC C E → ∀ i, E i ⊆ D i) ∧
      (∀ (i : Fin k) (v : V), v ∈ D i ↔ v ∈ D₀ i ∧ HasSupport C D₀ i v))

end Cslib.Algorithms.Lean.GeneralizedArcConsistency
