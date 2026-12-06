/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace Cslib.Logic.Modal.ALC.TableauWanted

open Cslib.Logic HasDynamicDiamond HasDynamicBox

universe u v d

/-- NNF uses the derived ALC conjunction and universal restriction as constructors;
only atomic concepts may be explicitly negated. Truth and falsity use atomic abbreviations. -/
inductive IsNNF (ConceptName : Type u) (Role : Type v) : Concept ConceptName Role → Prop where
  | atom (p : ConceptName) : IsNNF ConceptName Role (.atom p)
  | negAtom (p : ConceptName) : IsNNF ConceptName Role (.not (.atom p))
  | conj {C D : Concept ConceptName Role} (hC : IsNNF ConceptName Role C)
      (hD : IsNNF ConceptName Role D) : IsNNF ConceptName Role (C.and D)
  | disj {C D : Concept ConceptName Role} (hC : IsNNF ConceptName Role C)
      (hD : IsNNF ConceptName Role D) : IsNNF ConceptName Role (C.or D)
  | existsRole (r : Role) {C : Concept ConceptName Role} (hC : IsNNF ConceptName Role C) :
      IsNNF ConceptName Role (dynDiamond r C)
  | forallRole (r : Role) {C : Concept ConceptName Role} (hC : IsNNF ConceptName Role C) :
      IsNNF ConceptName Role (dynBox r C)

/-- Number of nodes in the unary concept's primitive syntax tree. -/
def conceptSize {ConceptName : Type u} {Role : Type v} : Concept ConceptName Role → ℕ
  | .atom _ => 1
  | .false => 1
  | .not C => conceptSize C + 1
  | .or C D => conceptSize C + conceptSize D + 1
  | .triangle _ Cs => conceptSize (Cs PUnit.unit) + 1

/-- Polarity-based NNF conversion with an instrumented syntax-tree work counter.
Each node visit and primitive output constructor costs one unit; unary child lookup and
constant child-map construction also cost one unit. Names are unit-cost symbols.
The atom `p` supplies the page's truth and falsity abbreviations. -/
def normalize {ConceptName : Type u} {Role : Type v} (p : ConceptName) :
    Bool → Concept ConceptName Role → Concept ConceptName Role × ℕ
  | b, .atom q => if b then (.atom q, 2) else (.not (.atom q), 3)
  | b, .false =>
      let atom : Concept ConceptName Role := .atom p
      if b then (atom.and atom.not, 8)
      else (atom.or atom.not, 5)
  | b, .not C =>
      let n := normalize p (!b) C
      (n.1, n.2 + 1)
  | b, .or C D =>
      let n := normalize p b C
      let m := normalize p b D
      if b then (n.1.or m.1, n.2 + m.2 + 2)
      else (n.1.and m.1, n.2 + m.2 + 5)
  | b, .triangle r Cs =>
      let n := normalize p b (Cs PUnit.unit)
      if b then (dynDiamond r n.1, n.2 + 4)
      else (dynBox r n.1, n.2 + 6)

/-- NNF conversion preserves meaning in every nonempty interpretation and takes linear work
in the unit-cost syntax-tree model, rather than merely producing a linearly sized result. -/
def NormalizationCorrect {ConceptName : Type u} {Role : Type v} (p : ConceptName) : Prop :=
  ∀ C : Concept ConceptName Role,
    IsNNF ConceptName Role (normalize p true C).1 ∧
    (∀ (I : Interpretation.{u, v, 0, d} ConceptName Role Empty) (x : I.Domain),
      Satisfies I.modal x (normalize p true C).1 ↔ Satisfies I.modal x C) ∧
    (normalize p true C).2 ≤ 8 * conceptSize C

/-- A fresh natural-number name occurs in no concept assertion or role endpoint. -/
def Fresh {ConceptName : Type u} {Role : Type v}
    (y : ℕ) (A : ABox ConceptName Role ℕ) : Prop :=
  ∀ α ∈ A, match α with
    | .concept _ x => y ≠ x
    | .role _ x z => y ≠ x ∧ y ≠ z

/-- The four branch replacements. Lists represent assertion sets through membership;
their order and repetitions have no semantic significance. -/
inductive Expansion (ConceptName : Type u) (Role : Type v) :
    ABox ConceptName Role ℕ → List (ABox ConceptName Role ℕ) → Prop where
  | conj {A : ABox ConceptName Role ℕ} {C D : Concept ConceptName Role} {x : ℕ}
      (h : Assertion.concept (C.and D) x ∈ A)
      (missing : ¬ (Assertion.concept C x ∈ A ∧ Assertion.concept D x ∈ A)) :
      Expansion ConceptName Role A [[.concept C x, .concept D x] ++ A]
  | disj {A : ABox ConceptName Role ℕ} {C D : Concept ConceptName Role} {x : ℕ}
      (h : Assertion.concept (C.or D) x ∈ A)
      (missingC : Assertion.concept C x ∉ A) (missingD : Assertion.concept D x ∉ A) :
      Expansion ConceptName Role A [.concept C x :: A, .concept D x :: A]
  | existsRole {A : ABox ConceptName Role ℕ} {C : Concept ConceptName Role}
      {r : Role} {x y : ℕ} (h : Assertion.concept (dynDiamond r C) x ∈ A)
      (missing : ¬ ∃ z : ℕ, Assertion.concept C z ∈ A ∧ Assertion.role r x z ∈ A)
      (fresh : Fresh y A) :
      Expansion ConceptName Role A [[.concept C y, .role r x y] ++ A]
  | forallRole {A : ABox ConceptName Role ℕ} {C : Concept ConceptName Role}
      {r : Role} {x y : ℕ} (h : Assertion.concept (dynBox r C) x ∈ A)
      (edge : Assertion.role r x y ∈ A) (missing : Assertion.concept C y ∉ A) :
      Expansion ConceptName Role A [.concept C y :: A]

/-- Finite sets of ABoxes. -/
abbrev Branches (ConceptName : Type u) (Role : Type v) :=
  Finset (ABox ConceptName Role ℕ)

/-- Replace exactly the selected branch by the one or two alternatives of an expansion. -/
def Step {ConceptName : Type u} {Role : Type v}
    (S T : Branches ConceptName Role) : Prop := by
  classical
  exact ∃ A ∈ S, ∃ Bs, Expansion ConceptName Role A Bs ∧ T = S.erase A ∪ Bs.toFinset

/-- All concept assertions of the ABox are in NNF. -/
def NNFBox {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ∀ (C : Concept ConceptName Role) (x : ℕ),
    Assertion.concept C x ∈ A → IsNNF ConceptName Role C

/-- Every branch is in NNF. -/
def NNFBranches {ConceptName : Type u} {Role : Type v}
    (S : Branches ConceptName Role) : Prop :=
  ∀ A ∈ S, NNFBox A

/-- Branch-set consistency is existential, with no TBox. -/
def CollectionConsistent {ConceptName : Type u} {Role : Type v}
    (S : Branches ConceptName Role) : Prop :=
  ∃ A ∈ S, Consistent.{u, v, 0, d} [] A

/-- A complete ABox admits no expansion. -/
def Complete {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ¬ ∃ Bs, Expansion ConceptName Role A Bs

/-- A closed branch contains an atomic clash at one individual. -/
def Closed {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ∃ (p : ConceptName) (x : ℕ),
    Assertion.concept (.atom p) x ∈ A ∧ Assertion.concept (.not (.atom p)) x ∈ A

/-- Open means clash-free, whether or not the branch is complete. -/
def Open {ConceptName : Type u} {Role : Type v} (A : ABox ConceptName Role ℕ) : Prop :=
  ¬ Closed A

/-- Saturation stops exactly when every branch is complete. -/
def Terminal {ConceptName : Type u} {Role : Type v} (S : Branches ConceptName Role) : Prop :=
  ∀ A ∈ S, Complete A

/-- The algorithm answers satisfiable exactly when an open branch remains. -/
def Accepts {ConceptName : Type u} {Role : Type v} (S : Branches ConceptName Role) : Prop :=
  ∃ A ∈ S, Open A

/-- Initial configuration for a concept query at the individual `x₀`. -/
def initialConcept {ConceptName : Type u} {Role : Type v}
    (C₀ : Concept ConceptName Role) (x₀ : ℕ) : Branches ConceptName Role :=
  { [.concept C₀ x₀] }

/-- The ALC tableau algorithm: linear-work NNF preprocessing, termination for arbitrary rule
orders, preservation of branch-set consistency, and correctness of the terminal answer.
The concept query starts at `initialConcept C₀ x₀`; the ABox-consistency variant is the exact
instance `S = {A}` of the same saturation specification. An unsatisfiable answer is `¬ Accepts`.

The TBox is empty: these four rules do not implement general-TBox reasoning. Natural-number
individual names supply infinitely many syntactically fresh witnesses; their denotations need
not be distinct. A supplied concept name expands truth and falsity as `P ∨ ¬P` and `P ∧ ¬P`.
Linear work uses the syntax-tree cost model of `normalize`, with unit-cost names.

Source: F. Baader and U. Sattler, "An overview of tableau algorithms for description logics",
Studia Logica 69(1):5–40 (2001), Section 3, Figure 1 and Definition 3, pp. 7–8, and
Section 3.2, p. 10,
https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf. -/
public theorem_wanted tableau_correct (ConceptName : Type u) (Role : Type v) (p : ConceptName) :
    NormalizationCorrect.{u, v, d} (Role := Role) p ∧
    (∀ (S : Branches ConceptName Role), NNFBranches S →
      Acc (fun T S => Step S T) S ∧
      (∃ T, Relation.ReflTransGen Step S T ∧ Terminal T) ∧
      (∀ T, Relation.ReflTransGen Step S T →
        NNFBranches T ∧
        (CollectionConsistent.{u, v, d} T ↔ CollectionConsistent.{u, v, d} S) ∧
        (Terminal T → (Accepts T ↔ CollectionConsistent.{u, v, d} S)))) ∧
    (∀ (C₀ : Concept ConceptName Role) (x₀ : ℕ), IsNNF ConceptName Role C₀ →
      NNFBranches (initialConcept C₀ x₀) ∧
      (CollectionConsistent.{u, v, d} (initialConcept C₀ x₀) ↔
        ConceptSatisfiable.{u, v, d} [] C₀))

end Cslib.Logic.Modal.ALC.TableauWanted
