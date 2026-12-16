/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.TQBFDefs
public import Mathlib.Data.Finset.Prod

/-! # Expansion-based QBF calculi -/

@[expose] public section

namespace Cslib.Logic.LegacyPL.QBFExpansion

/-- A closed prenex CNF in `EvalQBF`'s representation. The variables are distinct, and the
matrix mentions only bound variables. A `true` flag denotes an existential quantifier. -/
structure Formula where
  quantifiers : List (Bool × ℕ)
  matrix : CNF
  distinct : (quantifiers.map Prod.snd).Nodup
  closed : ∀ C ∈ matrix, ∀ l ∈ C, ∃ e : Bool, (e, l.1) ∈ quantifiers

/-- Truth of the quantified formula, using the existing `EvalQBF` semantics. -/
def Formula.Holds (Φ : Formula) : Prop :=
  MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete.EvalQBF
    Φ.quantifiers Φ.matrix (fun _ ↦ false)

/-- Zero-based position of a variable in the prefix. For opposite quantifier kinds, comparison
of positions agrees with comparison of their quantifier blocks. -/
def Formula.position (Φ : Formula) (x : ℕ) : ℕ := (Φ.quantifiers.map Prod.snd).idxOf x

/-- An annotation value is a Boolean value or the IRM-calc symbol `*`. -/
inductive Value
  | bit (value : Bool)
  | star
  deriving DecidableEq

/-- The graph of a finite partial assignment; assignment and rule predicates impose
single-valuedness where needed. -/
abbrev Annotation := Finset (ℕ × Value)

/-- Variables assigned by the annotation. -/
def Annotation.domain (σ : Annotation) : Finset ℕ := σ.image Prod.fst

/-- No variable is assigned two different values. -/
def Annotation.SingleValued (σ : Annotation) : Prop :=
  ∀ a ∈ σ, ∀ b ∈ σ, a.1 = b.1 → a.2 = b.2

instance (σ : Annotation) : Decidable σ.SingleValued := by
  unfold Annotation.SingleValued
  infer_instance

/-- The part of `σ` defined outside the domain of `τ`. -/
def Annotation.outside (σ τ : Annotation) : Annotation :=
  σ.filter fun p ↦ p.1 ∉ τ.domain

/-- **Completion of an annotation.** Keep `σ` on its domain and use `τ` elsewhere. -/
def Annotation.complete (σ τ : Annotation) : Annotation := σ ∪ τ.outside σ

/-- A single-valued partial Boolean assignment to the universal variables of `Φ`. -/
def Formula.BooleanAssignment (Φ : Formula) (τ : Annotation) : Prop :=
  τ.SingleValued ∧ ∀ p ∈ τ, (false, p.1) ∈ Φ.quantifiers ∧ p.2 ≠ .star

instance (Φ : Formula) (τ : Annotation) : Decidable (Φ.BooleanAssignment τ) := by
  unfold Formula.BooleanAssignment
  infer_instance

/-- A Boolean assignment to all universal variables, rather than only a subset. -/
def Formula.CompleteAssignment (Φ : Formula) (τ : Annotation) : Prop :=
  Φ.BooleanAssignment τ ∧ ∀ q ∈ Φ.quantifiers, q.1 = false → q.2 ∈ τ.domain

instance (Φ : Formula) (τ : Annotation) : Decidable (Φ.CompleteAssignment τ) := by
  unfold Formula.CompleteAssignment
  infer_instance

/-- Retain only the assignments to universals preceding the variable `x`. -/
def Formula.restrictBefore (Φ : Formula) (x : ℕ) (σ : Annotation) : Annotation :=
  σ.filter fun p ↦ (false, p.1) ∈ Φ.quantifiers ∧ Φ.position p.1 < Φ.position x

/-- A signed variable together with its annotation. Rules only introduce existential literals,
with annotations restricted to earlier universals. -/
structure AnnotatedLiteral where
  literal : ℕ × Bool
  annotation : Annotation
  deriving DecidableEq

/-- Clauses of annotated literals are finite sets, so order and repetitions do not matter. -/
abbrev Clause := Finset AnnotatedLiteral

/-- Given a matrix clause and an assignment, keep just the existential literals and annotate each
with the part of the assignment on earlier universals. -/
def axiomClause (Φ : Formula) (C : CNFClause) (τ : Annotation) : Clause :=
  ((C.filter fun l ↦ (true, l.1) ∈ Φ.quantifiers).map fun l ↦
    (⟨l, Φ.restrictBefore l.1 τ⟩ : AnnotatedLiteral)).toFinset

/-- Every universal literal of the matrix clause is assigned its falsifying value. -/
def Formula.FalsifiesUniversals (Φ : Formula) (C : CNFClause) (τ : Annotation) : Prop :=
  ∀ l ∈ C, (false, l.1) ∈ Φ.quantifiers → (l.1, .bit (!l.2)) ∈ τ

instance (Φ : Formula) (C : CNFClause) (τ : Annotation) :
    Decidable (Φ.FalsifiesUniversals C τ) := by
  unfold Formula.FalsifiesUniversals
  infer_instance

/-- The partial assignment falsifying the universal literals appearing in a nontautological
matrix clause. Universal variables absent from the clause receive no value. -/
def irAssignment (Φ : Formula) (C : CNFClause) : Annotation :=
  ((C.filter fun l ↦ (false, l.1) ∈ Φ.quantifiers).map fun l ↦
    (l.1, Value.bit (!l.2))).toFinset

/-- The clause contains no variable with both polarities. -/
def Nontautological (C : CNFClause) : Prop := ∀ l ∈ C, (l.1, !l.2) ∉ C

instance (C : CNFClause) : Decidable (Nontautological C) := by
  unfold Nontautological
  infer_instance

/-- **Instantiation of an annotated clause.** Complete each existing annotation with `τ`,
then restrict the result to earlier universals. Existing values are not overwritten. This
operation also transfers stars during IRM-resolution; the separate instantiation inference
requires a Boolean assignment.

Source: [O. Beyersdorff, L. Chew and M. Janota, *Proof Complexity of Resolution-based QBF Calculi*
(STACS 2015, §2, Figs. 4–5 and completion, pp. 80–81)][beyersdorffChewJanota2015qbf]. -/
def instantiate (Φ : Formula) (τ : Annotation) (C : Clause) : Clause :=
  C.image fun l ↦ ⟨l.literal, Φ.restrictBefore l.literal.1 (l.annotation.complete τ)⟩

/-- **Compatibility of two IRM resolution pivots.** At every shared variable, their annotations
agree on a Boolean value. The shared part may be empty or use only one Boolean value. Variables
present on just one side may carry a star.

Source: [O. Beyersdorff, L. Chew and M. Janota, *Proof Complexity of Resolution-based QBF Calculi*
(STACS 2015, §2, Fig. 5, p. 80)][beyersdorffChewJanota2015qbf]. -/
def Annotation.IRMCompatible (σ τ : Annotation) : Prop :=
  ∀ a ∈ σ, ∀ b ∈ τ, a.1 = b.1 → a.2 = b.2 ∧ a.2 ≠ .star

instance (σ τ : Annotation) : Decidable (σ.IRMCompatible τ) := by
  unfold Annotation.IRMCompatible
  infer_instance

/-- **Merge of same-domain annotations.** Keep agreements and place a star at disagreements.
The merge inference checks that the two domains agree and the signed literals are identical.

Source: [O. Beyersdorff, L. Chew and M. Janota, *Proof Complexity of Resolution-based QBF Calculi*
(STACS 2015, §2, Fig. 5, p. 80)][beyersdorffChewJanota2015qbf]. -/
def Annotation.merge (σ τ : Annotation) : Annotation :=
  ((σ ×ˢ τ).filter fun p ↦ p.1.1 = p.2.1).image fun p ↦
    (p.1.1, if p.1.2 = p.2.2 then p.1.2 else .star)

/-- Remove ordinary complementary literals with identical annotations and unite the two tails. -/
def resolvent (x : ℕ) (τ : Annotation) (C D : Clause) : Clause :=
  C.erase ⟨(x, true), τ⟩ ∪ D.erase ⟨(x, false), τ⟩

/-- Remove opposite pivot literals and instantiate each remaining premise by the part of the
other pivot annotation outside its own pivot domain. Common assignments are not transferred. -/
def irmResolvent (Φ : Formula) (x : ℕ) (σ τ : Annotation) (C D : Clause) : Clause :=
  instantiate Φ (τ.outside σ) (C.erase ⟨(x, true), σ⟩) ∪
    instantiate Φ (σ.outside τ) (D.erase ⟨(x, false), τ⟩)

/-- Replace two occurrences of the same signed literal by one with their merged annotation. -/
def mergeClause (C : Clause) (a b : AnnotatedLiteral) : Clause :=
  insert ⟨a.literal, a.annotation.merge b.annotation⟩ ((C.erase a).erase b)

/-- The three expansion-based calculi. -/
inductive Calculus
  | forallExpRes
  | irCalc
  | irmCalc
  deriving DecidableEq

/-- **Universal expansion resolution, IR-calc, and IRM-calc.** In universal expansion
resolution, an axiom is instantiated by a complete Boolean assignment falsifying all its
universal literals; the false constants are discarded. In IR and IRM, a nontautological axiom
uses only the falsifying assignments of universals in that clause. Universal expansion and IR
resolve on opposite literals with identical annotations. IR and IRM admit explicit partial
Boolean instantiation. IRM resolves on agreeing Boolean annotations in the intersection of the
pivots' domains, transferring the disjoint remainders to the other premise, and may merge two
copies of a signed literal when their annotation domains agree.

Source: [O. Beyersdorff, L. Chew and M. Janota, *Proof Complexity of Resolution-based QBF Calculi*
(STACS 2015, §2, Figs. 3–5, pp. 79–81)][beyersdorffChewJanota2015qbf]. -/
inductive Derives (k : Calculus) (Φ : Formula) : Clause → Prop
  | expansionAx {C : CNFClause} {τ : Annotation} :
      k = .forallExpRes → C ∈ Φ.matrix → Φ.CompleteAssignment τ →
      Φ.FalsifiesUniversals C τ → Derives k Φ (axiomClause Φ C τ)
  | irAx {C : CNFClause} :
      k ≠ .forallExpRes → C ∈ Φ.matrix → Nontautological C →
      Derives k Φ (axiomClause Φ C (irAssignment Φ C))
  | resolve {C D : Clause} {x : ℕ} {τ : Annotation} :
      k ≠ .irmCalc → Derives k Φ C → Derives k Φ D →
      (⟨(x, true), τ⟩ : AnnotatedLiteral) ∈ C → (⟨(x, false), τ⟩ : AnnotatedLiteral) ∈ D →
      Derives k Φ (resolvent x τ C D)
  | inst {C : Clause} {τ : Annotation} :
      k ≠ .forallExpRes → Derives k Φ C → Φ.BooleanAssignment τ →
      Derives k Φ (instantiate Φ τ C)
  | resolveIRM {C D : Clause} {x : ℕ} {σ τ : Annotation} :
      k = .irmCalc → Derives k Φ C → Derives k Φ D →
      (⟨(x, true), σ⟩ : AnnotatedLiteral) ∈ C → (⟨(x, false), τ⟩ : AnnotatedLiteral) ∈ D →
      σ.IRMCompatible τ → Derives k Φ (irmResolvent Φ x σ τ C D)
  | merge {C : Clause} {a b : AnnotatedLiteral} :
      k = .irmCalc → Derives k Φ C → a ∈ C → b ∈ C → a.literal = b.literal →
      a.annotation.domain = b.annotation.domain → Derives k Φ (mergeClause C a b)

/-- A refutation in the chosen calculus is a derivation of the empty annotated clause. -/
def Refutable (k : Calculus) (Φ : Formula) : Prop := Derives k Φ ∅

end Cslib.Logic.LegacyPL.QBFExpansion
