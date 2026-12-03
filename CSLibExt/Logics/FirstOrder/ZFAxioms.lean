/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.NaturalDeduction
public import Mathlib.ModelTheory.Graph

/-!
# Zermelo–Fraenkel set theory

Use Mathlib's signature `Language.graph` for its single binary relation, read as membership.
Equality is logical equality. There are no constants, function symbols, or graph axioms.
The theory is a set of sentences, not a Lean type of sets satisfying the axioms. The two
schemata quantify over syntax with any finite list of parameters. Object-theory proofs of
sentences use `Cslib.Logic.FOL.Provable` on this set of sentences.

## References

- Peter Koepke, *Models of Set Theory I*, University of Bonn lecture notes, Summer 2013,
  §1, p. 1 (including the at-most-one Replacement premise and successor-closed Infinity).
- Alexandre Miquel, *An Introduction to Forcing*, Universidad de la República course notes,
  2014, Chapter 1, §1.2.1, p. 16 (parameter closure, subset in Power Set, and Regularity).
  His formulations of Infinity and Replacement differ from the ones used here.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation "#ₛ" i => Term.var (Sum.inr i)
local notation:50 i:51 " ∈ₒ " j:51 => Language.adj.boundedFormula₂ (#ₛ i) (#ₛ j)
local notation:50 i:51 " =ₒ " j:51 => Term.bdEqual (#ₛ i) (#ₛ j)
local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

namespace ZFAxiom

-- Bound variables are levels: the innermost binder consumes the highest index.

/-- **Extensionality.** Any two sets with the same members are equal. -/
def extensionality : Language.graph.Sentence :=
  ((((2 ∈ₒ 0).iff (2 ∈ₒ 1) : Language.graph.BoundedFormula Empty 3).all).imp
    (0 =ₒ 1)).all.all

/-- **Pairing.** For every `x` and `y` there is a set whose members are exactly `x` and `y`. -/
def pairing : Language.graph.Sentence :=
  (((3 ∈ₒ 2).iff ((3 =ₒ 0) ⊔ (3 =ₒ 1)) : Language.graph.BoundedFormula Empty 4).all).ex.all.all

/-- **Union.** For every `x` there is a set containing exactly the members of the members of
`x`. -/
def union : Language.graph.Sentence :=
  (((2 ∈ₒ 1).iff (((2 ∈ₒ 3) ⊓ (3 ∈ₒ 0) : Language.graph.BoundedFormula Empty 4).ex)).all).ex.all

/-- **Power Set.** For every `x` there is a set whose members are exactly the subsets of `x`. -/
def powerSet : Language.graph.Sentence :=
  (((2 ∈ₒ 1).iff (((3 ∈ₒ 2).imp (3 ∈ₒ 0) : Language.graph.BoundedFormula Empty 4).all)).all).ex.all

/-- **Infinity.** There is a set containing an empty set and, for each member `u`, a member
whose members are exactly `u` and the members of `u`. -/
def infinity : Language.graph.Sentence :=
  let hasEmpty : Language.graph.BoundedFormula Empty 1 :=
    ((1 ∈ₒ 0) ⊓ ((2 ∈ₒ 1).not : Language.graph.BoundedFormula Empty 3).all).ex
  let hasSuccessors : Language.graph.BoundedFormula Empty 1 :=
    ((1 ∈ₒ 0).imp ((2 ∈ₒ 0) ⊓ ((3 ∈ₒ 2).iff ((3 ∈ₒ 1) ⊔ (3 =ₒ 1)) :
      Language.graph.BoundedFormula Empty 4).all).ex).all
  (hasEmpty ⊓ hasSuccessors).ex

/-- **Foundation.** Every nonempty set `x` has a member with no members in common with `x`. -/
def foundation : Language.graph.Sentence :=
  (((1 ∈ₒ 0) : Language.graph.BoundedFormula Empty 2).ex.imp
    ((1 ∈ₒ 0) ⊓ ((2 ∈ₒ 1).imp (2 ∈ₒ 0).not : Language.graph.BoundedFormula Empty 3).all).ex).all

private def closeParameters {k : ℕ} (φ : Language.graph.Formula (Fin k)) :
    Language.graph.Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) φ).alls

private def placeVariables {k l n : ℕ} (φ : Language.graph.Formula (Fin k ⊕ Fin l))
    (slots : Fin l → Fin n) : Language.graph.BoundedFormula (Fin k) n :=
  BoundedFormula.relabel (Sum.elim Sum.inl (Sum.inr ∘ slots)) φ

/-- **Separation.** For a formula `φ` with one distinguished variable `u` and `k` parameter
slots, universally close the parameters over the sentence saying that for every `x` there is
 a set with exactly the members `u` of `x` satisfying `φ`. -/
@[no_expose] def separation {k : ℕ} (φ : Language.graph.Formula (Fin k ⊕ Fin 1)) :
    Language.graph.Sentence :=
  let body := placeVariables φ ![(2 : Fin 3)]
  closeParameters (((2 ∈ₒ 1).iff ((2 ∈ₒ 0) ⊓ body)).all.ex.all)

/-- **Replacement.** For a formula `φ` with distinguished variables `u, v` and `k` parameter
slots, universally close the parameters over the implication: if each `u` has at most one
`v` satisfying `φ`, then every `x` has a set containing exactly the `v` for which `φ` holds
for some `u` in `x`. -/
@[no_expose] def replacement {k : ℕ} (φ : Language.graph.Formula (Fin k ⊕ Fin 2)) :
    Language.graph.Sentence :=
  let functional : Language.graph.Formula (Fin k) :=
    ((placeVariables φ ![0, 1] ⊓ placeVariables φ ![0, 2]).imp (1 =ₒ (2 : Fin 3))).all.all.all
  let image : Language.graph.Formula (Fin k) :=
    (((2 ∈ₒ 1).iff ((3 ∈ₒ 0) ⊓ placeVariables φ ![(3 : Fin 4), 2]).ex).all).ex.all
  closeParameters (functional.imp image)

end ZFAxiom

open ZFAxiom

/-- **Zermelo–Fraenkel set theory ZF as a first-order theory.** In the language with logical
 equality and one binary relation `∈` (Mathlib's `Language.graph`, with `adj` read as `∈`),
 `ZFTheory` contains exactly these sentences and schema instances:

 * Extensionality: sets with the same members are equal.
 * Pairing: for each `x, y` there is a set whose members are precisely `x` and `y`.
 * Union: for each `x` there is a set containing exactly the members of the members of `x`.
 * Power Set: for each `x` there is a set whose members are precisely the subsets of `x`.
 * Infinity: some set contains an empty set and is closed under `u ↦ u ∪ {u}`.
 * Foundation: every inhabited set `x` has a member with no members in common with `x`.
 * Separation: for every formula `φ(u, w⃗)` and every assignment of the parameters `w⃗`,
   every `x` has a subset consisting of exactly the `u ∈ x` satisfying `φ(u, w⃗)`.
 * Replacement: for every formula `φ(u, v, w⃗)` and every assignment of `w⃗`, if `φ` is
   single-valued (at most one `v` for each `u` in the entire domain), then for every `x`
   a set contains exactly the `v` with `φ(u, v, w⃗)` for some `u ∈ x`. Totality is not required.

 All formula bodies, including those with quantifiers, are allowed. The distinguished slots are
 separate from the finite parameter slots, which list exactly the other free variables of the
 body. Capture-free relabeling preserves bound variables. All parameters are universally closed,
 including the case of no parameters. The two outputs compared by the Replacement guard use
 distinct fresh variables. There is no separate Empty Set axiom or axiom of Choice. See Koepke,
 *Models of Set Theory I* (2013), §1, and Alexandre Miquel, *An Introduction to Forcing*
 (2014), Chapter 1, §1.2.1. -/
def ZFTheory : Language.graph.Theory :=
  {extensionality, pairing, union, powerSet, infinity, foundation} ∪
    (⋃ k : ℕ, Set.range fun φ : {ψ : Language.graph.Formula (Fin k ⊕ Fin 1) //
      ∀ i : Fin k, Sum.inl i ∈ ψ.freeVarFinset} ↦ separation φ.val) ∪
    (⋃ k : ℕ, Set.range fun φ : {ψ : Language.graph.Formula (Fin k ⊕ Fin 2) //
      ∀ i : Fin k, Sum.inl i ∈ ψ.freeVarFinset} ↦ replacement φ.val)

namespace ZFAxiom

/- Membership facts for the six sentences and two schemata in `ZFTheory`. -/
lemma extensionality_mem : extensionality ∈ ZFTheory := by simp [ZFTheory]

lemma pairing_mem : pairing ∈ ZFTheory := by simp [ZFTheory]

lemma union_mem : union ∈ ZFTheory := by simp [ZFTheory]

lemma powerSet_mem : powerSet ∈ ZFTheory := by simp [ZFTheory]

lemma infinity_mem : infinity ∈ ZFTheory := by simp [ZFTheory]

lemma foundation_mem : foundation ∈ ZFTheory := by simp [ZFTheory]

lemma separation_mem {k : ℕ} (φ : Language.graph.Formula (Fin k ⊕ Fin 1))
    (hφ : ∀ i : Fin k, Sum.inl i ∈ φ.freeVarFinset) : separation φ ∈ ZFTheory :=
  Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, ⟨⟨φ, hφ⟩, rfl⟩⟩))

lemma replacement_mem {k : ℕ} (φ : Language.graph.Formula (Fin k ⊕ Fin 2))
    (hφ : ∀ i : Fin k, Sum.inl i ∈ φ.freeVarFinset) : replacement φ ∈ ZFTheory :=
  Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, ⟨⟨φ, hφ⟩, rfl⟩⟩)

end ZFAxiom

variable {M : Type*} [Language.graph.Structure M]

private theorem realize_closeParameters {k : ℕ} (φ : Language.graph.Formula (Fin k)) :
    (M ⊨ closeParameters φ) ↔ ∀ w : Fin k → M, φ.Realize w := by
  simp only [Sentence.Realize, closeParameters, BoundedFormula.realize_alls,
    Formula.realize_relabel_sumInr]
  rfl

private theorem realize_placeVariables {k l n : ℕ} (φ : Language.graph.Formula (Fin k ⊕ Fin l))
    (slots : Fin l → Fin n) (w : Fin k → M) (xs : Fin n → M) :
    (placeVariables φ slots).Realize w xs ↔ φ.Realize (Sum.elim w (xs ∘ slots)) := by
  rw [placeVariables, BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
  apply iff_of_eq
  apply congrArg φ.Realize
  funext i
  cases i <;> simp

/-- **Semantic characterization of ZF.** An arbitrary structure of the single-binary-relation
 language is a model of `ZFTheory` exactly when its relation satisfies extensionality,
 pairing, union, power set, inductive-set existence, foundation, and every instance of
 separation and partial-function replacement whose formula has all its listed parameters
 occurring free. For each such formula, the conditions hold for every parameter assignment.
 `φ.Realize` evaluates the formula with the parameter assignment on the left summand and
 the distinguished variables on the right. -/
theorem model_zfTheory_iff : M ⊨ ZFTheory ↔
    (∀ x y : M, (∀ z : M, z ∈ₛ x ↔ z ∈ₛ y) → x = y) ∧
    (∀ x y : M, ∃ z : M, ∀ u : M, u ∈ₛ z ↔ u = x ∨ u = y) ∧
    (∀ x : M, ∃ z : M, ∀ u : M, u ∈ₛ z ↔ ∃ y : M, u ∈ₛ y ∧ y ∈ₛ x) ∧
    (∀ x : M, ∃ z : M, ∀ u : M, u ∈ₛ z ↔ ∀ v : M, v ∈ₛ u → v ∈ₛ x) ∧
    (∃ z : M, (∃ x : M, x ∈ₛ z ∧ ∀ y : M, ¬ y ∈ₛ x) ∧
      ∀ u : M, u ∈ₛ z → ∃ v : M, v ∈ₛ z ∧ ∀ w : M, w ∈ₛ v ↔ w ∈ₛ u ∨ w = u) ∧
    (∀ x : M, (∃ u : M, u ∈ₛ x) → ∃ u : M, u ∈ₛ x ∧ ∀ v : M, v ∈ₛ u → ¬ v ∈ₛ x) ∧
    (∀ (k : ℕ) (φ : Language.graph.Formula (Fin k ⊕ Fin 1)),
      (∀ i : Fin k, Sum.inl i ∈ φ.freeVarFinset) → ∀ (w : Fin k → M) (x : M),
        ∃ z : M, ∀ u : M, u ∈ₛ z ↔ u ∈ₛ x ∧ φ.Realize (Sum.elim w ![u])) ∧
    (∀ (k : ℕ) (φ : Language.graph.Formula (Fin k ⊕ Fin 2)),
      (∀ i : Fin k, Sum.inl i ∈ φ.freeVarFinset) → ∀ w : Fin k → M,
        (∀ u v v' : M,
          φ.Realize (Sum.elim w ![u, v]) →
            φ.Realize (Sum.elim w ![u, v']) → v = v') →
        ∀ x : M, ∃ y : M, ∀ v : M, v ∈ₛ y ↔
          ∃ u : M, u ∈ₛ x ∧ φ.Realize (Sum.elim w ![u, v])) := by
  simp only [Theory.model_iff, ZFTheory, Set.forall_mem_union, Set.forall_mem_insert,
    Set.forall_mem_singleton, Set.forall_mem_iUnion, Set.forall_mem_range,
    Subtype.forall, and_assoc]
  simp only [separation, replacement, realize_closeParameters]
  simp only [extensionality, pairing, union, powerSet, infinity, foundation,
    Sentence.Realize, ← Formula.boundedFormula_realize_eq_realize _ _ ![],
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, realize_placeVariables, and_imp]
  simp only [Matrix.vecCons, Fin.comp_cons, Subsingleton.elim (_ ∘ (![] : Fin 0 → _)) (![])]
  rfl

end Cslib.Logic.FOL
