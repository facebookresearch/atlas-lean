/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.CompletenessUncountable
public import Mathlib.ModelTheory.Complexity

@[expose] public section

set_option autoImplicit false

universe u v w

namespace Cslib.Logic.ArbitraryQuantifierWitnessingWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

/-- A bounded alternating prefix, with one free input and `n` preceding bound variables.
Each round adds an existential choice followed by a universal choice. -/
inductive Alternation (L : Language.{u, v}) : ℕ → Type (max u v)
  | matrix {n : ℕ} (φ : L.BoundedFormula Unit n) (hφ : φ.IsQF) : Alternation L n
  | round {n : ℕ} (t : L.Term (Unit ⊕ Fin n)) (s : L.Term (Unit ⊕ Fin (n + 1)))
      (rest : Alternation L (n + 1 + 1)) : Alternation L n

/-- Substitute two terms into the quantifier-free bounding predicate. -/
def boundFormula {L : Language.{u, v}} (le : L.Formula (Fin 2)) {n : ℕ}
    (a b : L.Term (Unit ⊕ Fin n)) : L.BoundedFormula Unit n :=
  BoundedFormula.relabel (id : Unit ⊕ Fin n → Unit ⊕ Fin n)
    (le.subst (Fin.cases a fun _ => b))

/-- The formula `∃ y ≤ t, ∀ x ≤ s, ...`, retaining the scope of all earlier choices. -/
def Alternation.toFormula {L : Language.{u, v}} (le : L.Formula (Fin 2)) :
    {n : ℕ} → Alternation L n → L.BoundedFormula Unit n
  | _, .matrix φ _ => φ
  | n, .round t s rest =>
      ((boundFormula le (.var (.inr (Fin.last n)))
        (t.relabel (Sum.map id Fin.castSucc))) ⊓
        ((boundFormula le (.var (.inr (Fin.last (n + 1))))
          (s.relabel (Sum.map id Fin.castSucc))).imp (rest.toFormula le)).all).ex

/-- Universal closure of the single free input. -/
def Alternation.toSentence {L : Language.{u, v}} (le : L.Formula (Fin 2))
    (φ : Alternation L 0) : L.Sentence :=
  (BoundedFormula.relabel (fun _ : Unit => (Sum.inr (0 : Fin 1) : Empty ⊕ Fin 1))
    (φ.toFormula le)).all

/-- Theory-provable selection between two terms by any quantifier-free condition. -/
def ClosedUnderIfThenElse {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ p : L.Formula ℕ, p.IsQF → ∀ a b : L.Term ℕ, ∃ c : L.Term ℕ,
    Provable (Formula.relabel Empty.elim '' T)
      ((p.imp (c.equal a)) ⊓ (p.not.imp (c.equal b)))

/-- A finite term strategy. Parent `0` starts a new play; parent `j + 1` extends the play
at earlier move `j`. Move terms see the input and every earlier move of both players. -/
structure TermStrategy (L : Language.{u, v}) where
  length : ℕ
  parent : (i : Fin length) → Fin (i.val + 1)
  move : (i : Fin length) → L.Term (Unit ⊕ (Fin i.val ⊕ Fin i.val))

/-- The transcript at the parent chosen for a move. -/
def TermStrategy.parentPath {L : Language.{u, v}} (τ : TermStrategy L) {M : Type w}
    (paths : Fin (τ.length + 1) → List (M × M)) (i : Fin τ.length) : List (M × M) :=
  paths ⟨(τ.parent i).val, by have := (τ.parent i).isLt; omega⟩

/-- The input and all earlier choices available at a move. -/
def TermStrategy.historyAssignment {L : Language.{u, v}} (τ : TermStrategy L) {M : Type w}
    (input : M) (ys xs : Fin τ.length → M) (i : Fin τ.length) :
    Unit ⊕ (Fin i.val ⊕ Fin i.val) → M :=
  Sum.elim (fun _ => input) (Sum.elim
    (fun j => ys ⟨j.val, lt_trans j.isLt i.isLt⟩)
    (fun j => xs ⟨j.val, lt_trans j.isLt i.isLt⟩))

/-- An unrestricted opponent may use the entire earlier exploration history, the selected
transcript, and the truthifier's current choice. -/
def TermStrategy.Opponent {L : Language.{u, v}} (τ : TermStrategy L) (M : Type w) :=
  (i : Fin τ.length) → (Unit ⊕ (Fin i.val ⊕ Fin i.val) → M) → List (M × M) → M → M

/-- An execution follows both players' strategies and records the tree's transcripts. -/
def TermStrategy.IsExecution {L : Language.{u, v}} (τ : TermStrategy L) {M : Type w}
    [L.Structure M] (input : M) (reply : τ.Opponent M) (ys xs : Fin τ.length → M)
    (paths : Fin (τ.length + 1) → List (M × M)) : Prop :=
  paths 0 = [] ∧ ∀ i : Fin τ.length,
    ys i = (τ.move i).realize (τ.historyAssignment input ys xs i) ∧
    xs i = reply i (τ.historyAssignment input ys xs i) (τ.parentPath paths i) (ys i) ∧
    paths i.succ = τ.parentPath paths i ++ [(ys i, xs i)]

/-- Semantic interpretation of the bounding predicate. -/
def WithinBound {L : Language.{u, v}} (le : L.Formula (Fin 2)) {M : Type w}
    [L.Structure M] (a b : M) : Prop :=
  le.Realize (Fin.cases a fun _ => b)

/-- Legality of the next existential choice at a selected transcript. -/
def TruthifierLegal {L : Language.{u, v}} (le : L.Formula (Fin 2)) {M : Type w}
    [L.Structure M] (input : M) :
    {n : ℕ} → Alternation L n → (Fin n → M) → List (M × M) → M → Prop
  | _, .matrix _ _, _, _, _ => False
  | _, .round t _ _, values, [], y =>
      WithinBound le y (t.realize (Sum.elim (fun _ => input) values))
  | _, .round _ _ rest, values, (y, x) :: tail, a =>
      TruthifierLegal le input rest (Fin.snoc (Fin.snoc values y) x) tail a

/-- Legality of a falsifier reply at a selected transcript after the existential choice. -/
def FalsifierLegal {L : Language.{u, v}} (le : L.Formula (Fin 2)) {M : Type w}
    [L.Structure M] (input : M) :
    {n : ℕ} → Alternation L n → (Fin n → M) → List (M × M) → M → M → Prop
  | _, .matrix _ _, _, _, _, _ => False
  | _, .round _ s _, values, [], y, x =>
      WithinBound le x (s.realize (Sum.elim (fun _ => input) (Fin.snoc values y)))
  | _, .round _ _ rest, values, (y, x) :: tail, a, b =>
      FalsifierLegal le input rest (Fin.snoc (Fin.snoc values y) x) tail a b

/-- Winning requires exactly a complete legal transcript whose quantifier-free matrix holds. -/
def WinningTranscript {L : Language.{u, v}} (le : L.Formula (Fin 2)) {M : Type w}
    [L.Structure M] (input : M) :
    {n : ℕ} → Alternation L n → (Fin n → M) → List (M × M) → Prop
  | _, .matrix p _, values, [] => p.Realize (fun _ => input) values
  | _, .matrix _ _, _, _ :: _ => False
  | _, .round _ _ _, _, [] => False
  | _, .round t s rest, values, (y, x) :: tail =>
      WithinBound le y (t.realize (Sum.elim (fun _ => input) values)) ∧
      WithinBound le x (s.realize (Sum.elim (fun _ => input) (Fin.snoc values y))) ∧
      WinningTranscript le input rest (Fin.snoc (Fin.snoc values y) x) tail

/-- A strategy makes legal moves and wins on every board against every legal opponent,
including opponents not computable by terms. -/
def TermStrategy.IsUniversalWinning {L : Language.{u, v}} (τ : TermStrategy L)
    (T : L.Theory) (le : L.Formula (Fin 2)) (φ : Alternation L 0) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T →
    ∀ (input : M) (reply : τ.Opponent M),
    (∀ i history path y, TruthifierLegal le input φ finZeroElim path y →
      FalsifierLegal le input φ finZeroElim path y (reply i history path y)) →
    ∀ (ys xs : Fin τ.length → M) (paths : Fin (τ.length + 1) → List (M × M)),
    τ.IsExecution input reply ys xs paths →
      (∀ i : Fin τ.length,
        TruthifierLegal le input φ finZeroElim (τ.parentPath paths i) (ys i)) ∧
      ∃ node : Fin (τ.length + 1), WinningTranscript le input φ finZeroElim (paths node)

/-- **Game-theoretic witnessing for arbitrarily many bounded quantifier alternations.**
A universal theory closed under if-then-else proves the universal closure of a bounded
alternating sentence exactly when its truthifier has a universal winning term strategy in
the tree exploration game. The strategy's finite length is chosen before the model, input,
or falsifier; this is the constant-length (`O(1)`) requirement.

The usual arithmetic bounding relation is represented by the quantifier-free predicate `le`.
The hypothesis `hzero` makes explicit the arithmetic default-move property `0 ≤ b` for every
bound, so legal bounded choices are always available. Each successive bound can depend on
all preceding choices, and the matrix is quantifier-free by `Alternation.matrix`.

Source: Jiatu Li and Igor C. Oliveira, *Unprovability of Strong Complexity Lower Bounds in
Bounded Arithmetic*, STOC 2023, DOI 10.1145/3564246.3585144, arXiv:2305.15235v1,
Theorems 1.6 and 3.1, Section 1.2 and Appendix B.1. -/
theorem_wanted game_theoretic_witnessing {L : Language.{u, v}} (T : L.Theory)
    (hT : T.IsUniversal) (le : L.Formula (Fin 2)) (hle : le.IsQF)
    (zero : L.Term Empty)
    (hzero : ∀ b : L.Term ℕ,
      Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' T)
        (le.subst (Fin.cases (zero.relabel Empty.elim) fun _ => b)))
    (hite : ClosedUnderIfThenElse T) (φ : Alternation L 0) :
    Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' T)
      (Formula.relabel (Empty.elim : Empty → ℕ) (φ.toSentence le)) ↔
      ∃ τ : TermStrategy L, τ.IsUniversalWinning T le φ

end Cslib.Logic.ArbitraryQuantifierWitnessingWanted
