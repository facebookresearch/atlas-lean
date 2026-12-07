/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Set.BoolIndicator

/-!
# Monadic second-order logic of two successors

The domain is the full binary tree of finite binary words. Its two successor relations
append `false` and `true`, respectively. In the full monadic semantics, set quantifiers
range over all subsets of that domain. An assignment of `m` free set variables is
equivalent to labelling each node with an `m`-tuple of bits.

See M. O. Rabin, *Decidability of second-order theories and automata on infinite trees*,
Transactions of the American Mathematical Society 141 (1969), 1–35, and Wolfgang Thomas,
*Languages, Automata, and Logic*, Bericht 9607 (May 1996),
[§§2.1, 2.3 and 6.3](https://www.cs.cornell.edu/courses/cs6860/2019sp/Handouts/thomas.pdf).
The automata correspondence and decidability theorem are not formalized here.
-/

public section

namespace Cslib.Logic.S2S

/-- A node of the full binary tree is a finite binary word; the root is `[]`. -/
abbrev Node := List Bool

/-- `Successor b u v` means that `v` is obtained by appending `b` to `u`. -/
def Successor (b : Bool) (u v : Node) : Prop := v = u ++ [b]

/-- An edge in direction `b` has exactly the target `u ++ [b]`. -/
theorem successor_iff {b : Bool} {u v : Node} : Successor b u v ↔ v = u ++ [b] := by
  simp only [Successor]

/-- The relations for the two different directions cannot connect the same pair of nodes. -/
theorem Successor.direction_eq {a b : Bool} {u v : Node}
    (ha : Successor a u v) (hb : Successor b u v) : a = b := by
  have h := List.append_cancel_left ((successor_iff.mp ha).symm.trans (successor_iff.mp hb))
  exact List.cons.inj h |>.1

/-- An assignment to `m` set variables chooses one subset of the binary tree per slot. -/
abbrev SetAssignment (m : ℕ) := Fin m → Set Node

/-- An `m`-bit-labelled full binary tree assigns one bit per slot at every node. -/
abbrev Labeling (m : ℕ) := Node → Fin m → Bool

/-- Label a node by its membership bits in the assigned subsets. -/
noncomputable def toLabels {m : ℕ} (A : SetAssignment m) : Labeling m :=
  fun u i => (A i).boolIndicator u

/-- Read a labelled tree as the set assignment whose `i`th set is the `i`th true-bit fiber. -/
def ofLabels {m : ℕ} (label : Labeling m) : SetAssignment m :=
  fun i => {u | label u i = true}

/-- The bit at node `u` and slot `i` is true exactly when the `i`th set contains `u`. -/
theorem toLabels_eq_true {m : ℕ} {A : SetAssignment m} {u : Node} {i : Fin m} :
    toLabels A u i = true ↔ u ∈ A i :=
  ((A i).mem_iff_boolIndicator u).symm

/-- Membership in a decoded set reads exactly the corresponding bit of the label. -/
theorem mem_ofLabels {m : ℕ} {label : Labeling m} {u : Node} {i : Fin m} :
    u ∈ ofLabels label i ↔ label u i = true := by
  simp only [ofLabels, Set.mem_ofPred_eq]

/-- Set assignments and full binary trees with one bit per slot encode each other bijectively. -/
@[expose] noncomputable def assignmentEquivLabeling (m : ℕ) : SetAssignment m ≃ Labeling m where
  toFun := toLabels
  invFun := ofLabels
  left_inv A := by
    funext i
    exact Set.ext fun u => mem_ofLabels.trans toLabels_eq_true
  right_inv label := by
    funext u i
    classical
    cases h : label u i <;> simp [toLabels, ofLabels, Set.boolIndicator, h]

/-- The forward map of the equivalence records membership bits. -/
@[simp] theorem assignmentEquivLabeling_apply {m : ℕ} (A : SetAssignment m) :
    assignmentEquivLabeling m A = toLabels A := rfl

/-- The inverse map of the equivalence recovers the true-bit fibers. -/
@[simp] theorem assignmentEquivLabeling_symm_apply {m : ℕ} (label : Labeling m) :
    (assignmentEquivLabeling m).symm label = ofLabels label := rfl

/-- An S2S formula with `n` available node variables and `m` available set variables.
Atoms assert equality, a successor edge, or membership. Negation, conjunction and falsity
form the Boolean part, and both sorts have universal and existential quantifiers. -/
inductive Formula : ℕ → ℕ → Type where
  /-- Equality of two node variables. -/
  | eq {n m : ℕ} : Fin n → Fin n → Formula n m
  /-- `succ b i j` says that the node of `j` is obtained by appending `b` to the node of `i`,
  with `false` for `S₀` and `true` for `S₁`. -/
  | succ {n m : ℕ} : Bool → Fin n → Fin n → Formula n m
  /-- Membership of a node variable in a set variable. -/
  | mem {n m : ℕ} : Fin n → Fin m → Formula n m
  /-- Falsity. -/
  | bot {n m : ℕ} : Formula n m
  /-- Boolean negation. -/
  | neg {n m : ℕ} : Formula n m → Formula n m
  /-- Boolean conjunction. -/
  | conj {n m : ℕ} : Formula n m → Formula n m → Formula n m
  /-- Universal quantification over nodes, binding node slot zero. -/
  | allNode {n m : ℕ} : Formula (n + 1) m → Formula n m
  /-- Existential quantification over nodes, binding node slot zero. -/
  | exNode {n m : ℕ} : Formula (n + 1) m → Formula n m
  /-- Universal quantification over arbitrary node sets, binding set slot zero. -/
  | allSet {n m : ℕ} : Formula n (m + 1) → Formula n m
  /-- Existential quantification over arbitrary node sets, binding set slot zero. -/
  | exSet {n m : ℕ} : Formula n (m + 1) → Formula n m

/-- Truth of an S2S formula under separate node and set assignments in the full tree.
A binder extends only its own assignment, putting the newly bound value in slot zero. -/
def Formula.Realize {n m : ℕ} : Formula n m → (Fin n → Node) → SetAssignment m → Prop
  | .eq i j, x, _ => x i = x j
  | .succ b i j, x, _ => Successor b (x i) (x j)
  | .mem i j, x, A => x i ∈ A j
  | .bot, _, _ => False
  | .neg p, x, A => ¬p.Realize x A
  | .conj p q, x, A => p.Realize x A ∧ q.Realize x A
  | .allNode p, x, A => ∀ u : Node, p.Realize (Fin.cons u x) A
  | .exNode p, x, A => ∃ u : Node, p.Realize (Fin.cons u x) A
  | .allSet p, x, A => ∀ U : Set Node, p.Realize x (Fin.cons U A)
  | .exSet p, x, A => ∃ U : Set Node, p.Realize x (Fin.cons U A)

namespace Formula

variable {n m : ℕ} {x : Fin n → Node} {A : SetAssignment m}

/-- An equality atom is true exactly when the two selected nodes agree. -/
@[simp] theorem realize_eq {i j : Fin n} : (eq i j).Realize x A ↔ x i = x j := by
  simp only [Realize]

/-- The `b`-successor atom from variable `i` to variable `j` holds when `x j = x i ++ [b]`.
The bit `false` selects `S₀`, and `true` selects `S₁`. -/
@[simp] theorem realize_succ {b : Bool} {i j : Fin n} :
    (succ b i j).Realize x A ↔ Successor b (x i) (x j) := by
  simp only [Realize]

/-- A membership atom uses the selected node and the selected set. -/
@[simp] theorem realize_mem {i : Fin n} {j : Fin m} :
    (mem i j).Realize x A ↔ x i ∈ A j := by
  simp only [Realize]

/-- Falsity is false under every assignment. -/
@[simp] theorem realize_bot : (bot : Formula n m).Realize x A ↔ False := by
  simp only [Realize]

/-- Satisfaction of negation is failure of satisfaction of its argument. -/
@[simp] theorem realize_neg {p : Formula n m} : (neg p).Realize x A ↔ ¬p.Realize x A := by
  simp only [Realize]

/-- Satisfaction of conjunction requires both subformulas to be true. -/
@[simp] theorem realize_conj {p q : Formula n m} :
    (conj p q).Realize x A ↔ p.Realize x A ∧ q.Realize x A := by
  simp only [Realize]

/-- Universal node quantification ranges over all nodes of the full tree. -/
@[simp] theorem realize_allNode {p : Formula (n + 1) m} :
    (allNode p).Realize x A ↔ ∀ u, p.Realize (Fin.cons u x) A := by
  simp only [Realize]

/-- Existential node quantification extends the node assignment by a witnessing node. -/
@[simp] theorem realize_exNode {p : Formula (n + 1) m} :
    (exNode p).Realize x A ↔ ∃ u, p.Realize (Fin.cons u x) A := by
  simp only [Realize]

/-- Universal set quantification ranges over every subset, including infinite ones. -/
@[simp] theorem realize_allSet {p : Formula n (m + 1)} :
    (allSet p).Realize x A ↔ ∀ U, p.Realize x (Fin.cons U A) := by
  simp only [Realize]

/-- Existential set quantification extends the set assignment by an arbitrary witnessing subset. -/
@[simp] theorem realize_exSet {p : Formula n (m + 1)} :
    (exSet p).Realize x A ↔ ∃ U, p.Realize x (Fin.cons U A) := by
  simp only [Realize]

/-- The labelled-tree language of a formula with only set variables free. -/
def treeLanguage (p : Formula 0 m) : Set (Labeling m) :=
  {label | p.Realize Fin.elim0 (ofLabels label)}

/-- A labelled tree belongs to the language exactly when its decoded assignment satisfies `p`. -/
theorem mem_treeLanguage {p : Formula 0 m} {label : Labeling m} :
    label ∈ p.treeLanguage ↔ p.Realize Fin.elim0 (ofLabels label) := by
  simp only [treeLanguage, Set.mem_ofPred_eq]

/-- Encoding a set assignment as a labelled tree preserves truth of every formula with only
set variables free. -/
theorem toLabels_mem_treeLanguage {p : Formula 0 m} {A : SetAssignment m} :
    toLabels A ∈ p.treeLanguage ↔ p.Realize Fin.elim0 A := by
  have h : ofLabels (toLabels A) = A := (assignmentEquivLabeling m).left_inv A
  rw [mem_treeLanguage, h]

end Formula

/-- An S2S sentence has no free node or set variables. -/
abbrev Sentence := Formula 0 0

/-- The theory S2S is the set of sentences true in the full binary tree. -/
def theory : Set Sentence := {p | p.Realize Fin.elim0 Fin.elim0}

/-- Theory membership is truth at the empty pair of assignments. -/
theorem mem_theory {p : Sentence} : p ∈ theory ↔ p.Realize Fin.elim0 Fin.elim0 := by
  simp only [theory, Set.mem_ofPred_eq]

end Cslib.Logic.S2S
