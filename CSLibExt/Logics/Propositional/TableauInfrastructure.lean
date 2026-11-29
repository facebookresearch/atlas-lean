/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.NaturalDeduction.Semantics

/-!
# Propositional tableau syntax and trees

Tableau rules inspect the written connectives. In particular, writing $F \to \bot$ is not the
same syntactic operation as writing $\neg F$. The formula type retains these distinctions, and
its translation to `LegacyPL.Proposition` lets the calculus use the existing truth tables.

A tree is recorded by formula labels and expansion records at binary addresses. The empty
address is an unlabelled root, and a single child always uses `false`. The two addresses of
siblings distinguish occurrences even if they carry the same formula. The raw data type does
not impose a tree invariant; the initial tree and legal expansions determine the tableau trees.

## References

- Uwe Waldmann, *Automated Reasoning I*, Max Planck Institute for Informatics, winter term
  2019/2020, §3.18, pp. 95–96, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

@[expose] public section

namespace Cslib.Logic.PL.Tableau

variable {Atom : Type*}

/-- **Parsed tableau formulas.** Formulas over `Atom` have primitive truth, falsum, negation,
conjunction, disjunction and implication. Biconditional is not a constructor. -/
inductive Formula (Atom : Type*) where
  /-- **Atom.** A propositional variable. -/
  | atom (a : Atom)
  /-- **Truth.** The formula $\top$. -/
  | top
  /-- **Falsum.** The formula $\bot$. -/
  | bot
  /-- **Negation.** The primitive formula $\neg F$. -/
  | neg (F : Formula Atom)
  /-- **Conjunction.** The formula $F \wedge G$. -/
  | and (F G : Formula Atom)
  /-- **Disjunction.** The formula $F \vee G$. -/
  | or (F G : Formula Atom)
  /-- **Implication.** The primitive formula $F \to G$. -/
  | imp (F G : Formula Atom)
  deriving DecidableEq

/-- **Translation to the truth-table language.** Replace each atom $a$ by `some a`, falsum
by the fresh atom `none`, negation by implication to that atom, and truth by the implication
from that atom to itself. Preserve conjunction, disjunction and implication. -/
def Formula.toProposition : Formula Atom → LegacyPL.Proposition (Option Atom)
  | .atom a => .atom (some a)
  | .top => .imp (.atom none) (.atom none)
  | .bot => .atom none
  | .neg F => .imp F.toProposition (.atom none)
  | .and F G => .and F.toProposition G.toProposition
  | .or F G => .or F.toProposition G.toProposition
  | .imp F G => .imp F.toProposition G.toProposition

/-- **Conclusions of a tableau expansion.** A negation elimination appends one formula, an
alpha rule appends two formulas in succession, and a beta rule appends one on each child. -/
inductive Rule (Atom : Type*) where
  /-- **Negation elimination.** Append the single conclusion. -/
  | unary (F : Formula Atom)
  /-- **Alpha conclusions.** Append the first formula and then the second. -/
  | alpha (F G : Formula Atom)
  /-- **Beta conclusions.** Put the first formula on the `false` child and the second on the
  `true` child. -/
  | beta (F G : Formula Atom)

/-- **Addressed tableau data.** The labels record pairs of an address and a formula occurring
there. The expansion records pair the address of an expanded leaf with the premise used there.
The empty address is the implicit, unlabelled root in trees constructed by the calculus. -/
@[ext] structure Tree (Atom : Type*) where
  /-- **Formula labels.** Pairs of a binary address and the formula at that address. -/
  labels : Set (List Bool × Formula Atom)
  /-- **Expansion records.** Pairs of the address of a leaf at the time of expansion and the
  formula selected on the path to that leaf. -/
  expansions : Set (List Bool × Formula Atom)

variable (T : Tree Atom)

/-- **Tree node.** The root `[]` exists implicitly. Another address exists if it carries a
formula label. -/
def Tree.IsNode (p : List Bool) : Prop := p = [] ∨ ∃ F, (p, F) ∈ T.labels

/-- **Tree leaf.** The address is a node, and neither of its two possible children is a node. -/
def Tree.IsLeaf (p : List Bool) : Prop :=
  T.IsNode p ∧ ¬ T.IsNode (p ++ [false]) ∧ ¬ T.IsNode (p ++ [true])

/-- **Formulas on a path.** A formula is on a path if it labels an address belonging to the
path. The path need not be a full branch for this predicate. -/
def Tree.HasOn (path : Set (List Bool)) (F : Formula Atom) : Prop :=
  ∃ p ∈ path, (p, F) ∈ T.labels

/-- **Extend a leaf with one rule.** Add the rule's conclusions at the appropriate addresses
and record the premise at the expansion site. This operation does not check that the site is a
leaf or that the premise occurs on its path. -/
def Tree.graft (p : List Bool) (F : Formula Atom) (r : Rule Atom) : Tree Atom where
  labels := T.labels ∪ match r with
    | .unary G => {(p ++ [false], G)}
    | .alpha G H => {(p ++ [false], G), (p ++ [false, false], H)}
    | .beta G H => {(p ++ [false], G), (p ++ [true], H)}
  expansions := insert (p, F) T.expansions

/-- **Node criterion.** A binary address is present exactly when it is the root or carries a
formula. -/
theorem Tree.isNode_iff (p : List Bool) : T.IsNode p ↔ p = [] ∨ ∃ F, (p, F) ∈ T.labels :=
  Iff.rfl

/-- **Leaf criterion.** An address is a leaf exactly when present and both children are
absent. -/
theorem Tree.isLeaf_iff (p : List Bool) :
    T.IsLeaf p ↔ T.IsNode p ∧ ¬ T.IsNode (p ++ [false]) ∧ ¬ T.IsNode (p ++ [true]) := Iff.rfl

/-- **Formula occurrence criterion.** A formula occurs on the path exactly when one of its
addresses carries that label. -/
theorem Tree.hasOn_iff (path : Set (List Bool)) (F : Formula Atom) :
    T.HasOn path F ↔ ∃ p ∈ path, (p, F) ∈ T.labels := Iff.rfl

/-- **Labels after grafting.** Keep the old labels and add exactly the rule's conclusions at
the specified children or along the specified chain. -/
@[simp] theorem Tree.labels_graft (p : List Bool) (F : Formula Atom) (r : Rule Atom) :
    (T.graft p F r).labels = T.labels ∪ match r with
      | .unary G => {(p ++ [false], G)}
      | .alpha G H => {(p ++ [false], G), (p ++ [false, false], H)}
      | .beta G H => {(p ++ [false], G), (p ++ [true], H)} := rfl

/-- **Expansion records after grafting.** Keep all earlier records and add the selected premise
at the expansion site. -/
@[simp] theorem Tree.expansions_graft (p : List Bool) (F : Formula Atom) (r : Rule Atom) :
    (T.graft p F r).expansions = insert (p, F) T.expansions := rfl

/-- **Operations and predicates of a propositional tableau calculus.** The fields describe
valuation, rule selection, seeding and one-step expansion, finite and limit tableaux, and
branch and tableau predicates. The record type does not constrain these fields to a particular
choice of calculus. -/
structure Calculus (Atom : Type*) where
  /-- **Truth-table value.** Evaluate a formula under a Boolean valuation of the atoms. -/
  evalBool : (Atom → Bool) → Formula Atom → Bool
  /-- **Rule classification.** Select a rule and its conclusions, or no rule. -/
  rule : Formula Atom → Option (Rule Atom)
  /-- **Initial tree.** Make a tree from a list of formulas. -/
  seed : List (Formula Atom) → Tree Atom
  /-- **Expansion step.** One legal expansion between two trees. -/
  Step : Tree Atom → Tree Atom → Prop
  /-- **Finite tableau.** A tableau for the given input set. -/
  IsTableau : Set (Formula Atom) → Tree Atom → Prop
  /-- **Union of stages.** The candidate limit tree of a sequence of stages. -/
  limit : (ℕ → Tree Atom) → Tree Atom
  /-- **Limit tableau.** A tree obtained as the limit of a legal infinite sequence for an
  input set. -/
  IsLimit : Set (Formula Atom) → Tree Atom → Prop
  /-- **Branch.** The set of addresses of a full branch of the tree. -/
  IsBranch : Tree Atom → Set (List Bool) → Prop
  /-- **Closed branch.** The branch meets a closure condition. -/
  BranchClosed : Tree Atom → Set (List Bool) → Prop
  /-- **Open branch.** The branch does not meet a closure condition. -/
  BranchOpen : Tree Atom → Set (List Bool) → Prop
  /-- **Closed tableau.** All branches of the tree are closed. -/
  Closed : Tree Atom → Prop
  /-- **Tableau proof.** A tree serving as a proof of the given formula. -/
  IsProof : Formula Atom → Tree Atom → Prop
  /-- **Maximal branch.** Every applicable formula on the branch has been expanded there. -/
  BranchMaximal : Tree Atom → Set (List Bool) → Prop
  /-- **Maximal tableau.** Each branch is closed or maximal. -/
  Maximal : Tree Atom → Prop
  /-- **Strict tableau.** No branch has two expansions of the same formula. -/
  Strict : Tree Atom → Prop

end Cslib.Logic.PL.Tableau
