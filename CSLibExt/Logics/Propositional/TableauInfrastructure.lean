/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.NaturalDeduction.Semantics
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation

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

/-- **Boolean evaluation of parsed formulas.** Evaluate the translation in the existing truth-table
semantics, assigning `false` to the fresh falsum atom and `v a` to each translated atom `some a`. -/
def Formula.evalBool (v : Atom → Bool) (F : Formula Atom) : Bool :=
  F.toProposition.evalBool (fun a ↦ a.elim false v)

/-- **Truth tables of parsed formulas.** An atom takes its valuation, truth and falsum give
`true` and `false`, and negation, conjunction, disjunction and implication have their Boolean
truth tables. -/
theorem Formula.evalBool_eq (v : Atom → Bool) (F : Formula Atom) :
    F.evalBool v = match F with
      | .atom a => v a
      | .top => true
      | .bot => false
      | .neg G => !G.evalBool v
      | .and G H => G.evalBool v && H.evalBool v
      | .or G H => G.evalBool v || H.evalBool v
      | .imp G H => !G.evalBool v || H.evalBool v := by
  cases F <;> simp [Formula.evalBool, Formula.toProposition, LegacyPL.Proposition.evalBool]

/-- **Truth value of an atom.** The atom takes its value from the valuation. -/
@[simp] theorem Formula.evalBool_atom (v : Atom → Bool) (a : Atom) :
    (Formula.atom a).evalBool v = v a := by rw [evalBool_eq]

/-- **Truth value of truth.** The formula $\top$ evaluates to `true`. -/
@[simp] theorem Formula.evalBool_top (v : Atom → Bool) :
    (Formula.top : Formula Atom).evalBool v = true := by rw [evalBool_eq]

/-- **Truth value of falsum.** The formula $\bot$ evaluates to `false`. -/
@[simp] theorem Formula.evalBool_bot (v : Atom → Bool) :
    (Formula.bot : Formula Atom).evalBool v = false := by rw [evalBool_eq]

/-- **Truth value of negation.** Negation complements the Boolean value of its operand. -/
@[simp] theorem Formula.evalBool_neg (v : Atom → Bool) (F : Formula Atom) :
    F.neg.evalBool v = !F.evalBool v := by rw [evalBool_eq]

/-- **Truth value of conjunction.** A conjunction evaluates to `true` exactly when both
conjuncts do. -/
@[simp] theorem Formula.evalBool_and (v : Atom → Bool) (F G : Formula Atom) :
    (F.and G).evalBool v = (F.evalBool v && G.evalBool v) := by rw [evalBool_eq]

/-- **Truth value of disjunction.** A disjunction evaluates to `true` exactly when at least one
disjunct does. -/
@[simp] theorem Formula.evalBool_or (v : Atom → Bool) (F G : Formula Atom) :
    (F.or G).evalBool v = (F.evalBool v || G.evalBool v) := by rw [evalBool_eq]

/-- **Truth value of implication.** An implication evaluates to `true` exactly when its
antecedent evaluates to `false` or its consequent to `true`. -/
@[simp] theorem Formula.evalBool_imp (v : Atom → Bool) (F G : Formula Atom) :
    (F.imp G).evalBool v = (!F.evalBool v || G.evalBool v) := by rw [evalBool_eq]

/-- **Conclusions of a tableau expansion.** The constructors store the formulas to append as
one child (unary), as two nodes in succession (alpha), or as two siblings (beta). The type
specifies conclusions, not which premises are allowed to select them. -/
inductive Rule (Atom : Type*) where
  /-- **Unary conclusion.** Append one formula. The classical `propositionalTableau` uses this
  shape for negation elimination. -/
  | unary (F : Formula Atom)
  /-- **Alpha conclusions.** Append the first formula and then the second. -/
  | alpha (F G : Formula Atom)
  /-- **Beta conclusions.** Put the first formula on the `false` child and the second on the
  `true` child. -/
  | beta (F G : Formula Atom)

/-- **Addressed tableau data.** Two arbitrary sets of binary-address–formula pairs, used for
labels and expansion records. In a tree reached from `Tree.seed` by `Calculus.Step`, an
expansion record gives the address of a former leaf and a premise selected on its path. The
empty address is the implicit, unlabelled root of such a tree. -/
@[ext] structure Tree (Atom : Type*) where
  /-- **Formula labels.** Binary-address–formula pairs used as labels. The raw set need not
  assign a unique formula to an address. -/
  labels : Set (List Bool × Formula Atom)
  /-- **Expansion records.** Binary-address–formula pairs. In a tree reached from a seed by
  legal expansions, each records a leaf at the time of expansion and the premise selected on
  its path. -/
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

/-- **Graft rule conclusions.** Add the rule's conclusions below the given address and record
the supplied premise there. This operation does not check that the address is a leaf or that
the premise occurs on its path. -/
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

/-- **Initial chain.** Place list entry `i` at the address of `i + 1` false bits, with no
expansion records. The empty list gives only the implicit unlabelled root. -/
def Tree.seed (xs : List (Formula Atom)) : Tree Atom where
  labels := {q | ∃ i, q.1 = List.replicate (i + 1) false ∧ xs[i]? = some q.2}
  expansions := ∅

/-- **Labels of the initial chain.** The label at a nonempty address of `i + 1` false bits is
entry `i` of the list if that entry exists. No other address carries a label. -/
theorem Tree.mem_seed_labels (xs : List (Formula Atom)) (p : List Bool) (F : Formula Atom) :
    (p, F) ∈ (seed xs).labels ↔ ∃ i, p = List.replicate (i + 1) false ∧ xs[i]? = some F := Iff.rfl

/-- **No initial expansions.** The initial chain has no expansion records. -/
@[simp] theorem Tree.seed_expansions (xs : List (Formula Atom)) : (seed xs).expansions = ∅ := rfl

/-- **Union of tableau stages.** Take the unions of the label sets and of the expansion records
of a sequence of stages. This operation does not check that the sequence is legal. -/
def Tree.limit (stages : ℕ → Tree Atom) : Tree Atom where
  labels := ⋃ n, (stages n).labels
  expansions := ⋃ n, (stages n).expansions

/-- **Label in a limit.** A label is in the union of stages if and only if it is in some stage. -/
theorem Tree.mem_limit_labels (stages : ℕ → Tree Atom) (p : List Bool) (F : Formula Atom) :
    (p, F) ∈ (limit stages).labels ↔ ∃ n, (p, F) ∈ (stages n).labels := Set.mem_iUnion

/-- **Expansion in a limit.** An expansion record is in the union of stages if and only if it is
in some stage. -/
theorem Tree.mem_limit_expansions (stages : ℕ → Tree Atom) (p : List Bool) (F : Formula Atom) :
    (p, F) ∈ (limit stages).expansions ↔ ∃ n, (p, F) ∈ (stages n).expansions := Set.mem_iUnion

/-- **Branch of a tableau tree.** The set consists of all prefixes of a leaf address or all
finite prefixes of an infinite sequence of bits whose prefixes are nodes of the tree. -/
def Tree.IsBranch (path : Set (List Bool)) : Prop :=
  (∃ p, T.IsLeaf p ∧ path = {q | q <+: p}) ∨
    ∃ b : ℕ → Bool, (∀ n, T.IsNode (List.ofFn fun i : Fin n ↦ b i)) ∧
      path = Set.range (fun n ↦ List.ofFn fun i : Fin n ↦ b i)

/-- **Branch criterion.** A branch consists of all prefixes of a leaf address or all finite
prefixes of an infinite sequence of bits whose prefixes are nodes of the tree. -/
theorem Tree.isBranch_iff (path : Set (List Bool)) : T.IsBranch path ↔
    (∃ p, T.IsLeaf p ∧ path = {q | q <+: p}) ∨
      ∃ b : ℕ → Bool, (∀ n, T.IsNode (List.ofFn fun i : Fin n ↦ b i)) ∧
        path = Set.range (fun n ↦ List.ofFn fun i : Fin n ↦ b i) := Iff.rfl

/-- **Closure on a path.** The path contains $\bot$, or it contains a formula $F$ and its
syntactic negation $\neg F$. The path need not be a whole branch for this predicate. -/
def Tree.BranchClosed (path : Set (List Bool)) : Prop :=
  T.HasOn path .bot ∨ ∃ F, T.HasOn path F ∧ T.HasOn path (.neg F)

/-- **Branch closure criterion.** Closure is witnessed by falsum or by a formula and its
syntactic negation on the path. -/
theorem Tree.branchClosed_iff (path : Set (List Bool)) : T.BranchClosed path ↔
    T.HasOn path .bot ∨ ∃ F, T.HasOn path F ∧ T.HasOn path (.neg F) := Iff.rfl

/-- **Openness on a path.** The path is not closed. The path need not be a whole branch for
this predicate. -/
def Tree.BranchOpen (path : Set (List Bool)) : Prop := ¬ T.BranchClosed path

/-- **Branch openness criterion.** A path is open exactly when it is not closed. -/
theorem Tree.branchOpen_iff (path : Set (List Bool)) : T.BranchOpen path ↔ ¬ T.BranchClosed path :=
  Iff.rfl

/-- **Closed tableau.** Every full branch of the tree is closed. -/
def Tree.Closed : Prop := ∀ path, T.IsBranch path → T.BranchClosed path

/-- **Tableau closure criterion.** Every full branch must be closed. -/
theorem Tree.closed_iff : T.Closed ↔ ∀ path, T.IsBranch path → T.BranchClosed path := Iff.rfl

/-- **Strict tableau.** On any full branch, an expansion premise is recorded at at most one
address. -/
def Tree.Strict : Prop :=
  ∀ path, T.IsBranch path → ∀ F p q, p ∈ path → q ∈ path →
    (p, F) ∈ T.expansions → (q, F) ∈ T.expansions → p = q

/-- **Tableau strictness criterion.** For a branch and a premise, two records of expanding the
premise at addresses on that branch must have the same address. -/
theorem Tree.strict_iff : T.Strict ↔
    ∀ path, T.IsBranch path → ∀ F p q, p ∈ path → q ∈ path →
      (p, F) ∈ T.expansions → (q, F) ∈ T.expansions → p = q := Iff.rfl

/-- **Rule table of a propositional tableau calculus.** Each premise is assigned its expansion
rule or no rule. Legal steps, tableau judgments and maximality are derived from this table;
closure and strictness use only the tree data. -/
structure Calculus (Atom : Type*) where
  /-- **Rule classification.** Select a rule and its conclusions, or no rule. -/
  rule : Formula Atom → Option (Rule Atom)

namespace Calculus

variable (C : Calculus Atom)

/-- **Legal tableau expansion.** Select a leaf and a premise on the path to it, and graft the
conclusions of that premise's rule onto the leaf, recording the expansion. -/
def Step (T U : Tree Atom) : Prop :=
  ∃ p F r, T.IsLeaf p ∧ T.HasOn {q | q <+: p} F ∧ C.rule F = some r ∧ U = T.graft p F r

/-- **One-step criterion.** A step is precisely the graft of the classified rule for a premise
on the path to the chosen leaf, keeping the old labels and records. -/
theorem step_iff (T U : Tree Atom) : C.Step T U ↔
    ∃ p F r, T.IsLeaf p ∧ T.HasOn {q | q <+: p} F ∧ C.rule F = some r ∧ U = T.graft p F r := Iff.rfl

/-- **Finite tableau for an input set.** Start from a chain enumerating the set without
repetitions and take finitely many, possibly zero, legal expansion steps. -/
def IsTableau (Γ : Set (Formula Atom)) (T : Tree Atom) : Prop :=
  ∃ xs, xs.Nodup ∧ (∀ F, F ∈ Γ ↔ F ∈ xs) ∧ Relation.ReflTransGen C.Step (Tree.seed xs) T

/-- **Finite tableau criterion.** A tableau for a set is reached by the reflexive transitive
closure of expansion steps from a duplicate-free list enumerating that set. -/
theorem isTableau_iff (Γ : Set (Formula Atom)) (T : Tree Atom) : C.IsTableau Γ T ↔
    ∃ xs, xs.Nodup ∧ (∀ F, F ∈ Γ ↔ F ∈ xs) ∧ Relation.ReflTransGen C.Step (Tree.seed xs) T :=
  Iff.rfl

/-- **Limit tableau for an input set.** A union of stages starting with a finite tableau for
the set, with one legal expansion step at every successor. -/
def IsLimit (Γ : Set (Formula Atom)) (T : Tree Atom) : Prop :=
  ∃ stages : ℕ → Tree Atom, C.IsTableau Γ (stages 0) ∧
    (∀ n, C.Step (stages n) (stages (n + 1))) ∧ T = Tree.limit stages

/-- **Limit tableau criterion.** The stages start at a finite tableau for the set, every successor
is one legal step, and the given tree is their union. -/
theorem isLimit_iff (Γ : Set (Formula Atom)) (T : Tree Atom) : C.IsLimit Γ T ↔
    ∃ stages : ℕ → Tree Atom, C.IsTableau Γ (stages 0) ∧
      (∀ n, C.Step (stages n) (stages (n + 1))) ∧ T = Tree.limit stages := Iff.rfl

/-- **Tableau proof of a formula.** A closed finite tableau for the singleton containing the
syntactic negation of the formula. -/
def IsProof (F : Formula Atom) (T : Tree Atom) : Prop := C.IsTableau {Formula.neg F} T ∧ T.Closed

/-- **Tableau proof criterion.** The tree is a finite tableau for the singleton containing the
negated goal, and all its branches are closed. -/
theorem isProof_iff (F : Formula Atom) (T : Tree Atom) :
    C.IsProof F T ↔ C.IsTableau {Formula.neg F} T ∧ T.Closed := Iff.rfl

/-- **Maximality on a path.** Each formula on the path that has a rule has an expansion record
on the path. The path need not be a whole branch for this predicate. -/
def BranchMaximal (T : Tree Atom) (path : Set (List Bool)) : Prop :=
  ∀ F r, T.HasOn path F → C.rule F = some r → ∃ p ∈ path, (p, F) ∈ T.expansions

/-- **Branch maximality criterion.** Each rule premise on the path has an expansion record at
some address on the path. -/
theorem branchMaximal_iff (T : Tree Atom) (path : Set (List Bool)) : C.BranchMaximal T path ↔
    ∀ F r, T.HasOn path F → C.rule F = some r → ∃ p ∈ path, (p, F) ∈ T.expansions := Iff.rfl

/-- **Maximal tableau.** Every full branch is closed or maximal for this rule table. -/
def Maximal (T : Tree Atom) : Prop :=
  ∀ path, T.IsBranch path → T.BranchClosed path ∨ C.BranchMaximal T path

/-- **Tableau maximality criterion.** Each branch is closed or maximal for this rule table. -/
theorem maximal_iff (T : Tree Atom) :
    C.Maximal T ↔ ∀ path, T.IsBranch path → T.BranchClosed path ∨ C.BranchMaximal T path := Iff.rfl

end Calculus

end Cslib.Logic.PL.Tableau
