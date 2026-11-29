/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.TableauInfrastructure
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation

/-!
# Propositional semantic tableaux

`propositionalTableau` gives the rule table, finite tableaux, limits of infinite expansions,
and the branch predicates of the classical propositional calculus. Binary addresses implement
branching rather than a mathematical ordering of siblings. Expansion records distinguish a rule
actually applied to a formula from a conclusion already present on the branch.

## References

- Uwe Waldmann, *Automated Reasoning I*, Max Planck Institute for Informatics, winter term
  2019/2020, §3.18, pp. 95–96, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

public section

namespace Cslib.Logic.PL.Tableau

variable {Atom : Type*}

private def classify : Formula Atom → Option (Rule Atom)
  | .neg (.neg F) => some (.unary F)
  | .neg .top => some (.unary .bot)
  | .neg .bot => some (.unary .top)
  | .and F G => some (.alpha F G)
  | .neg (.or F G) => some (.alpha (.neg F) (.neg G))
  | .neg (.imp F G) => some (.alpha F (.neg G))
  | .neg (.and F G) => some (.beta (.neg F) (.neg G))
  | .or F G => some (.beta F G)
  | .imp F G => some (.beta (.neg F) G)
  | _ => none

private def initial (xs : List (Formula Atom)) : Tree Atom where
  labels := {q | ∃ i, q.1 = List.replicate (i + 1) false ∧ xs[i]? = some q.2}
  expansions := ∅

private def step (T U : Tree Atom) : Prop :=
  ∃ p F r, T.IsLeaf p ∧ T.HasOn {q | q <+: p} F ∧ classify F = some r ∧
    U = T.graft p F r

private def isTableau (Γ : Set (Formula Atom)) (T : Tree Atom) : Prop :=
  ∃ xs, xs.Nodup ∧ (∀ F, F ∈ Γ ↔ F ∈ xs) ∧ Relation.ReflTransGen step (initial xs) T

private def unionStages (stages : ℕ → Tree Atom) : Tree Atom where
  labels := ⋃ n, (stages n).labels
  expansions := ⋃ n, (stages n).expansions

private def isBranch (T : Tree Atom) (path : Set (List Bool)) : Prop :=
  (∃ p, T.IsLeaf p ∧ path = {q | q <+: p}) ∨
    ∃ b : ℕ → Bool, (∀ n, T.IsNode (List.ofFn fun i : Fin n ↦ b i)) ∧
      path = Set.range (fun n ↦ List.ofFn fun i : Fin n ↦ b i)

private def branchClosed (T : Tree Atom) (path : Set (List Bool)) : Prop :=
  T.HasOn path .bot ∨ ∃ F, T.HasOn path F ∧ T.HasOn path (.neg F)

private def closed (T : Tree Atom) : Prop :=
  ∀ path, isBranch T path → branchClosed T path

private def branchMaximal (T : Tree Atom) (path : Set (List Bool)) : Prop :=
  ∀ F r, T.HasOn path F → classify F = some r → ∃ p ∈ path, (p, F) ∈ T.expansions

/-- **Propositional semantic tableau.** This calculus uses the parsed formulas over any atom type
and evaluates them by Boolean truth tables, with $\top$ true and $\bot$ false. There is no
biconditional constructor. Its rule table is:

| Premise | Rule | Conclusions in order |
| --- | --- | --- |
| $\neg\neg F$ | unary | $F$ |
| $\neg\top$ | unary | $\bot$ |
| $\neg\bot$ | unary | $\top$ |
| $F \wedge G$ | alpha | $F$, $G$ |
| $\neg(F \vee G)$ | alpha | $\neg F$, $\neg G$ |
| $\neg(F \to G)$ | alpha | $F$, $\neg G$ |
| $\neg(F \wedge G)$ | beta | $\neg F$, $\neg G$ |
| $F \vee G$ | beta | $F$, $G$ |
| $F \to G$ | beta | $\neg F$, $G$ |

No rule applies to a literal or to $\top$ or $\bot$. A step selects a leaf and a premise
on its root-to-leaf path, including the leaf itself. It appends a unary conclusion as one child,
alpha conclusions as a chain, or beta conclusions as siblings, and records the selected premise
at the old leaf. A finite tableau for a set starts with a chain listing its members in any order
without duplicates and takes finitely many (possibly zero) legal steps. For the empty set the
initial chain is just the unlabelled root. The limit of an infinite sequence starting at a finite
tableau and taking one legal step at each successor is the union of its labels and expansion
records.

A branch is the path to a leaf or all the finite prefixes of an infinite path from the root.
It is closed if it contains $\bot$ or both $F$ and $\neg F$ for some formula $F$, and open
otherwise. A tableau is closed if all its branches are closed. A proof of $F$ is a closed finite
tableau for $\{\neg F\}$. A branch is maximal if each expandable formula on it has an expansion
record there; a tableau is maximal if each branch is closed or maximal. A tableau is strict if
no branch has two expansion sites for the same formula.

Source: Uwe Waldmann, *Automated Reasoning I*, §3.18, pp. 95–96,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. -/
def propositionalTableau (Atom : Type*) : Calculus Atom where
  evalBool v F := F.toProposition.evalBool (fun a ↦ a.elim false v)
  rule := classify
  seed := initial
  Step := step
  IsTableau := isTableau
  limit := unionStages
  IsLimit Γ T := ∃ stages : ℕ → Tree Atom,
    isTableau Γ (stages 0) ∧ (∀ n, step (stages n) (stages (n + 1))) ∧ T = unionStages stages
  IsBranch := isBranch
  BranchClosed := branchClosed
  BranchOpen T path := ¬ branchClosed T path
  Closed := closed
  IsProof F T := isTableau {Formula.neg F} T ∧ closed T
  BranchMaximal := branchMaximal
  Maximal T := ∀ path, isBranch T path → branchClosed T path ∨ branchMaximal T path
  Strict T := ∀ path, isBranch T path → ∀ F p q, p ∈ path → q ∈ path →
    (p, F) ∈ T.expansions → (q, F) ∈ T.expansions → p = q

local notation "𝒯" => propositionalTableau Atom

/-! ### Public characterizations -/

/-- **Truth tables of parsed formulas.** An atom takes its valuation, truth and falsum give
`true` and `false`, and negation, conjunction, disjunction and implication have their Boolean
truth tables. -/
theorem evalBool_eq (v : Atom → Bool) (F : Formula Atom) :
    (𝒯).evalBool v F = match F with
      | .atom a => v a
      | .top => true
      | .bot => false
      | .neg G => !(𝒯).evalBool v G
      | .and G H => (𝒯).evalBool v G && (𝒯).evalBool v H
      | .or G H => (𝒯).evalBool v G || (𝒯).evalBool v H
      | .imp G H => !(𝒯).evalBool v G || (𝒯).evalBool v H := by
  cases F <;> simp [propositionalTableau, Formula.toProposition, LegacyPL.Proposition.evalBool]

/-- **Expansion rules and their premises.** The indicated unary, alpha or beta rule is selected
exactly for the corresponding syntactic premises and conclusion formulas. -/
theorem rule_some_iff (F : Formula Atom) (r : Rule Atom) : (𝒯).rule F = some r ↔
    match r with
    | .unary G => F = .neg (.neg G) ∨ (F = .neg .top ∧ G = .bot) ∨
        (F = .neg .bot ∧ G = .top)
    | .alpha G H => F = .and G H ∨ (∃ A B, F = .neg (.or A B) ∧ G = .neg A ∧ H = .neg B) ∨
        (∃ B, F = .neg (.imp G B) ∧ H = .neg B)
    | .beta G H => (∃ A B, F = .neg (.and A B) ∧ G = .neg A ∧ H = .neg B) ∨ F = .or G H ∨
        (∃ A, F = .imp A H ∧ G = .neg A) := by
  cases r <;> cases F with
  | neg F => cases F <;> simp [propositionalTableau, classify, eq_comm, and_comm]
  | _ => simp [propositionalTableau, classify, eq_comm, and_comm]

/-- **Formulas without an expansion.** A rule is absent exactly for atoms, negated atoms, truth
and falsum. -/
theorem rule_none_iff (F : Formula Atom) : (𝒯).rule F = none ↔
    (∃ a, F = .atom a ∨ F = .neg (.atom a)) ∨ F = .top ∨ F = .bot := by
  cases F with
  | neg F => cases F <;> simp [propositionalTableau, classify]
  | _ => simp [propositionalTableau, classify]

/-- **Labels of the initial chain.** The label at a nonempty address of `i + 1` false bits is
entry `i` of the list if that entry exists. No other address carries a label. -/
theorem mem_seed_labels (xs : List (Formula Atom)) (p : List Bool) (F : Formula Atom) :
    (p, F) ∈ ((𝒯).seed xs).labels ↔ ∃ i, p = List.replicate (i + 1) false ∧ xs[i]? = some F :=
  Iff.rfl

/-- **No initial expansions.** The initial chain has no expansion records. -/
@[simp] theorem seed_expansions (xs : List (Formula Atom)) : ((𝒯).seed xs).expansions = ∅ := by
  exact Eq.refl ∅

/-- **One-step criterion.** A step is precisely the graft of the classified rule for a premise
on the path to the chosen leaf, keeping the old labels and records. -/
theorem step_iff (T U : Tree Atom) : (𝒯).Step T U ↔
    ∃ p F r, T.IsLeaf p ∧ T.HasOn {q | q <+: p} F ∧ (𝒯).rule F = some r ∧
      U = T.graft p F r := Iff.rfl

/-- **Finite tableau criterion.** A tableau for a set is reached by the reflexive transitive
closure of expansion steps from a duplicate-free list enumerating that set. -/
theorem isTableau_iff (Γ : Set (Formula Atom)) (T : Tree Atom) : (𝒯).IsTableau Γ T ↔
    ∃ xs, xs.Nodup ∧ (∀ F, F ∈ Γ ↔ F ∈ xs) ∧ Relation.ReflTransGen (𝒯).Step ((𝒯).seed xs) T :=
  Iff.rfl

/-- **Label in a limit.** A label is in the union of stages if and only if it is in some stage. -/
theorem mem_limit_labels (stages : ℕ → Tree Atom) (p : List Bool) (F : Formula Atom) :
    (p, F) ∈ ((𝒯).limit stages).labels ↔ ∃ n, (p, F) ∈ (stages n).labels := Set.mem_iUnion

/-- **Expansion in a limit.** An expansion record is in the union of stages if and only if it is
in some stage. -/
theorem mem_limit_expansions (stages : ℕ → Tree Atom) (p : List Bool) (F : Formula Atom) :
    (p, F) ∈ ((𝒯).limit stages).expansions ↔ ∃ n, (p, F) ∈ (stages n).expansions := Set.mem_iUnion

/-- **Limit tableau criterion.** The stages start at a finite tableau for the set, every successor
is one legal step, and the given tree is their union. -/
theorem isLimit_iff (Γ : Set (Formula Atom)) (T : Tree Atom) : (𝒯).IsLimit Γ T ↔
    ∃ stages : ℕ → Tree Atom, (𝒯).IsTableau Γ (stages 0) ∧
      (∀ n, (𝒯).Step (stages n) (stages (n + 1))) ∧ T = (𝒯).limit stages := Iff.rfl

/-- **Branch criterion.** A branch consists of all prefixes of a leaf address or all finite
prefixes of an infinite sequence of bits whose prefixes are nodes of the tree. -/
theorem isBranch_iff (T : Tree Atom) (path : Set (List Bool)) : (𝒯).IsBranch T path ↔
    (∃ p, T.IsLeaf p ∧ path = {q | q <+: p}) ∨
      ∃ b : ℕ → Bool, (∀ n, T.IsNode (List.ofFn fun i : Fin n ↦ b i)) ∧
        path = Set.range (fun n ↦ List.ofFn fun i : Fin n ↦ b i) := Iff.rfl

/-- **Branch closure criterion.** Closure is witnessed by falsum or by a formula and its
syntactic negation on the path. -/
theorem branchClosed_iff (T : Tree Atom) (path : Set (List Bool)) : (𝒯).BranchClosed T path ↔
    T.HasOn path .bot ∨ ∃ F, T.HasOn path F ∧ T.HasOn path (.neg F) := Iff.rfl

/-- **Branch openness criterion.** A path is open exactly when it is not closed. -/
theorem branchOpen_iff (T : Tree Atom) (path : Set (List Bool)) :
    (𝒯).BranchOpen T path ↔ ¬ (𝒯).BranchClosed T path := Iff.rfl

/-- **Tableau closure criterion.** Every full branch must be closed. -/
theorem closed_iff (T : Tree Atom) :
    (𝒯).Closed T ↔ ∀ path, (𝒯).IsBranch T path → (𝒯).BranchClosed T path := Iff.rfl

/-- **Tableau proof criterion.** The tree is a finite tableau for the singleton containing the
negated goal, and all its branches are closed. -/
theorem isProof_iff (F : Formula Atom) (T : Tree Atom) :
    (𝒯).IsProof F T ↔ (𝒯).IsTableau {Formula.neg F} T ∧ (𝒯).Closed T := Iff.rfl

/-- **Branch maximality criterion.** Each rule premise on the path has an expansion record at
some address on the path. -/
theorem branchMaximal_iff (T : Tree Atom) (path : Set (List Bool)) : (𝒯).BranchMaximal T path ↔
    ∀ F r, T.HasOn path F → (𝒯).rule F = some r → ∃ p ∈ path, (p, F) ∈ T.expansions := Iff.rfl

/-- **Tableau maximality criterion.** Each branch is closed or maximal. -/
theorem maximal_iff (T : Tree Atom) :
    (𝒯).Maximal T ↔
      ∀ path, (𝒯).IsBranch T path → (𝒯).BranchClosed T path ∨ (𝒯).BranchMaximal T path :=
  Iff.rfl

/-- **Tableau strictness criterion.** For a branch and a premise, two records of expanding the
premise at addresses on that branch must have the same address. -/
theorem strict_iff (T : Tree Atom) : (𝒯).Strict T ↔
    ∀ path, (𝒯).IsBranch T path → ∀ F p q, p ∈ path → q ∈ path →
      (p, F) ∈ T.expansions → (q, F) ∈ T.expansions → p = q := Iff.rfl

end Cslib.Logic.PL.Tableau
