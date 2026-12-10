/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.AcyclicSchema
public import CSLibExt.Databases.SafeConjunctiveQueries
public import Mathlib.Logic.Function.Iterate

/-!
# Semijoin recurrence along a join tree for Boolean acyclic queries
-/

public section

namespace Cslib.Databases.AcyclicSchema

open ConjunctiveQueries (DB)
open ConjunctiveQueries.WithConstants

noncomputable def joinTreeQuery {N A : Type*} [DecidableEq A]
    (q : Query) (sch : N → Finset A) (label : A → ℕ) (s : N) (nodes : Set N) : Query := by
  classical
  exact ⟨(sch s).toList.map (fun v => Term.var (label v)),
    q.body.filter (fun a => ∃ t ∈ nodes,
      (a.2.flatMap Term.vars).toFinset = (sch t).image label)⟩

noncomputable def joinTreeAnswers {A : Type*} [Fintype A] [DecidableEq A]
    (D : DB) (q : Query) (vars : Finset A) (label : A → ℕ) : Finset (Tuple A ℕ) := by
  classical
  exact (answersFin D q).image (fun values v =>
    if v ∈ vars then some (extend (vars.toList.map label) values 0 (label v)) else none)

/-- **Semijoin recurrence along a join tree for Boolean acyclic queries.** Let `q` be a
Boolean conjunctive query and let the finite nodes of a chosen rooted join tree be exactly
its distinct atom variable sets. `label` injectively identifies the finite attribute type
with query variables. All atoms having the same variable set belong to the same node;
constants and repeated variables in atom arguments retain their usual query semantics.
The tree and running-intersection hypotheses witness `HasJoinTree sch`.

The query at a node outputs its variables once, in `(sch s).toList` order. Its local body
contains all atoms assigned to that node, and its subtree body contains all atoms assigned
to descendants, including the node itself. `joinTreeAnswers` converts the existing finite
query answers in that output order to named tuples, defined exactly on the output scheme.
These are independent query semantics, not definitions by semijoin recursion.

At a leaf the subtree answer is the local answer. At every node it is the left-to-right
semijoin of the local answer with the subtree answers of its children, in any chosen order.
Boolean truth is membership of `[]` in `answers D q`, equivalent to nonemptiness of the
root's subtree answer. Starting with the local answers, process each node once in any
postorder, semijoining it by each child using `semijoinStep`; the resulting extent at every
node is its subtree answer, and root nonemptiness decides the query. No nonemptiness of
relations, schemes or edge separators is required.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory:
Querying Data*, preliminary version of 19 August 2022, Proposition 19.2 and Algorithm 6
(pp. 161–162), <https://github.com/pdm-book/community>. -/
theorem_wanted semijoin_recurrence_along_join_tree
    {N A : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    (q : Query) (D : DB) (sch : N → Finset A) (label : A → ℕ)
    (hLabel : Function.Injective label) (hDistinct : Function.Injective sch)
    (hBoolean : q.head = [])
    (hAtoms : ∀ a ∈ q.body, ∃ s,
      (a.2.flatMap Term.vars).toFinset = (sch s).image label)
    (hNodes : ∀ s, ∃ a ∈ q.body,
      (a.2.flatMap Term.vars).toFinset = (sch s).image label)
    (T : SimpleGraph N) (hTree : T.IsTree)
    (hRunning : ∀ i j (p : T.Walk i j), p.IsPath →
      ∀ k ∈ p.support, sch i ∩ sch j ⊆ sch k)
    (r : N) (parent : N → N) (hRoot : parent r = r)
    (hRooted : ∀ s, ∃ n : ℕ, parent^[n] s = r)
    (hParent : ∀ s, s ≠ r → T.Adj s (parent s))
    (children : N → List N) (hChildrenNodup : ∀ s, (children s).Nodup)
    (hChildren : ∀ s t, t ∈ children s ↔ t ≠ r ∧ parent t = s)
    (postorder : List N) (hPostorderNodup : postorder.Nodup)
    (hPostorderAll : ∀ s, s ∈ postorder)
    (hPostorder : ∀ s t, t ∈ children s → postorder.idxOf t < postorder.idxOf s) :
    let localAnswers := fun s =>
      joinTreeAnswers D (joinTreeQuery q sch label s {s}) (sch s) label
    let subtreeAnswers := fun s =>
      joinTreeAnswers D (joinTreeQuery q sch label s {t | ∃ n : ℕ, parent^[n] t = s})
        (sch s) label
    let program := postorder.flatMap (fun s => (children s).map (fun t => (s, t)))
    let computed := runSemijoins sch program localAnswers
    (∀ s, children s = [] → subtreeAnswers s = localAnswers s) ∧
    (∀ s, subtreeAnswers s =
      runSemijoins sch ((children s).map (fun t => (s, t)))
        (Function.update subtreeAnswers s (localAnswers s)) s) ∧
    ([] ∈ answers D q ↔ (subtreeAnswers r).Nonempty) ∧
    (computed = subtreeAnswers ∧ ([] ∈ answers D q ↔ (computed r).Nonempty))

end Cslib.Databases.AcyclicSchema
