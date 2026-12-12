/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

/-!
# Resolution refutations with set-valued clauses

Clauses are finite sets of signed variables. A refutation of a set of non-tautological
clauses is a finite ranked graph of non-tautological clauses whose sources are input
clauses, whose other vertices are resolvents of their two predecessors, and whose only
sink is the empty clause. The refutation predicate is defined by exactly these conditions.
-/

@[expose] public section

namespace MathlibExt.Logic.ResolutionRefutationWanted

abbrev Clause (Var : Type*) := Finset (Var × Bool)

def IsNonTautological {Var : Type*} [DecidableEq Var] (C : Clause Var) : Prop :=
  ∀ x : Var, (x, true) ∈ C → (x, false) ∉ C

def resolvent {Var : Type*} [DecidableEq Var] (x : Var) (C₁ C₂ : Clause Var) :
    Clause Var :=
  (C₁.erase (x, true)) ∪ (C₂.erase (x, false))

structure RefutationShape (Var : Type*) where
  verts : Finset (Clause Var)
  pred : Clause Var → Finset (Clause Var)
  rank : Clause Var → ℕ

/-- **Resolution refutations with set-valued clauses.** Fix a set `Var` of propositional
variables, with decidable equality. A clause is a finite set of signed variables
(`Finset (Var × Bool)`, `true` positive), read as their disjunction; the empty clause `∅`
is false, and duplicate literals denote one set element. A clause `C` is non-tautological
when no variable occurs in it with both signs. For non-tautological `C₁, C₂` with
`(x, true) ∈ C₁` and `(x, false) ∈ C₂`, the premises ordered by the sign of the pivot `x`,
their resolvent on `x` is `(C₁.erase (x, true)) ∪ (C₂.erase (x, false))`, defined when
this set is non-tautological.

Given a set `F` of non-tautological clauses (witnessed by `hF`), this bundles the
predicate `IsRef : RefutationShape Var → Prop` that holds of a graph `G` exactly when `G`
is a resolution refutation of `F`: a finite vertex set `verts` of non-tautological clauses,
predecessor sets `pred` with edges pointing from premises to conclusions, and a rank function
strictly increasing along edges, witnessing acyclicity. Every vertex `C` is either a source
(`pred C = ∅`) labelled by a clause in `F`, or the resolvent of its two predecessors `A ≠ B`
(`pred C = {A, B}`) on some pivot `x` with `(x, true) ∈ A` and `(x, false) ∈ B`. The empty
clause is the unique sink: `∅` is a vertex and it is the only vertex with no outgoing edge.
No condition limits how many inferences a premise feeds, and no condition requires every
clause of `F` to occur. The predicate may hold of no graph when `F` is satisfiable.

Source: K. L. McMillan, "Interpolation and SAT-Based Model Checking", CAV 2003, §2:
the convention that clauses are non-tautological, resolution immediately before
Definition 1, and proof of unsatisfiability (Definition 1).
https://mcmil.net/pubs/CAV03.pdf -/
@[nolint unusedArguments]
public def resolutionRefutation (Var : Type*) [DecidableEq Var]
    (F : Set (Clause Var)) (hF : ∀ C ∈ F, IsNonTautological C) :
    { IsRef : RefutationShape Var → Prop //
      ∀ G : RefutationShape Var, IsRef G ↔
        (∀ C ∈ G.verts, IsNonTautological C) ∧
        (∀ C ∈ G.verts, ∀ P ∈ G.pred C, P ∈ G.verts) ∧
        (∀ C ∈ G.verts, ∀ P ∈ G.pred C, G.rank P < G.rank C) ∧
        (∀ C ∈ G.verts, (G.pred C = ∅ ∧ C ∈ F) ∨
          ∃ x A B, G.pred C = {A, B} ∧ A ≠ B ∧
            (x, true) ∈ A ∧ (x, false) ∈ B ∧ C = resolvent x A B) ∧
        (∅ ∈ G.verts ∧ ∀ C ∈ G.verts, (∀ D ∈ G.verts, C ∉ G.pred D) ↔ C = ∅) } :=
  ⟨fun G =>
      (∀ C ∈ G.verts, IsNonTautological C) ∧
      (∀ C ∈ G.verts, ∀ P ∈ G.pred C, P ∈ G.verts) ∧
      (∀ C ∈ G.verts, ∀ P ∈ G.pred C, G.rank P < G.rank C) ∧
      (∀ C ∈ G.verts, (G.pred C = ∅ ∧ C ∈ F) ∨
        ∃ x A B, G.pred C = {A, B} ∧ A ≠ B ∧
          (x, true) ∈ A ∧ (x, false) ∈ B ∧ C = resolvent x A B) ∧
      (∅ ∈ G.verts ∧ ∀ C ∈ G.verts, (∀ D ∈ G.verts, C ∉ G.pred D) ↔ C = ∅),
    fun _ => Iff.rfl⟩

end MathlibExt.Logic.ResolutionRefutationWanted
