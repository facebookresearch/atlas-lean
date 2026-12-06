/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.NormalForms
public import Mathlib.Tactic.Tauto

public section

namespace Cslib.Databases

/-- A join dependency over a finite schema, with components covering that schema. -/
structure JoinDependency (A : Type*) [DecidableEq A] (U : Finset A) where
  components : List (Finset A)
  subsets : ∀ S ∈ components, S ⊆ U
  covers : schemaUnion components = U

/-- A join dependency is `n`-ary when it has `n` components. -/
def JoinDependency.IsNAry {A : Type*} [DecidableEq A] {U : Finset A}
    (j : JoinDependency A U) (n : ℕ) : Prop := j.components.length = n

/-- A relation over `U` satisfies a join dependency when it equals the join of its projections. -/
def JoinDependency.HoldsIn {A D : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {U : Finset A} (j : JoinDependency A U) (r : Finset (Tuple A D)) : Prop :=
  IsOver U r ∧ r = joinProjections j.components r

/-- A multivalued dependency `lhs ↠ rhs` over a finite schema `U`. -/
structure MultivaluedDependency (A : Type*) (U : Finset A) where
  lhs : Finset A
  rhs : Finset A
  lhs_subset : lhs ⊆ U
  rhs_subset : rhs ⊆ U

/-- The binary join dependency associated to `X ↠ Y` has components `X ∪ Y` and `X ∪ (U \ Y)`. -/
def MultivaluedDependency.toJoinDependency {A : Type*} [DecidableEq A] {U : Finset A}
    (m : MultivaluedDependency A U) : JoinDependency A U where
  components := [m.lhs ∪ m.rhs, m.lhs ∪ (U \ m.rhs)]
  subsets := by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact Finset.union_subset m.lhs_subset m.rhs_subset
    · exact Finset.union_subset m.lhs_subset Finset.sdiff_subset
  covers := by
    ext a
    simp only [schemaUnion, List.foldr_cons, List.foldr_nil, Finset.union_empty,
      Finset.mem_union, Finset.mem_sdiff]
    have hX : a ∈ m.lhs → a ∈ U := fun ha => m.lhs_subset ha
    have hY : a ∈ m.rhs → a ∈ U := fun ha => m.rhs_subset ha
    tauto

/-- Satisfaction of `X ↠ Y` is satisfaction of its associated binary join dependency. -/
def MultivaluedDependency.HoldsIn {A D : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {U : Finset A} (m : MultivaluedDependency A U) (r : Finset (Tuple A D)) : Prop :=
  m.toJoinDependency.HoldsIn r

/-- **Join dependencies and multivalued dependencies.** Over a finite schema `U`, an `n`-ary
join dependency has `n` components, each contained in `U`, whose union is `U`. A relation over
`U` satisfies it exactly when it is the natural join of its projections onto those components.
A multivalued dependency `X ↠ Y`, with `X, Y ⊆ U`, is satisfied exactly when the binary join
dependency `[X ∪ Y, X ∪ (U \ Y)]` is satisfied. The binary join dependencies are exactly these
multivalued dependencies: every binary component list has this form, with the same satisfaction
condition on every relation over `U`.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley (1995),
Definitions 8.3.1 and 8.3.2, p. 170, http://webdam.inria.fr/Alice/pdfs/all.pdf;
R. Fagin, "Multivalued dependencies and a new normal form for relational databases",
*ACM Transactions on Database Systems* 2(3) (1977), 262–278. -/
theorem_wanted binaryJoinDependencies_iff_multivaluedDependencies {A D : Type*}
    [Fintype A] [DecidableEq A] [DecidableEq D] (U : Finset A) (j : JoinDependency A U) :
    j.IsNAry 2 ↔ ∃ m : MultivaluedDependency A U,
      j.components = m.toJoinDependency.components ∧
      ∀ r : Finset (Tuple A D), IsOver U r → (j.HoldsIn r ↔ m.HoldsIn r)

end Cslib.Databases
