/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.InclusionDependencies

@[expose] public section

namespace Cslib.Databases.INDChase

/-- A schema whose attributes are relation positions, numbered from zero. -/
def positionalSchema (N : Type*) [Nonempty N] [Finite N] (arity : N → ℕ) :
    RelationalSchema where
  Name := N
  Attr R := Fin (arity R)

/-- Input terms and fresh variables. A fresh variable's entire identity is its dependency,
target position and ordered projected tuple; it cannot coincide with an input term. -/
inductive Term (S : RelationalSchema) (A : Type*) where
  | initial (value : A)
  | fresh (dependency : IND S) (position : S.Attr dependency.target)
      (projection : Fin dependency.arity → Term S A)

/-- A relation name paired with a row of terms. -/
abbrev Atom (S : RelationalSchema) (A : Type*) :=
  Σ R : S.Name, S.Attr R → Term S A

/-- Embed the input atoms, reserving all generated variables for the chase. -/
def initialAtoms {S : RelationalSchema} {A : Type*}
    (seed : Set (Σ R : S.Name, S.Attr R → A)) : Set (Atom S A) :=
  (fun a => ⟨a.1, fun p => Term.initial (a.2 p)⟩) '' seed

/-- Read an atom set as an instance; inclusion-dependency satisfaction is `IND.HoldsIn`
on this instance, without any finiteness restriction on its extents. -/
def instanceOf {S : RelationalSchema} {A : Type*} (X : Set (Atom S A)) :
    S.Instance (Term S A) :=
  fun R => {u | Sigma.mk R u ∈ X}

/-- The generated target atom copies the selected source entries and uses a keyed fresh
variable at every other target position. -/
noncomputable def newAtom {S : RelationalSchema} {A : Type*} (d : IND S)
    (u : S.Attr d.source → Term S A) : Atom S A := by
  classical
  exact ⟨d.target, fun p =>
    if h : ∃ k, d.rhs k = p then u (d.lhs (Classical.choose h))
    else Term.fresh d p (u ∘ d.lhs)⟩

/-- Applicability tests absence of the particular generated atom. -/
def Applicable {S : RelationalSchema} {A : Type*} (d : IND S) (X : Set (Atom S A))
    (u : S.Attr d.source → Term S A) : Prop :=
  Sigma.mk d.source u ∈ X ∧ newAtom d u ∉ X

/-- Apply one applicable dependency by adding exactly its generated atom. -/
def Step {S : RelationalSchema} {A : Type*} (deps : Set (IND S))
    (X Y : Set (Atom S A)) : Prop :=
  ∃ d ∈ deps, ∃ u, Applicable d X u ∧ Y = insert (newAtom d u) X

/-- No dependency in the given set is applicable. -/
def Saturated {S : RelationalSchema} {A : Type*} (deps : Set (IND S))
    (X : Set (Atom S A)) : Prop :=
  ∀ d ∈ deps, ∀ u, ¬ Applicable d X u

/-- A finite run of applicable steps, including the run of length zero. -/
inductive Run {S : RelationalSchema} {A : Type*} (deps : Set (IND S)) :
    Set (Atom S A) → ℕ → Set (Atom S A) → Prop where
  | nil (X) : Run deps X 0 X
  | next {X Y Z n} : Step deps X Y → Run deps Y n Z → Run deps X (n + 1) Z

/-- An infinite chase sequence starts at the input, takes an applicable step at each index,
and eventually contains every atom whose generation was applicable at an earlier index. -/
def InfiniteSequence {S : RelationalSchema} {A : Type*} (deps : Set (IND S))
    (input : Set (Atom S A)) (states : ℕ → Set (Atom S A)) : Prop :=
  states 0 = input ∧
    (∀ i, Step deps (states i) (states (i + 1))) ∧
    ∀ i, ∀ d ∈ deps, ∀ u, Applicable d (states i) u →
      ∃ j, i < j ∧ newAtom d u ∈ states j

/-- A completed finite sequence returns its saturated last state; a fair infinite sequence
returns the union of all its states. -/
def IsResult {S : RelationalSchema} {A : Type*} (deps : Set (IND S))
    (input result : Set (Atom S A)) : Prop :=
  (∃ n, Run deps input n result ∧ Saturated deps result) ∨
    ∃ states, InfiniteSequence deps input states ∧ result = ⋃ i, states i

/-- **The chase for inclusion dependencies.** For a finite set of input atoms and a set of
inclusion dependencies with nonempty projections, `Chase` is the common result of completed
finite or fair infinite chase sequences. Only the input is required to be finite; the result
and relation extents may be infinite. Input values may represent constants or variables.
Attributes are positions (`Fin` uses zero-based numbering). Generated variables are determined
only by the dependency, target position and ordered source projection. A finite sequence must
be saturated, and an infinite sequence must eventually add every applicable generated atom.
The requested witness carries the common-result property from the separate uniqueness page:
an atom set is a chase-sequence result if and only if it equals the returned set.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris,
*Database Theory: Querying Data*, preliminary version of 19 August 2022,
Definitions 11.2, 11.3 and 11.5 (pp. 77–80),
<https://github.com/pdm-book/community>. -/
def_wanted chase (N : Type*) [Nonempty N] [Finite N] (arity : N → ℕ) (A : Type*)
    (seed : Set (Σ R : N, Fin (arity R) → A)) (seedFinite : seed.Finite)
    (deps : Set (IND (positionalSchema N arity)))
    (positive : ∀ d ∈ deps, 0 < d.arity) :
    {result : Set (Atom (positionalSchema N arity) A) //
      ∀ other, IsResult deps (initialAtoms seed) other ↔ other = result}

end Cslib.Databases.INDChase
