/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Repairs under functional dependencies

A relation that violates a set `F` of functional dependencies can be repaired by deleting tuples.
A **repair** of a relation `r` is a subset of `r` that satisfies `F` and is contained in no
larger such subset (`IsFDRepair`). Two tuples **conflict** when some dependency `X → Y` of `F`
sees them agree on `X` and differ on `Y` (`FDConflict`), and the **conflict graph**
`fdConflictGraph F` joins conflicting tuples.

* `satisfies_iff_isIndepSet`: a set of tuples satisfies `F` exactly when it is an independent set
  of the conflict graph.
* `isFDRepair_iff`: the repairs of `r` are exactly the independent sets of the conflict graph
  that are subsets of `r` and are contained in no larger independent subset of `r`.

## References

* M. Arenas, L. Bertossi, J. Chomicki, X. He, V. Raghavan and J. Spinrad, *Scalar aggregation
  in inconsistent databases*, Theoretical Computer Science 296 (2003), §2.1, p. 408, and
  §2.3, Definition 8 and Proposition 1, pp. 412–413.
-/

@[expose] public section

namespace Cslib.Databases

variable {A V : Type*}

/-- **Conflicting tuples.** Two tuples $t$ and $u$ conflict under a finite set $F$ of functional
dependencies when some dependency $X \to Y$ of $F$ has $t[X] = u[X]$ and $t[Y] \neq u[Y]$. -/
def FDConflict (F : Finset (FD A)) (t u : A → V) : Prop :=
  ∃ f ∈ F, (∀ a ∈ f.lhs, t a = u a) ∧ ∃ b ∈ f.rhs, t b ≠ u b

/-- **Conflict graph.** The graph on tuples in which two distinct tuples are adjacent when they
conflict under a finite set $F$ of functional dependencies. Compare Arenas, Bertossi, Chomicki,
He, Raghavan and Spinrad, *Scalar aggregation in inconsistent databases*, Definition 8, p. 412,
which takes the tuples of one relation as vertices; the graph on all tuples is our own encoding.
-/
def fdConflictGraph (F : Finset (FD A)) : SimpleGraph (A → V) :=
  SimpleGraph.fromRel (FDConflict F)

/-- **Repair.** A subset $S$ of a relation $r$ is a repair of $r$ under a finite set $F$ of
functional dependencies when $S$ satisfies $F$ and every subset of $r$ that contains $S$ and
satisfies $F$ is contained in $S$: a maximal subset of $r$ satisfying $F$. Compare Arenas,
Bertossi, Chomicki, He, Raghavan and Spinrad, *Scalar aggregation in inconsistent databases*,
§2.1, p. 408, which defines repairs for general integrity constraints and states that for
functional dependencies a repair is simply a maximal consistent subset. -/
def IsFDRepair (F : Finset (FD A)) (r S : Set (A → V)) : Prop :=
  S ⊆ r ∧ Satisfies S F ∧ ∀ ⦃S'⦄, S ⊆ S' → S' ⊆ r → Satisfies S' F → S' ⊆ S

/-- **Consistency is independence in the conflict graph.** A set $S$ of tuples satisfies a
finite set $F$ of functional dependencies exactly when no two tuples of $S$ are adjacent in the
conflict graph of $F$. -/
theorem satisfies_iff_isIndepSet (F : Finset (FD A)) (S : Set (A → V)) :
    Satisfies S F ↔ (fdConflictGraph F).IsIndepSet S := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h t ht u hu _ hadj
    simp only [fdConflictGraph, SimpleGraph.fromRel_adj, FDConflict] at hadj
    obtain ⟨-, ⟨f, hf, hag, b, hb, hne⟩ | ⟨f, hf, hag, b, hb, hne⟩⟩ := hadj
    · exact hne (h f hf t ht u hu hag b hb)
    · exact hne (h f hf u hu t ht hag b hb)
  · intro h f hf t ht u hu hag a ha
    by_contra hne
    have htu : t ≠ u := fun e => hne (congrFun e a)
    refine h ht hu htu ?_
    simp only [fdConflictGraph, SimpleGraph.fromRel_adj, FDConflict]
    exact ⟨htu, Or.inl ⟨f, hf, hag, a, ha, hne⟩⟩

/-- **Repairs are the maximal independent sets of the conflict graph.** Under a finite set $F$
of functional dependencies, a subset $S$ of a relation $r$ is a repair of $r$ exactly when $S$
is an independent set of the conflict graph of $F$ and every independent subset of $r$ that
contains $S$ is contained in $S$. Compare Arenas, Bertossi, Chomicki, He, Raghavan and Spinrad,
*Scalar aggregation in inconsistent databases*, §2.3, Proposition 1, p. 413; the statement for
maximality among the subsets of $r$ in the graph on all tuples is derived here. -/
theorem isFDRepair_iff (F : Finset (FD A)) (r S : Set (A → V)) :
    IsFDRepair F r S ↔ S ⊆ r ∧ (fdConflictGraph F).IsIndepSet S ∧
      ∀ ⦃S'⦄, S ⊆ S' → S' ⊆ r → (fdConflictGraph F).IsIndepSet S' → S' ⊆ S := by
  simp only [IsFDRepair, satisfies_iff_isIndepSet]

end Cslib.Databases
