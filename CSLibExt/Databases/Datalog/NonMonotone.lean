/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint

/-!
# Non-monotone queries are not expressible in Datalog

The answers of a Datalog query `(P, R)` on a set of facts `D` are the tuples `t` with `R(t)` in the
minimum model `P(D)`. For `D ⊆ D'` the minimum model of `D'` is a model of `P` containing `D`, so
it contains `P(D)`: Datalog queries are monotone, and a query that is not monotone is expressed by
no Datalog query. The Boolean query asking whether the graph of the facts of one binary relation
is 2-colorable is not monotone: one edge is 2-colorable, a triangle is not.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Corollary 36.7 and Exercise 4.24.
-/

@[expose] public section

namespace Cslib.Databases.Datalog

/-- **2-colorability as a Boolean query.** For a relation name `E`, the query that returns the
empty tuple on a set of facts `D` exactly when the graph whose edges are the pairs `(x, y)` with
`E(x, y)` in `D` has a proper 2-coloring: a map `c : ℕ → Bool` with `c x ≠ c y` for every edge. -/
def twoColorable (E : ℕ) (D : Set Fact) : Set (List ℕ) :=
  {t | t = [] ∧ ∃ c : ℕ → Bool, ∀ x y : ℕ, (E, [x, y]) ∈ D → c x ≠ c y}

/-- **Non-monotone queries are not expressible in Datalog.** Let `Q` send each set of facts to a
set of tuples. If `Q` is not monotone, that is, `D ⊆ D'` and `Q(D) ⊄ Q(D')` for some sets of
facts `D`, `D'`, then no Datalog query expresses `Q`: there are no program `P` and relation name
`R` with `Q(D) = {t | R(t) ∈ P(D)}` for every set of facts `D`. In particular, for every relation
name `E` the Boolean query asking whether the graph of the `E`-facts is 2-colorable is not
expressible in Datalog: adding edges can destroy 2-colorability.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Corollary 36.7 and Exercise 4.24. -/
theorem not_expressible_of_not_monotone :
    (∀ Q : Set Fact → Set (List ℕ), (∃ D D' : Set Fact, D ⊆ D' ∧ ¬ Q D ⊆ Q D') →
      ¬ ∃ (P : Program) (R : ℕ), ∀ D, Q D = {t | (R, t) ∈ P.minModel D}) ∧
    ∀ E : ℕ, ¬ ∃ (P : Program) (R : ℕ), ∀ D, twoColorable E D = {t | (R, t) ∈ P.minModel D} := by
  have key : ∀ Q : Set Fact → Set (List ℕ), (∃ D D' : Set Fact, D ⊆ D' ∧ ¬ Q D ⊆ Q D') →
      ¬ ∃ (P : Program) (R : ℕ), ∀ D, Q D = {t | (R, t) ∈ P.minModel D} := by
    rintro Q ⟨D, D', hDD', hQ⟩ ⟨P, R, hP⟩
    apply hQ
    rw [hP D, hP D']
    intro t ht
    exact (P.isLeast_minModel D).2
      ⟨hDD'.trans (P.subset_minModel D'), (P.isLeast_minModel D').1.2⟩ ht
  refine ⟨key, fun E => key _ ⟨{(E, [0, 1])}, {(E, [0, 1]), (E, [1, 2]), (E, [2, 0])}, ?_, ?_⟩⟩
  · intro f hf
    simp only [Set.mem_singleton_iff] at hf
    simp [hf]
  · intro h
    have h1 : ([] : List ℕ) ∈ twoColorable E {(E, [0, 1])} := by
      refine ⟨rfl, fun x => decide (x = 1), fun x y hxy => ?_⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq, List.cons.injEq, and_true,
        true_and] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      decide
    obtain ⟨-, c, hc⟩ := h h1
    have h01 := hc 0 1 (by simp)
    have h12 := hc 1 2 (by simp)
    have h20 := hc 2 0 (by simp)
    revert h01 h12 h20
    cases c 0 <;> cases c 1 <;> cases c 2 <;> decide

end Cslib.Databases.Datalog
