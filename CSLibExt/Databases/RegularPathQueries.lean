/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic

/-!
# Containment of regular path queries

A graph database is a finite set of labelled edges `(x, a, y)` between nodes `x y : ℕ`.
The path query of a language `L` of words over the labels answers the pairs of nodes joined
by a path whose word is in `L`. Paths may be empty.

* `Reach E x w y`: a path from `x` to `y` in `E` whose labels spell `w`.
* `answers L E`, `Contained L₁ L₂`: the answers of a path query, and containment of path
  queries on every graph database.
* `pathFrom i w`, `reach_pathFrom`, `eq_drop_of_reach_pathFrom`: the graph made of one path
  spelling `w`, and the words along its paths.
* `contained_iff_le`: one path query is contained in another exactly when its language is
  contained in the other's.

## References

* D. Calvanese, G. De Giacomo, M. Lenzerini and M. Y. Vardi, *Reasoning on Regular Path
  Queries*, SIGMOD Record 32(4), 2003, pp. 83–92.
-/

@[expose] public section

namespace Cslib.Databases.RegularPathQueries

variable {α : Type*}

/-- **Labelled paths.** `Reach E x w y` holds when the graph `E` has a path from `x` to `y`
whose edge labels spell the word `w`. The empty path joins every node to itself. -/
inductive Reach (E : Finset (ℕ × α × ℕ)) : ℕ → List α → ℕ → Prop
  /-- The empty path from `x` to `x`. -/
  | nil (x : ℕ) : Reach E x [] x
  /-- An edge from `x` to `y` labelled `a`, followed by a path from `y`. -/
  | cons {x y z : ℕ} {a : α} {w : List α} : (x, a, y) ∈ E → Reach E y w z →
      Reach E x (a :: w) z

/-- A path in a graph is a path in every larger graph. -/
theorem Reach.mono {E F : Finset (ℕ × α × ℕ)} (hEF : E ⊆ F) {x y : ℕ} {w : List α}
    (h : Reach E x w y) : Reach F x w y := by
  induction h with
  | nil x => exact .nil x
  | cons hxy _ ih => exact .cons (hEF hxy) ih

/-- **Answers of a path query.** The answers of the path query of a language `L` on a graph
`E` are the pairs `(x, y)` joined by a path whose word is in `L`. -/
def answers (L : Language α) (E : Finset (ℕ × α × ℕ)) : Set (ℕ × ℕ) :=
  {p | ∃ w ∈ L, Reach E p.1 w p.2}

theorem mem_answers {L : Language α} {E : Finset (ℕ × α × ℕ)} {p : ℕ × ℕ} :
    p ∈ answers L E ↔ ∃ w ∈ L, Reach E p.1 w p.2 :=
  Iff.rfl

/-- **Containment of path queries.** The path query of `L₁` is contained in that of `L₂` when,
on every graph database, every answer of `L₁` is an answer of `L₂`. -/
def Contained (L₁ L₂ : Language α) : Prop :=
  ∀ E : Finset (ℕ × α × ℕ), answers L₁ E ⊆ answers L₂ E

section PathGraph

variable [DecidableEq α]

/-- **The path graph of a word.** `pathFrom i w` has the edges `(i + k, w[k], i + k + 1)`: one
path from `i` to `i + w.length` spelling `w`. -/
def pathFrom : ℕ → List α → Finset (ℕ × α × ℕ)
  | _, [] => ∅
  | i, a :: w => insert (i, a, i + 1) (pathFrom (i + 1) w)

omit [DecidableEq α] in
private theorem drop_eq_cons_of_getElem? {w : List α} {n : ℕ} {a : α} (h : w[n]? = some a) :
    w.drop n = a :: w.drop (n + 1) := by
  induction w generalizing n with
  | nil => simp at h
  | cons b w ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.drop_succ_cons]
      exact ih h

/-- An edge of `pathFrom i w` goes from some `x ≥ i` to `x + 1` and carries the letter of `w`
at position `x - i`. -/
theorem of_mem_pathFrom {i : ℕ} {w : List α} {x y : ℕ} {a : α}
    (h : (x, a, y) ∈ pathFrom i w) : i ≤ x ∧ y = x + 1 ∧ w[x - i]? = some a := by
  induction w generalizing i with
  | nil => simp [pathFrom] at h
  | cons c w ih =>
    simp only [pathFrom, Finset.mem_insert] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, h2, ?_⟩
      rw [show x - i = x - (i + 1) + 1 by omega, List.getElem?_cons_succ]
      exact h3

/-- The path graph of `w` has a path from `i` to `i + w.length` spelling `w`. -/
theorem reach_pathFrom (i : ℕ) (w : List α) : Reach (pathFrom i w) i w (i + w.length) := by
  induction w generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero]
    exact .nil i
  | cons a w ih =>
    rw [show i + (a :: w).length = i + 1 + w.length by simp only [List.length_cons]; omega]
    exact .cons (by simp [pathFrom])
      ((ih (i + 1)).mono (by simp only [pathFrom]; exact Finset.subset_insert _ _))

/-- **Paths in a path graph.** In the path graph of `w`, a path from a node `x ≥ i` to the last
node `i + w.length` spells the suffix of `w` from position `x - i`. -/
theorem eq_drop_of_reach_pathFrom {i : ℕ} {w : List α} {x z : ℕ} {v : List α}
    (h : Reach (pathFrom i w) x v z) (hx : i ≤ x) (hz : z = i + w.length) :
    v = w.drop (x - i) := by
  induction h with
  | nil x =>
    subst hz
    simp
  | @cons x y z a v hxy _ ih =>
    obtain ⟨_, rfl, h3⟩ := of_mem_pathFrom hxy
    rw [ih (by omega) hz, drop_eq_cons_of_getElem? h3, show x + 1 - i = x - i + 1 by omega]

end PathGraph

/-- **Containment of regular path queries.** For languages $L_1$ and $L_2$ over the labels, the
path query of $L_1$ is contained in that of $L_2$ on every graph database, with nodes in
$\mathbb{N}$ and finitely many edges, exactly when $L_1 \subseteq L_2$. Every natural number is a
node and paths may be empty, so $(x, x)$ is an answer for every $x$ when the empty word is in
the language. Compare Calvanese, De Giacomo, Lenzerini and Vardi, *Reasoning on Regular Path
Queries*, SIGMOD Record 32(4), 2003, Section 3, Lemma 1; the statement for arbitrary languages,
over graph databases whose nodes are all natural numbers, is derived here. -/
theorem contained_iff_le {L₁ L₂ : Language α} : Contained L₁ L₂ ↔ L₁ ≤ L₂ := by
  classical
  constructor
  · intro h w hw
    have hmem : ((0, w.length) : ℕ × ℕ) ∈ answers L₁ (pathFrom 0 w) :=
      mem_answers.2 ⟨w, hw, by simpa using reach_pathFrom 0 w⟩
    obtain ⟨v, hv, hr⟩ := mem_answers.1 (h (pathFrom 0 w) hmem)
    have hvw : v = w := by
      simpa using eq_drop_of_reach_pathFrom hr (Nat.zero_le _) (by simp)
    rwa [hvw] at hv
  · intro h E p hp
    obtain ⟨w, hw, hr⟩ := mem_answers.1 hp
    exact mem_answers.2 ⟨w, h hw, hr⟩

end Cslib.Databases.RegularPathQueries
