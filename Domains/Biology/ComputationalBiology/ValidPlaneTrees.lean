/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.WellFounded

/-!
# Valid plane trees and local moves

Black, Drellich and Tymoczko model an RNA secondary structure by a plane tree with `n` edges
whose `2n` half-edges are labelled `1, …, 2n` counterclockwise from the root, and its primary
sequence by a word `P = p₁ ⋯ p_{2n}` over a complementary alphabet: a set of letters with an
involution `B ↦ B̄` without fixed points. A plane tree is `P`-valid when the two half-edges
`i < j` of every edge `e(i, j)` carry complementary letters.

As in Remark 3.1 of the source, a plane tree is handled through its edge set: the pairs
`(i, j)` of its edges `e(i, j)`, which form a noncrossing perfect matching of `{1, …, 2n}`
(`IsPlaneTree`). A word is a function `P : ℕ → α` with `p_k = P k`. A local move of type 1
replaces two adjacent edges `e(i, j)`, `e(i', j')`, `i < j < i' < j'`, by `e(i, j')`,
`e(j, i')`; a local move of type 2 is the reverse replacement. In the Lean encoding, two such
edges `e(i, j)`, `e(i', j')` are adjacent when the same pairs enclose both, and `e(i, j')`,
`e(j, i')` are adjacent when no pair lies strictly between them.

The greedy algorithm reads `P` from left to right with a stack, popping the top letter when it
is the complement of the letter read and pushing the letter read otherwise; the pairs of
positions it pops form the greedy tree `T₀` (`greedyTree`). The graph `𝒢_P` on the set
`𝒱(P)` of `P`-valid plane trees joins two trees related by a local move (`localMoveGraph`),
and `𝒢_P⁺` directs its edges along type 2 moves (`ValidType2Move`). The total distance
`d_T = ∑_{v ∈ T} dist(v, v₀)` of a tree to its root `v₀` is `totalDistance`.

## Main definitions

* `ComplementaryAlphabet`: an involution without fixed points on the letters.
* `IsPlaneTree`, `IsValid`, `validTrees`: edge sets of plane trees, `P`-validity, `𝒱(P)`.
* `IsType1Move`, `IsType2Move`: the local moves of the source's Definition 2.2.
* `localMoveGraph`, `ValidType2Move`: the graph `𝒢_P` and the arrows of `𝒢_P⁺`.
* `greedyStep`, `greedyRun`, `greedyTree`: the greedy algorithm and the greedy tree `T₀`.
* `totalDistance`: the total distance `d_T`.

## Main results

Throughout, `A` is a complementary alphabet on `α`, a type with decidable equality for the
greedy algorithm, `P : ℕ → α` is a word whose letters
`P 1, …, P (2n)` are read, and `n` is the number of edges.

* `IsPlaneTree.type2Result`: for an edge set of a plane tree containing `(i, j')` and
  `(j, i')`, `i < j < i' < j'`, with no pair strictly between them, the type 2 replacement is
  again the edge set of a plane tree.
* `isValid_type1Result_iff`, `isValid_type2Result_iff` (Proposition 2.7): for a `P`-valid
  edge set, the replacement of a local move is `P`-valid exactly when `p_i = p_{i'} = B` and
  `p_j = p_{j'} = B̄` for some letter `B`.
* `two_mul_totalDistance`, `totalDistance_type2Result_lt`: for the edge set of a plane tree,
  twice the total distance is `∑_{(i, j)} (j + 1 - i)`, and a type 2 move of such an edge
  set lowers it.
* `greedyRun_fst_eq_nil` and `greedyTree_mem_validTrees` (Theorem 3.4): if `𝒱(P)` is
  nonempty, the greedy algorithm ends with an empty stack and `T₀ ∈ 𝒱(P)`.
* `greedyTree_not_validType2Move` (Corollary 3.5): if `𝒱(P)` is nonempty, no valid type 2
  move starts at `T₀`.
* `exists_validType2Move_of_ne_greedyTree` (Theorem 3.6): every `T ∈ 𝒱(P)` other than `T₀`
  admits a valid type 2 move.
* `localMoveGraph_preconnected` (Theorem 3.7): any two trees of `𝒱(P)` are joined by a path
  in `𝒢_P`.
* `forall_not_validType2Move_iff` (Corollary 3.8): a tree of `𝒱(P)` is a sink of `𝒢_P⁺`
  exactly when it is `T₀`.
* `not_transGen_validType2Move` and `reflTransGen_validType2Move_greedyTree`
  (Corollary 3.10): `𝒢_P⁺` has no directed cycle, and type 2 moves lead from every
  `T ∈ 𝒱(P)` to `T₀`.
* `forall_totalDistance_le_iff` (Corollary 3.11): a tree of `𝒱(P)` has the least total
  distance among the trees of `𝒱(P)` exactly when it is `T₀`.

## References

* F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA
  secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Sections 2
  and 3; numbering from that version.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ValidPlaneTrees

variable {α : Type*}

/-- **Complementary alphabet.** A complementary alphabet on `α` is a map `compl : α → α`,
`B ↦ B̄`, with `compl (compl B) = B` and `compl B ≠ B` for every letter `B`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.3. -/
structure ComplementaryAlphabet (α : Type*) where
  /-- The complement `B̄` of a letter `B`. -/
  compl : α → α
  /-- `compl (compl B) = B`. -/
  compl_compl : ∀ B, compl (compl B) = B
  /-- `compl B ≠ B`. -/
  compl_ne : ∀ B, compl B ≠ B

/-- **Edge set of a plane tree with `n` edges.** Following Remark 3.1 of the source, a plane
tree with `n` edges is recorded by the pairs `(i, j)` of its edges `e(i, j)`, the half-edges
being labelled `1, …, 2n` counterclockwise from the root. `IsPlaneTree n S` says that `S` is
a noncrossing perfect matching of `{1, …, 2n}`:

* every pair `(i, j) ∈ S` has `1 ≤ i < j ≤ 2n`;
* every `k` with `1 ≤ k ≤ 2n` is an entry of a pair of `S`;
* two pairs of `S` that share an entry are equal;
* no pairs `(i, j)` and `(i', j')` of `S` have `i < i' < j < j'`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Section 2
and Remark 3.1. -/
structure IsPlaneTree (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop where
  /-- Every pair `(i, j)` has `1 ≤ i < j ≤ 2n`. -/
  bounds : ∀ e ∈ S, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 2 * n
  /-- Every `k ∈ {1, …, 2n}` is an entry of a pair. -/
  covers : ∀ k ∈ Finset.Icc 1 (2 * n), ∃ e ∈ S, e.1 = k ∨ e.2 = k
  /-- Pairs sharing an entry are equal. -/
  disjoint : ∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f
  /-- No two pairs cross. -/
  noncrossing : ∀ e ∈ S, ∀ f ∈ S, ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)

/-- **`P`-valid edge set.** For a word `P` over a complementary alphabet `A`, with letters
`p_k = P k`, an edge set `S` is `P`-valid when `p_j = p̄_i`, that is
`P j = A.compl (P i)`, for every pair `(i, j) ∈ S`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.4. -/
def IsValid (A : ComplementaryAlphabet α) (P : ℕ → α) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ e ∈ S, P e.2 = A.compl (P e.1)

/-- **The set `𝒱(P)` of `P`-valid plane trees.** `validTrees A P n` is the set of edge sets
`S` with `IsPlaneTree n S` and `IsValid A P S`, for the word `p₁ ⋯ p_{2n}` with
`p_k = P k`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.4. -/
def validTrees (A : ComplementaryAlphabet α) (P : ℕ → α) (n : ℕ) : Set (Finset (ℕ × ℕ)) :=
  {S | IsPlaneTree n S ∧ IsValid A P S}

/-- **Replacement of a type 1 local move.** `type1Result S i j i' j'` replaces the pairs
`(i, j)` and `(i', j')` of `S` by `(i, j')` and `(j, i')`: it is
`insert (i, j') (insert (j, i') ((S.erase (i, j)).erase (i', j')))`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.2. -/
def type1Result (S : Finset (ℕ × ℕ)) (i j i' j' : ℕ) : Finset (ℕ × ℕ) :=
  insert (i, j') (insert (j, i') ((S.erase (i, j)).erase (i', j')))

/-- **Replacement of a type 2 local move.** `type2Result S i j i' j'` replaces the pairs
`(i, j')` and `(j, i')` of `S` by `(i, j)` and `(i', j')`: it is
`insert (i, j) (insert (i', j') ((S.erase (i, j')).erase (j, i')))`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.2. -/
def type2Result (S : Finset (ℕ × ℕ)) (i j i' j' : ℕ) : Finset (ℕ × ℕ) :=
  insert (i, j) (insert (i', j') ((S.erase (i, j')).erase (j, i')))

/-- **Local move of type 1.** `IsType1Move S S'` holds when there are `i < j < i' < j'` with
`(i, j) ∈ S` and `(i', j') ∈ S` such that a pair `(a, b) ∈ S` has `a < i` and `j < b`
exactly when it has `a < i'` and `j' < b`, and `S' = type1Result S i j i' j'`. Lean
convention: the source's condition that the edges `e(i, j)` and `e(i', j')` be adjacent is
written as this condition on enclosing pairs.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.2. -/
def IsType1Move (S S' : Finset (ℕ × ℕ)) : Prop :=
  ∃ i j i' j', i < j ∧ j < i' ∧ i' < j' ∧ (i, j) ∈ S ∧ (i', j') ∈ S ∧
    (∀ e ∈ S, (e.1 < i ∧ j < e.2) ↔ (e.1 < i' ∧ j' < e.2)) ∧ S' = type1Result S i j i' j'

/-- **Local move of type 2.** `IsType2Move S S'` holds when there are `i < j < i' < j'` with
`(i, j') ∈ S` and `(j, i') ∈ S` such that no pair `(a, b) ∈ S` has `i < a < j` and
`i' < b < j'`, and `S' = type2Result S i j i' j'`. Lean convention: the source's condition
that the edges `e(i, j')` and `e(j, i')` be adjacent is written as this condition.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.2. -/
def IsType2Move (S S' : Finset (ℕ × ℕ)) : Prop :=
  ∃ i j i' j', i < j ∧ j < i' ∧ i' < j' ∧ (i, j') ∈ S ∧ (j, i') ∈ S ∧
    (∀ e ∈ S, ¬ (i < e.1 ∧ e.1 < j ∧ i' < e.2 ∧ e.2 < j')) ∧ S' = type2Result S i j i' j'

/-- **The graph `𝒢_P` of valid local moves.** `localMoveGraph A P n` is the simple graph on
`validTrees A P n` built by `SimpleGraph.fromRel` from the relation "`IsType1Move S T` or
`IsType2Move S T`": two trees `S ≠ T` of `𝒱(P)` are adjacent when a local move of type 1 or 2
leads from one to the other. A local move between two trees of `𝒱(P)` is valid in the sense
of Definition 2.5.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.5 and Proposition 2.10. -/
def localMoveGraph (A : ComplementaryAlphabet α) (P : ℕ → α) (n : ℕ) :
    SimpleGraph (validTrees A P n) :=
  SimpleGraph.fromRel fun S T => IsType1Move S.1 T.1 ∨ IsType2Move S.1 T.1

/-- **Arrows of `𝒢_P⁺`.** `ValidType2Move A P n S T` holds when `S ∈ validTrees A P n`,
`T ∈ validTrees A P n` and `IsType2Move S T`: a valid local move of type 2 from `S` to `T`,
an arrow `S → T` of the directed graph `𝒢_P⁺`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.5 and Corollary 3.8. -/
def ValidType2Move (A : ComplementaryAlphabet α) (P : ℕ → α) (n : ℕ)
    (S T : Finset (ℕ × ℕ)) : Prop :=
  S ∈ validTrees A P n ∧ T ∈ validTrees A P n ∧ IsType2Move S T

/-- **Total distance to the root.** For an edge set `S`,
`totalDistance S = ∑_{(i, j) ∈ S} #{(a, b) ∈ S | a ≤ i ∧ j ≤ b}`. Lean convention: the
source's `d_T = ∑_{v ∈ T} dist(v, v₀)` is written over edges, the term of `e(i, j)` counting
the edges `e(a, b)` with `a ≤ i` and `j ≤ b`, read as the edges on the path from the root
`v₀` to the lower vertex of `e(i, j)`; the root itself adds `0`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), proof of
Corollary 3.10 and Corollary 3.11. -/
def totalDistance (S : Finset (ℕ × ℕ)) : ℕ :=
  ∑ e ∈ S, (S.filter fun f => f.1 ≤ e.1 ∧ e.2 ≤ f.2).card

/-- **One step of the greedy algorithm.** The state is a stack of positions, head first, with
the set of pairs recorded so far. Reading position `k`: if the stack has top `t` with
`P t = A.compl (P k)`, that is, the letter on top is the complement of `p_k`, then `t` is
popped and `(t, k)` is recorded; otherwise `k` is pushed, in particular when the stack is
empty.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 3.2. -/
def greedyStep [DecidableEq α] (A : ComplementaryAlphabet α) (P : ℕ → α) :
    List ℕ × Finset (ℕ × ℕ) → ℕ → List ℕ × Finset (ℕ × ℕ)
  | (t :: rest, E), k =>
    if P t = A.compl (P k) then (rest, insert (t, k) E) else (k :: t :: rest, E)
  | ([], E), k => ([k], E)

/-- **The greedy algorithm.** `greedyRun A P k` is the state after reading `p₁ ⋯ p_k`:
`greedyRun A P 0 = ([], ∅)` and `greedyRun A P (k + 1)` is
`greedyStep A P (greedyRun A P k) (k + 1)`. The source's first step, pushing `p₁`, is the
empty-stack case of `greedyStep`. The stack holds positions; the source's stack of letters
is its image under `P`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 3.2. -/
def greedyRun [DecidableEq α] (A : ComplementaryAlphabet α) (P : ℕ → α) :
    ℕ → List ℕ × Finset (ℕ × ℕ)
  | 0 => ([], ∅)
  | k + 1 => greedyStep A P (greedyRun A P k) (k + 1)

/-- **The greedy tree `T₀`.** `greedyTree A P n` is `(greedyRun A P (2 * n)).2`, the set
`E(P)` of pairs `(i, j)` such that the greedy algorithm on `p₁ ⋯ p_{2n}` pops `p_i` at step
`j`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 3.2 and Section 3. -/
def greedyTree [DecidableEq α] (A : ComplementaryAlphabet α) (P : ℕ → α) (n : ℕ) : Finset (ℕ × ℕ) :=
  (greedyRun A P (2 * n)).2

variable {A : ComplementaryAlphabet α} {P : ℕ → α} {n : ℕ} {S : Finset (ℕ × ℕ)}

private theorem pt_lt (hS : IsPlaneTree n S) {a b : ℕ} (h : (a, b) ∈ S) :
    1 ≤ a ∧ a < b ∧ b ≤ 2 * n :=
  hS.bounds _ h

private theorem pt_eq (hS : IsPlaneTree n S) {a b c d : ℕ} (h₁ : (a, b) ∈ S) (h₂ : (c, d) ∈ S)
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) : a = c ∧ b = d := by
  simpa using hS.disjoint _ h₁ _ h₂ h

private theorem pt_two (hS : IsPlaneTree n S) {a b c d : ℕ} (h₁ : (a, b) ∈ S) (h₂ : (c, d) ∈ S)
    (hne : ¬ (a = c ∧ b = d)) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ ¬ (a < c ∧ c < b ∧ b < d) ∧ ¬ (c < a ∧ a < d ∧ d < b) := by
  have hd : (a = c ∨ a = d ∨ b = c ∨ b = d) → False := fun h => hne (pt_eq hS h₁ h₂ h)
  exact ⟨fun h => hd (Or.inl h), fun h => hd (Or.inr (Or.inl h)),
    fun h => hd (Or.inr (Or.inr (Or.inl h))), fun h => hd (Or.inr (Or.inr (Or.inr h))),
    hS.noncrossing _ h₁ _ h₂, hS.noncrossing _ h₂ _ h₁⟩

private theorem mem_type2Result {i j i' j' a b : ℕ} :
    (a, b) ∈ type2Result S i j i' j' ↔ (a = i ∧ b = j) ∨ (a = i' ∧ b = j') ∨
      (¬ (a = j ∧ b = i') ∧ ¬ (a = i ∧ b = j') ∧ (a, b) ∈ S) := by
  simp only [type2Result, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, ne_eq]

/-- **A type 2 move turns a plane tree into a plane tree.** Let `S` be the edge set of a plane
tree with `n` edges, `IsPlaneTree n S`, and let `i < j < i' < j'` be naturals with
`(i, j') ∈ S` and `(j, i') ∈ S` such that no pair `(a, b) ∈ S` has `i < a < j` and
`i' < b < j'`. Then `type2Result S i j i' j'` is again the edge set of a plane tree with `n`
edges.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Definition 2.2. -/
theorem IsPlaneTree.type2Result {i j i' j' : ℕ} (hS : IsPlaneTree n S) (hij : i < j)
    (hjj : j < i') (hii : i' < j') (h₁ : (i, j') ∈ S) (h₂ : (j, i') ∈ S)
    (hadj : ∀ e ∈ S, ¬ (i < e.1 ∧ e.1 < j ∧ i' < e.2 ∧ e.2 < j')) :
    IsPlaneTree n (ValidPlaneTrees.type2Result S i j i' j') := by
  have b₁ := pt_lt hS h₁
  have b₂ := pt_lt hS h₂
  have old : ∀ a b, (a, b) ∈ S → ¬ (a = j ∧ b = i') → ¬ (a = i ∧ b = j') →
      1 ≤ a ∧ a < b ∧ b ≤ 2 * n ∧ a ≠ i ∧ a ≠ j' ∧ b ≠ i ∧ b ≠ j' ∧ a ≠ j ∧ a ≠ i' ∧
      b ≠ j ∧ b ≠ i' ∧ ¬ (a < i ∧ i < b ∧ b < j') ∧ ¬ (i < a ∧ a < j' ∧ j' < b) ∧
      ¬ (a < j ∧ j < b ∧ b < i') ∧ ¬ (j < a ∧ a < i' ∧ i' < b) ∧
      ¬ (i < a ∧ a < j ∧ i' < b ∧ b < j') := by
    intro a b h hn₂ hn₁
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := pt_two hS h h₁ hn₁
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := pt_two hS h h₂ hn₂
    exact ⟨(pt_lt hS h).1, (pt_lt hS h).2.1, (pt_lt hS h).2.2, x1, x2, x3, x4, y1, y2, y3, y4,
      x5, x6, y5, y6, hadj _ h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    rcases mem_type2Result.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, h⟩
    · dsimp only; omega
    · dsimp only; omega
    · exact hS.bounds _ h
  · intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hk₁ : k = i ∨ k = j
    · refine ⟨(i, j), mem_type2Result.2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
      dsimp only; omega
    by_cases hk₂ : k = i' ∨ k = j'
    · refine ⟨(i', j'), mem_type2Result.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      dsimp only; omega
    obtain ⟨⟨a, b⟩, h, hab⟩ := hS.covers k (Finset.mem_Icc.2 hk)
    dsimp only at hab
    refine ⟨(a, b), mem_type2Result.2 (Or.inr (Or.inr ⟨?_, ?_, h⟩)), hab⟩ <;> omega
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' hs
    dsimp only at hs
    rcases mem_type2Result.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hn₂, hn₁, hm⟩ <;>
    rcases mem_type2Result.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hn₂', hn₁', hm'⟩
    all_goals first
      | rfl
      | (exfalso; omega)
      | exact hS.disjoint _ hm _ hm' hs
      | (have := old _ _ hm hn₂ hn₁; exfalso; omega)
      | (have := old _ _ hm' hn₂' hn₁'; exfalso; omega)
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h'
    dsimp only
    rcases mem_type2Result.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hn₂, hn₁, hm⟩ <;>
    rcases mem_type2Result.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hn₂', hn₁', hm'⟩
    all_goals first
      | omega
      | exact hS.noncrossing _ hm _ hm'
      | (have := old _ _ hm hn₂ hn₁; omega)
      | (have := old _ _ hm' hn₂' hn₁'; omega)

/-- **Letter condition for a valid local move of type 1.** Let `A` be a complementary alphabet,
`P` a word and `S` a `P`-valid edge set with `(i, j) ∈ S` and `(i', j') ∈ S`. Then the
replacement `type1Result S i j i' j'` is `P`-valid if and only if there is a letter `B` with
`p_i = p_{i'} = B` and `p_j = p_{j'} = B̄`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Proposition 2.7. -/
theorem isValid_type1Result_iff {i j i' j' : ℕ} (hv : IsValid A P S) (h₁ : (i, j) ∈ S)
    (h₂ : (i', j') ∈ S) :
    IsValid A P (type1Result S i j i' j') ↔
      ∃ B, P i = B ∧ P i' = B ∧ P j = A.compl B ∧ P j' = A.compl B := by
  have v₁ := hv _ h₁
  have v₂ := hv _ h₂
  dsimp only at v₁ v₂
  constructor
  · intro h
    have w₁ := h (i, j') (by simp [type1Result])
    have w₂ := h (j, i') (by simp [type1Result])
    dsimp only at w₁ w₂
    refine ⟨P i, rfl, ?_, v₁, w₁⟩
    rw [w₂, v₁, A.compl_compl]
  · rintro ⟨B, rfl, hi', hj, hj'⟩ ⟨a, b⟩ h
    simp only [type1Result, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, h⟩
    · exact hj'
    · simp only [hi', hj, A.compl_compl]
    · exact hv _ h

/-- **Letter condition for a valid local move of type 2.** Let `A` be a complementary alphabet,
`P` a word and `S` a `P`-valid edge set with `(i, j') ∈ S` and `(j, i') ∈ S`. Then the
replacement `type2Result S i j i' j'` is `P`-valid if and only if there is a letter `B` with
`p_i = p_{i'} = B` and `p_j = p_{j'} = B̄`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Proposition 2.7. -/
theorem isValid_type2Result_iff {i j i' j' : ℕ} (hv : IsValid A P S) (h₁ : (i, j') ∈ S)
    (h₂ : (j, i') ∈ S) :
    IsValid A P (type2Result S i j i' j') ↔
      ∃ B, P i = B ∧ P i' = B ∧ P j = A.compl B ∧ P j' = A.compl B := by
  have v₁ := hv _ h₁
  have v₂ := hv _ h₂
  dsimp only at v₁ v₂
  constructor
  · intro h
    have w₁ := h (i, j) (by simp [type2Result])
    have w₂ := h (i', j') (by simp [type2Result])
    dsimp only at w₁ w₂
    refine ⟨P i, rfl, ?_, w₁, v₁⟩
    rw [v₂, w₁, A.compl_compl]
  · rintro ⟨B, rfl, hi', hj, hj'⟩ ⟨a, b⟩ h
    rcases mem_type2Result.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, h⟩
    · exact hj
    · simp only [hi', hj']
    · exact hv _ h

private theorem card_inside (hS : IsPlaneTree n S) {f : ℕ × ℕ} (hf : f ∈ S) :
    2 * (S.filter fun e => f.1 ≤ e.1 ∧ e.2 ≤ f.2).card = f.2 + 1 - f.1 := by
  obtain ⟨c, d⟩ := f
  dsimp only
  have hcd := pt_lt hS hf
  have hU : (S.filter fun e => c ≤ e.1 ∧ e.2 ≤ d).biUnion (fun e => ({e.1, e.2} : Finset ℕ)) =
      Finset.Icc c d := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h, h1, h2⟩, hk⟩
      have := pt_lt hS h
      dsimp only at h1 h2 hk
      omega
    · rintro ⟨hk1, hk2⟩
      obtain ⟨⟨a, b⟩, h, hab⟩ := hS.covers k (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      refine ⟨(a, b), ⟨h, ?_⟩, ?_⟩
      · by_cases he : a = c ∧ b = d
        · dsimp only; omega
        · have := pt_two hS h hf he
          have := pt_lt hS h
          dsimp only at hab ⊢
          omega
      · dsimp only at hab ⊢; omega
  have hcard := congrArg Finset.card hU
  rw [Finset.card_biUnion, Nat.card_Icc] at hcard
  · rw [← hcard, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul,
      mul_comm]
    rintro ⟨a, b⟩ he
    have := pt_lt hS (Finset.mem_filter.1 he).1
    exact Finset.card_pair (by dsimp only; omega)
  · rintro ⟨a, b⟩ ha ⟨a', b'⟩ hb hne
    rw [Finset.mem_coe] at ha hb
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
    have := pt_two hS (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1
      (by rintro ⟨rfl, rfl⟩; exact hne rfl)
    omega

/-- **Total distance as a sum of edge lengths.** For the edge set `S` of a plane tree with `n`
edges, `IsPlaneTree n S`, twice the total distance is `∑_{(i, j) ∈ S} (j + 1 - i)`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), proof of
Corollary 3.10 (total distance `d_T`). -/
theorem two_mul_totalDistance (hS : IsPlaneTree n S) :
    2 * totalDistance S = ∑ e ∈ S, (e.2 + 1 - e.1) := by
  have h : totalDistance S = ∑ f ∈ S, (S.filter fun e => f.1 ≤ e.1 ∧ e.2 ≤ f.2).card := by
    simp only [totalDistance, Finset.card_filter]
    exact Finset.sum_comm
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f hf => card_inside hS hf

/-- **A type 2 move lowers the total distance.** Let `S` be the edge set of a plane tree with
`n` edges and let `i < j < i' < j'` be naturals with `(i, j') ∈ S` and `(j, i') ∈ S` such that
no pair `(a, b) ∈ S` has `i < a < j` and `i' < b < j'`. Then
`totalDistance (type2Result S i j i' j') < totalDistance S`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), proof of
Corollary 3.10. -/
theorem totalDistance_type2Result_lt {i j i' j' : ℕ} (hS : IsPlaneTree n S) (hij : i < j)
    (hjj : j < i') (hii : i' < j') (h₁ : (i, j') ∈ S) (h₂ : (j, i') ∈ S)
    (hadj : ∀ e ∈ S, ¬ (i < e.1 ∧ e.1 < j ∧ i' < e.2 ∧ e.2 < j')) :
    totalDistance (type2Result S i j i' j') < totalDistance S := by
  have e₁ := two_mul_totalDistance hS
  have e₂ := two_mul_totalDistance (hS.type2Result hij hjj hii h₁ h₂ hadj)
  have h₂' : (j, i') ∈ S.erase (i, j') := Finset.mem_erase.2 ⟨by simp; omega, h₂⟩
  have hS_eq : ∑ e ∈ S, (e.2 + 1 - e.1) = (j' + 1 - i) + ((i' + 1 - j) +
      ∑ e ∈ (S.erase (i, j')).erase (j, i'), (e.2 + 1 - e.1)) := by
    rw [← Finset.add_sum_erase _ _ h₁, ← Finset.add_sum_erase _ _ h₂']
  have hn₁ : (i', j') ∉ (S.erase (i, j')).erase (j, i') := by
    intro h
    have := pt_eq hS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) h₁
      (Or.inr (Or.inr (Or.inr rfl)))
    omega
  have hn₂ : (i, j) ∉ insert (i', j') ((S.erase (i, j')).erase (j, i')) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by simp; omega, fun h => ?_⟩
    have := pt_eq hS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) h₁ (Or.inl rfl)
    omega
  have hS'_eq : ∑ e ∈ ValidPlaneTrees.type2Result S i j i' j', (e.2 + 1 - e.1) =
      (j + 1 - i) + ((j' + 1 - i') + ∑ e ∈ (S.erase (i, j')).erase (j, i'), (e.2 + 1 - e.1)) := by
    rw [ValidPlaneTrees.type2Result, Finset.sum_insert hn₂, Finset.sum_insert hn₁]
  omega

/-- **A valid type 2 move lowers the total distance.** If `ValidType2Move A P n S T`, then
`totalDistance T < totalDistance S`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), proof of
Corollary 3.10. -/
theorem ValidType2Move.totalDistance_lt {T : Finset (ℕ × ℕ)} (h : ValidType2Move A P n S T) :
    totalDistance T < totalDistance S := by
  obtain ⟨hS, -, i, j, i', j', hij, hjj, hii, h₁, h₂, hadj, rfl⟩ := h
  exact totalDistance_type2Result_lt hS.1 hij hjj hii h₁ h₂ hadj

private theorem transGen_lt {S T : Finset (ℕ × ℕ)}
    (h : Relation.TransGen (ValidType2Move A P n) S T) : totalDistance T < totalDistance S := by
  induction h with
  | single h => exact h.totalDistance_lt
  | tail _ h ih => exact h.totalDistance_lt.trans ih

private theorem reflTransGen_le {S T : Finset (ℕ × ℕ)}
    (h : Relation.ReflTransGen (ValidType2Move A P n) S T) :
    totalDistance T ≤ totalDistance S := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact h.totalDistance_lt.le.trans ih

/-- **`𝒢_P⁺` has no directed cycle.** Let `A` be a complementary alphabet, `P` a word and `n` a
natural. No nonempty chain of valid type 2 moves leads from an edge set `S` back to `S`:
`Relation.TransGen (ValidType2Move A P n) S S` fails.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Corollary 3.10. -/
theorem not_transGen_validType2Move (S : Finset (ℕ × ℕ)) :
    ¬ Relation.TransGen (ValidType2Move A P n) S S :=
  fun h => lt_irrefl _ (transGen_lt h)

private theorem exists_noMove (hne : (validTrees A P n).Nonempty) :
    ∃ S ∈ validTrees A P n, ∀ T, ¬ ValidType2Move A P n S T := by
  obtain ⟨S, hS, hmin⟩ := (InvImage.wf totalDistance wellFounded_lt).has_min _ hne
  exact ⟨S, hS, fun T h => hmin T h.2.1 h.totalDistance_lt⟩

variable [DecidableEq α]

private def Opens (S : Finset (ℕ × ℕ)) (k x : ℕ) : Prop := x ≤ k ∧ ∃ y, k < y ∧ (x, y) ∈ S

private theorem greedyRun_succ (k : ℕ) :
    greedyRun A P (k + 1) = greedyStep A P (greedyRun A P k) (k + 1) := rfl

private theorem run_spec (hS : IsPlaneTree n S) (hv : IsValid A P S)
    (hno : ∀ T, ¬ ValidType2Move A P n S T) :
    ∀ k ≤ 2 * n, (greedyRun A P k).1.Pairwise (· > ·) ∧
      (∀ x, x ∈ (greedyRun A P k).1 ↔ Opens S k x) ∧
      (greedyRun A P k).2 = S.filter (fun e => e.2 ≤ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨List.Pairwise.nil, fun x => ?_, ?_⟩
    · simp only [greedyRun, List.not_mem_nil, false_iff]
      rintro ⟨hx, y, hy, h⟩
      have := pt_lt hS h
      omega
    · ext ⟨a, b⟩
      simp only [greedyRun, Finset.notMem_empty, false_iff, Finset.mem_filter, not_and]
      intro h
      have := pt_lt hS h
      omega
  | succ k ih =>
    intro hk
    obtain ⟨hpw, hmem, hE⟩ := ih (by omega)
    rw [greedyRun_succ]
    generalize greedyRun A P k = g at hpw hmem hE
    obtain ⟨st, E⟩ := g
    dsimp only at hpw hmem hE
    subst hE
    obtain ⟨⟨a, b⟩, hab, hk'⟩ := hS.covers (k + 1) (Finset.mem_Icc.2 ⟨by omega, hk⟩)
    dsimp only at hk'
    rcases hk' with rfl | rfl
    · -- Position `k + 1` opens the pair `(k + 1, b)`.
      have hb := pt_lt hS hab
      have push_ok : (((k + 1) :: st).Pairwise (· > ·) ∧
          (∀ x, x ∈ (k + 1) :: st ↔ Opens S (k + 1) x) ∧
          S.filter (fun e => e.2 ≤ k) = S.filter (fun e => e.2 ≤ (k + 1))) := by
        refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, hpw⟩, fun x => ?_, ?_⟩
        · have := ((hmem x).1 hx).1
          omega
        · rw [List.mem_cons]
          constructor
          · rintro (rfl | hx)
            · exact ⟨le_rfl, b, by omega, hab⟩
            · obtain ⟨hx1, y, hy, hxy⟩ := (hmem x).1 hx
              refine ⟨by omega, y, ?_, hxy⟩
              by_contra hy'
              have := pt_eq hS hxy hab (Or.inr (Or.inr (Or.inl (by omega))))
              omega
          · rintro ⟨hx1, y, hy, hxy⟩
            by_cases hxa : x = (k + 1)
            · exact Or.inl hxa
            · exact Or.inr ((hmem x).2 ⟨by omega, y, by omega, hxy⟩)
        · ext ⟨c, d⟩
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h, hd⟩
            exact ⟨h, by omega⟩
          · rintro ⟨h, hd⟩
            refine ⟨h, ?_⟩
            by_contra hd'
            have := pt_eq hS h hab (Or.inr (Or.inr (Or.inl (by omega))))
            omega
      cases st with
      | nil => exact push_ok
      | cons t rest =>
        simp only [greedyStep]
        split_ifs with hc
        · exfalso
          obtain ⟨ht, jt, hjt, htj⟩ := (hmem t).1 List.mem_cons_self
          have hjt' : (k + 1) < jt := by
            by_contra hjt'
            have := pt_eq hS htj hab (Or.inr (Or.inr (Or.inl (by omega))))
            omega
          have hne : ¬ ((k + 1) = t ∧ b = jt) := by omega
          obtain ⟨-, -, -, hbj, -, hnc⟩ := pt_two hS hab htj hne
          have hbjt : b < jt := by omega
          have hadj : ∀ e ∈ S, ¬ (t < e.1 ∧ e.1 < (k + 1) ∧ b < e.2 ∧ e.2 < jt) := by
            rintro ⟨x, y⟩ hxy ⟨h1, h2, h3, h4⟩
            dsimp only at h1 h2 h3 h4
            have hx := (hmem x).2 ⟨by omega, y, by omega, hxy⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · have := (List.pairwise_cons.1 hpw).1 x hx
              omega
          have hva := hv _ hab
          have hvt := hv _ htj
          dsimp only at hva hvt
          have hca : P (k + 1) = A.compl (P t) := by rw [hc, A.compl_compl]
          refine hno (type2Result S t (k + 1) b jt) ⟨⟨hS, hv⟩, ⟨hS.type2Result (by omega) hb.2.1
            hbjt htj hab hadj, (isValid_type2Result_iff hv htj hab).2
            ⟨P t, rfl, ?_, hca, hvt⟩⟩, t, (k + 1), b, jt, by omega, hb.2.1, hbjt, htj, hab, hadj,
            rfl⟩
          rw [hva, ← hc]
        · exact push_ok
    · -- Position `k + 1` closes the pair `(a, k + 1)`.
      have ha := pt_lt hS hab
      have hao : a ∈ st := (hmem a).2 ⟨by omega, (k + 1), by omega, hab⟩
      cases st with
      | nil => simp at hao
      | cons t rest =>
        have hta : t = a := by
          rcases List.mem_cons.1 hao with h | h
          · exact h.symm
          · exfalso
            have hlt := (List.pairwise_cons.1 hpw).1 a h
            obtain ⟨ht, jt, hjt, htj⟩ := (hmem t).1 List.mem_cons_self
            have hne : ¬ (a = t ∧ (k + 1) = jt) := by omega
            obtain ⟨-, -, -, hbj, hnc, -⟩ := pt_two hS hab htj hne
            omega
        subst hta
        have hva := hv _ hab
        dsimp only at hva
        have hc : P t = A.compl (P (k + 1)) := by rw [hva, A.compl_compl]
        simp only [greedyStep, hc, ↓reduceIte]
        refine ⟨(List.pairwise_cons.1 hpw).2, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_⟩
        · have hlt := (List.pairwise_cons.1 hpw).1 x hx
          obtain ⟨hx1, y, hy, hxy⟩ := (hmem x).1 (List.mem_cons_of_mem _ hx)
          refine ⟨by omega, y, ?_, hxy⟩
          by_contra hy'
          have := pt_eq hS hxy hab (Or.inr (Or.inr (Or.inr (by omega))))
          omega
        · obtain ⟨hx1, y, hy, hxy⟩ := hx
          have hxb : x ≠ (k + 1) := by
            intro hxb
            have := pt_eq hS hxy hab (Or.inr (Or.inl hxb))
            omega
          rcases List.mem_cons.1 ((hmem x).2 ⟨by omega, y, by omega, hxy⟩) with rfl | h
          · have := pt_eq hS hxy hab (Or.inl rfl)
            omega
          · exact h
        · ext ⟨c, d⟩
          simp only [Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨h, hd⟩)
            · exact ⟨hab, le_rfl⟩
            · exact ⟨h, by omega⟩
          · rintro ⟨h, hd⟩
            by_cases hdb : d = (k + 1)
            · exact Or.inl (pt_eq hS h hab (Or.inr (Or.inr (Or.inr hdb))))
            · exact Or.inr ⟨h, by omega⟩

private theorem eq_of_noMove (hS : IsPlaneTree n S) (hv : IsValid A P S)
    (hno : ∀ T, ¬ ValidType2Move A P n S T) :
    (greedyRun A P (2 * n)).1 = [] ∧ greedyTree A P n = S := by
  obtain ⟨-, hmem, hE⟩ := run_spec hS hv hno (2 * n) le_rfl
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_, ?_⟩
  · obtain ⟨-, y, hy, h⟩ := (hmem x).1 hx
    have := pt_lt hS h
    omega
  · rw [greedyTree, hE]
    exact Finset.filter_true_of_mem fun e he => (hS.bounds e he).2.2

/-- **The greedy algorithm ends with an empty stack.** Let `A` be a complementary alphabet on
a type `α` with decidable equality, `P` a word and `n` a natural such that some `P`-valid
plane tree with `n` edges exists, that is, `validTrees A P n` is nonempty. Then the greedy
algorithm on `p₁ ⋯ p_{2n}` ends with an empty stack: `(greedyRun A P (2 * n)).1 = []`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Theorem 3.4. -/
theorem greedyRun_fst_eq_nil (hne : (validTrees A P n).Nonempty) :
    (greedyRun A P (2 * n)).1 = [] := by
  obtain ⟨S, hS, hno⟩ := exists_noMove hne
  exact (eq_of_noMove hS.1 hS.2 hno).1

/-- **The greedy tree is a valid plane tree.** Let `A` be a complementary alphabet on a type
`α` with decidable equality, `P` a word and `n` a natural such that `validTrees A P n` is
nonempty. Then the pairs recorded by the
greedy algorithm on `p₁ ⋯ p_{2n}` form a `P`-valid plane tree with `n` edges:
`greedyTree A P n ∈ validTrees A P n`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Theorem 3.4. -/
theorem greedyTree_mem_validTrees (hne : (validTrees A P n).Nonempty) :
    greedyTree A P n ∈ validTrees A P n := by
  obtain ⟨S, hS, hno⟩ := exists_noMove hne
  rw [(eq_of_noMove hS.1 hS.2 hno).2]
  exact hS

/-- **Trees without a valid type 2 move are greedy.** Let `A` be a complementary alphabet on a type
`α` with decidable equality, `P` a word and `T ∈ validTrees A P n` a `P`-valid plane tree
with `n` edges from which no valid
type 2 move starts. Then `T = greedyTree A P n`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Theorem 3.6. -/
theorem eq_greedyTree_of_forall_not_validType2Move {T : Finset (ℕ × ℕ)}
    (hT : T ∈ validTrees A P n) (hno : ∀ T', ¬ ValidType2Move A P n T T') :
    T = greedyTree A P n :=
  (eq_of_noMove hT.1 hT.2 hno).2.symm

/-- **Non-greedy trees admit a valid type 2 move.** Let `A` be a complementary alphabet on a
type `α` with decidable equality, `P` a word and `T ∈ validTrees A P n` a `P`-valid plane
tree with `n` edges with
`T ≠ greedyTree A P n`. Then some valid type 2 move starts at `T`: there is `T'` with
`ValidType2Move A P n T T'`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Theorem 3.6. -/
theorem exists_validType2Move_of_ne_greedyTree {T : Finset (ℕ × ℕ)}
    (hT : T ∈ validTrees A P n) (hne : T ≠ greedyTree A P n) :
    ∃ T', ValidType2Move A P n T T' := by
  by_contra h
  exact hne (eq_greedyTree_of_forall_not_validType2Move hT fun T' hT' => h ⟨T', hT'⟩)

/-- **The greedy tree admits no valid type 2 move.** Let `A` be a complementary alphabet on a
type `α` with decidable equality, `P` a word and `n` a natural such that
`validTrees A P n` is nonempty. Then no valid type 2 move
starts at the greedy tree: `ValidType2Move A P n (greedyTree A P n) T` holds for no `T`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Corollary 3.5. -/
theorem greedyTree_not_validType2Move (hne : (validTrees A P n).Nonempty)
    (T : Finset (ℕ × ℕ)) : ¬ ValidType2Move A P n (greedyTree A P n) T := by
  obtain ⟨S, hS, hno⟩ := exists_noMove hne
  rw [(eq_of_noMove hS.1 hS.2 hno).2]
  exact hno T

/-- **The greedy tree is the unique sink of `𝒢_P⁺`.** Let `A` be a complementary alphabet on a
type `α` with decidable equality, `P` a word and `T ∈ validTrees A P n` a `P`-valid plane
tree with `n` edges. Then no valid type 2 move starts at `T` if and only if `T = greedyTree A P n`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Corollary 3.8. -/
theorem forall_not_validType2Move_iff {T : Finset (ℕ × ℕ)} (hT : T ∈ validTrees A P n) :
    (∀ T', ¬ ValidType2Move A P n T T') ↔ T = greedyTree A P n := by
  refine ⟨eq_greedyTree_of_forall_not_validType2Move hT, ?_⟩
  rintro rfl
  exact greedyTree_not_validType2Move ⟨_, hT⟩

/-- **Type 2 moves lead to the greedy tree.** Let `A` be a complementary alphabet on a type
`α` with decidable equality, `P` a word and `T ∈ validTrees A P n` a `P`-valid plane tree
with `n` edges. Then a finite chain of
valid type 2 moves leads from `T` to the greedy tree:
`Relation.ReflTransGen (ValidType2Move A P n) T (greedyTree A P n)`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Corollary 3.10. -/
theorem reflTransGen_validType2Move_greedyTree {T : Finset (ℕ × ℕ)}
    (hT : T ∈ validTrees A P n) :
    Relation.ReflTransGen (ValidType2Move A P n) T (greedyTree A P n) := by
  induction h : totalDistance T using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    by_cases hg : T = greedyTree A P n
    · rw [hg]
    · obtain ⟨T', hT'⟩ := exists_validType2Move_of_ne_greedyTree hT hg
      exact Relation.ReflTransGen.head hT'
        (ih _ (h ▸ hT'.totalDistance_lt) hT'.2.1 rfl)

omit [DecidableEq α] in
/-- **The graph of valid local moves is connected.** Let `A` be a complementary alphabet, `P`
a word and `n` a natural. Any two `P`-valid plane trees with `n` edges are joined by a path in
`localMoveGraph A P n`: the graph is preconnected.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Theorem 3.7. -/
theorem localMoveGraph_preconnected : (localMoveGraph A P n).Preconnected := by
  classical
  rintro ⟨S, hS⟩ ⟨T, hT⟩
  have hG := greedyTree_mem_validTrees ⟨S, hS⟩
  have reach : ∀ U V, Relation.ReflTransGen (ValidType2Move A P n) U V →
      ∀ (hU : U ∈ validTrees A P n) (hV : V ∈ validTrees A P n),
        (localMoveGraph A P n).Reachable ⟨U, hU⟩ ⟨V, hV⟩ := by
    intro U V h
    induction h with
    | refl => exact fun _ _ => SimpleGraph.Reachable.refl _
    | tail _ hst ih =>
      intro hU hV
      refine (ih hU hst.1).trans (SimpleGraph.Adj.reachable ?_)
      rw [localMoveGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun he => ?_, Or.inl (Or.inr hst.2.2)⟩
      have hlt := hst.totalDistance_lt
      rw [Subtype.mk.injEq] at he
      rw [he] at hlt
      exact lt_irrefl _ hlt
  exact (reach S _ (reflTransGen_validType2Move_greedyTree hS) hS hG).trans
    (reach T _ (reflTransGen_validType2Move_greedyTree hT) hT hG).symm

/-- **The greedy tree has the least total distance.** Let `A` be a complementary alphabet on a
type `α` with decidable equality, `P` a word and `T ∈ validTrees A P n` a `P`-valid plane
tree with `n` edges. Then `totalDistance T ≤ totalDistance T'` for every
`T' ∈ validTrees A P n` if and only if `T = greedyTree A P n`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Corollary 3.11. -/
theorem forall_totalDistance_le_iff {T : Finset (ℕ × ℕ)} (hT : T ∈ validTrees A P n) :
    (∀ T' ∈ validTrees A P n, totalDistance T ≤ totalDistance T') ↔ T = greedyTree A P n := by
  constructor
  · intro hmin
    by_contra hg
    obtain ⟨T', hT'⟩ := exists_validType2Move_of_ne_greedyTree hT hg
    exact absurd (hmin T' hT'.2.1) (not_le.2 hT'.totalDistance_lt)
  · rintro rfl T' hT'
    exact reflTransGen_le (reflTransGen_validType2Move_greedyTree hT')

end Domains.Biology.ComputationalBiology.ValidPlaneTrees
