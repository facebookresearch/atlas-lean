/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.GameTheory.ShapleyValueFormula
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Shapley transformation of an unrooted phylogenetic tree

An unrooted binary phylogenetic tree $T$ on a finite set $X$ of $n$ taxa (`UnrootedBinaryTree`)
is a finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$, and
whose other vertices have degree $3$. Give each edge $e$ a real length $\alpha_e$. Removing an
edge $e$ splits the taxa into two sides; the split count $c(i, e)$ is the number of taxa on the
side of $e$ that contains the taxon $i$, and $f(i, e) = n - c(i, e)$ is the number on the other
side. The phylogenetic tree game (`pdGame`) gives a coalition $S \subseteq X$ the worth
$PD(S)$, the sum of the lengths of the edges for which $S$ contains taxa on both sides. Its
Shapley value is linear in the edge lengths, through the Shapley transformation matrix
$M[i, e] = f(i, e) / (n\, c(i, e))$ (`shapleyMatrix`).

## Main results

- `shapleyFormula_pdGame`: the Shapley value of the phylogenetic tree game is $M \alpha$, for all
  real edge lengths $\alpha$.
- `ker_shapleyMatrix`: for $n \ge 3$, the $n$ edges at the leaves are distinct, the other $n - 3$
  edges are internal, and the null space of $M$ has dimension $n - 3$, with one basis vector
  $w_I$ for each internal edge $I$.
- `shapleyMatrix_iso`: a graph isomorphism between two trees, which need not preserve the labels,
  gives a permutation of the taxa and a bijection between the edges under which the two matrices
  agree entry by entry, and under which their null spaces correspond.
- `exists_not_iso_shapleyMatrix`: there are two trees on $16$ taxa with no graph isomorphism
  between them, and a bijection between their edges that preserves every split count; so their
  matrices agree up to that bijection, their null spaces correspond, and their Shapley values
  agree for corresponding edge lengths.

## Notes

The worth $PD(S)$ is defined here through the edges that separate two taxa of $S$. The source
defines it as the total length of the smallest subtree connecting the taxa of $S$, for positive
edge lengths. The edges of that subtree are those that separate two taxa of $S$; this is not
proved here.

The trees of `exists_not_iso_shapleyMatrix` are the pair that Remark 2 of the source describes.
Four rooted subtrees on four taxa each, the caterpillars $T_A$ on $A = \{0, 1, 2, 3\}$ and $T_C$
on $C = \{8, 9, 10, 11\}$ and the fully balanced trees $T_B$ on $B = \{4, 5, 6, 7\}$ and $T_D$ on
$D = \{12, 13, 14, 15\}$, are joined by a central edge that separates $A \cup C$ from
$B \cup D$ in the first tree and $A \cup D$ from $B \cup C$ in the second. Each tree is built
from its clusters seen from the leaf of the taxon $15$. They are told apart by their splits: in
the first, one side of a split holds eight taxa and contains two disjoint sides of splits with
four taxa, each of which contains a side of a split with three taxa; in the second, no side does.

Not stated here: Theorem 5 of the source, that every pair of trees built in the same way from four
rooted subtrees $T_A$, $T_B$, $T_C$ and $T_D$ with $|A| = |B|$ and $|C| = |D|$, where $T_A$ and
$T_B$ have different shapes and so do $T_C$ and $T_D$, is a pair of non-isomorphic trees with the
same split counts; and Remark 1, that no two non-isomorphic trees on fewer than $16$ taxa have
permutation-equivalent Shapley transformation matrices, which the source checks by an
exhaustive search.

## References

- K. Wicke and M. Fischer, "On the Shapley value of unrooted phylogenetic trees", Bulletin of
  Mathematical Biology 81(2) (2019), 618–638, doi:10.1007/s11538-018-0392-8 (not read); numbering
  of arXiv:1707.09908v2 (the version read): the phylogenetic tree game and equation (1)
  (Section 2, p. 2), Definition 1 (p. 3), Definition 2 and Theorems 1 and 2 (p. 4),
  Theorem 3 (p. 5), Theorem 4 and Remarks 1 and 2 (p. 6), Theorem 5 (pp. 6–10) and
  Theorem 6 (p. 10).
- C.-J. Haake, A. Kashiwada and F. E. Su, "The Shapley value of phylogenetic trees", Journal of
  Mathematical Biology 56(4) (2008), 479–497, doi:10.1007/s00285-007-0126-2 (not read).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.UnrootedShapleyTransformation

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.GameTheory.ShapleyValue
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Sides of an edge and split counts -/

-- Whether the taxa `i` and `j` lie on the same side of `e`: for `e = s(p, v)`, both lie in
-- `edgeSide T p v` (the taxa whose leaves are closer to `v` than to `p`) or both lie in
-- `edgeSide T v p`.
def SameSide (T : UnrootedBinaryTree X) (e : Sym2 T.V) (i j : X) : Prop :=
  Sym2.lift ⟨fun p v => (i ∈ edgeSide T p v ∧ j ∈ edgeSide T p v) ∨
    (i ∈ edgeSide T v p ∧ j ∈ edgeSide T v p), fun _ _ => propext or_comm⟩ e

-- The split count `c(i, e)`: the number of taxa on the same side of `e` as `i`.
noncomputable def splitCount (T : UnrootedBinaryTree X) (e : Sym2 T.V) (i : X) : ℕ := by
  classical
  exact (univ.filter fun j => SameSide T e i j).card

omit [DecidableEq X] in
private theorem sameSide_mk (T : UnrootedBinaryTree X) (p v : T.V) (i j : X) :
    SameSide T s(p, v) i j ↔ (i ∈ edgeSide T p v ∧ j ∈ edgeSide T p v) ∨
      (i ∈ edgeSide T v p ∧ j ∈ edgeSide T v p) :=
  Iff.rfl

omit [DecidableEq X] in
private theorem mem_edgeSide_swap {T : UnrootedBinaryTree X} {p v : T.V} (h : T.G.Adj p v)
    (x : X) : x ∈ edgeSide T v p ↔ x ∉ edgeSide T p v := by
  classical
  rw [← compl_edgeSide T h, mem_compl]

omit [DecidableEq X] in
private theorem sameSide_iff {T : UnrootedBinaryTree X} {p v : T.V} (h : T.G.Adj p v)
    (i j : X) : SameSide T s(p, v) i j ↔ (j ∈ edgeSide T p v ↔ i ∈ edgeSide T p v) := by
  classical
  rw [sameSide_mk, mem_edgeSide_swap h, mem_edgeSide_swap h]
  tauto

private theorem splitCount_eq {T : UnrootedBinaryTree X} {p v : T.V} (h : T.G.Adj p v)
    (i : X) : splitCount T s(p, v) i =
      if i ∈ edgeSide T p v then (edgeSide T p v).card else (edgeSide T v p).card := by
  classical
  unfold splitCount
  split_ifs with hi
  · congr 1
    ext j
    simp [sameSide_iff h, hi]
  · congr 1
    ext j
    simp [sameSide_iff h, hi, mem_edgeSide_swap h]

omit [DecidableEq X] in
private theorem card_edgeSide_add {T : UnrootedBinaryTree X} {p v : T.V} (h : T.G.Adj p v) :
    (edgeSide T p v).card + (edgeSide T v p).card = Fintype.card X := by
  classical
  rw [← compl_edgeSide T h, card_add_card_compl]

/-! ### The phylogenetic tree game and the Shapley transformation matrix -/

/-- **The phylogenetic tree game of an unrooted binary phylogenetic tree.** Let $T$ be an
unrooted binary phylogenetic tree on a finite set $X$ of taxa: a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$.
Give each edge $e$ of $T$ a real length $\alpha_e$. Removing an edge $e$ splits the taxa into two
sides: those whose leaves are closer to one endpoint of $e$ than to the other, and the rest. The
phylogenetic tree game of $T$ is the cooperative game on the players $X$ in which a coalition
$S \subseteq X$ has the worth $PD(S) = \sum_e \alpha_e$, summed over the edges $e$ for which $S$
contains taxa on both sides of $e$.

Source: introduced here, for the phylogenetic tree game of Wicke and Fischer (2019), Section 2
(p. 2 of arXiv:1707.09908v2), which is defined there for positive edge lengths, with $PD(S)$ the
total length of the smallest subtree connecting the taxa of $S$. -/
noncomputable def pdGame (T : UnrootedBinaryTree X) (α : T.G.edgeSet → ℝ) :
    CoopGame X where
  charFun S := by
    classical
    exact ∑ e : T.G.edgeSet, if ∃ i ∈ S, ∃ j ∈ S, ¬ SameSide T e i j then α e else 0
  empty := by simp

/-- **The Shapley transformation matrix of an unrooted binary phylogenetic tree.** Let $T$ be an
unrooted binary phylogenetic tree on a finite set $X$ of $n$ taxa: a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$.
Removing an edge $k$ splits the taxa into two sides: those whose leaves are closer to one endpoint
of $k$ than to the other, and the rest. The split count $c(i, k)$ is the number of taxa on the
side of $k$ that contains the taxon $i$, and $f(i, k) = n - c(i, k)$. The Shapley transformation
matrix of $T$ has its rows indexed by the taxa, its columns by the edges of $T$, and the entries

$$M[i, k] = \frac{f(i, k)}{n\, c(i, k)}.$$

Source: introduced here, for the Shapley transformation matrix of Wicke and Fischer (2019),
Definition 1 (p. 3 of arXiv:1707.09908v2), which is defined there as the matrix that maps the
vector of edge lengths to the Shapley value; these are its entries by their Theorem 1 (p. 4),
with the split counts of their Definition 2 (p. 4). -/
noncomputable def shapleyMatrix (T : UnrootedBinaryTree X) : Matrix X T.G.edgeSet ℝ :=
  fun i e => ((Fintype.card X - splitCount T e i : ℕ) : ℝ) /
    ((Fintype.card X : ℝ) * splitCount T e i)

/-! ### The Shapley value of the game -/

-- The game in which a coalition is worth `1` when it contains a taxon of `D`.
private noncomputable def meetGame (D : Finset X) : CoopGame X where
  charFun S := by
    classical
    exact if ∃ i ∈ S, i ∈ D then 1 else 0
  empty := by simp

private theorem meetGame_charFun (D : Finset X) (S : Set X) :
    (meetGame D).charFun S = by classical exact if ∃ i ∈ S, i ∈ D then 1 else 0 :=
  rfl

private theorem shapleyFormula_meetGame_of_not_mem (D : Finset X) {i : X} (hi : i ∉ D) :
    shapleyFormula (meetGame D) i = 0 := by
  refine shapleyFormula_satisfiesNullPlayerAxiom _ i fun S _ => ?_
  classical
  simp only [meetGame_charFun]
  have hiff : (∃ j ∈ insert i S, j ∈ D) ↔ (∃ j ∈ S, j ∈ D) := by
    rw [Set.exists_mem_insert]
    simp [hi]
  by_cases hS : ∃ j ∈ S, j ∈ D
  · rw [ite_eq_left (hiff.mpr hS), ite_eq_left hS]
  · rw [ite_eq_right (fun h => hS (hiff.mp h)), ite_eq_right hS]

private theorem shapleyFormula_meetGame_eq (D : Finset X) {i j : X} (hi : i ∈ D) (hj : j ∈ D) :
    shapleyFormula (meetGame D) i = shapleyFormula (meetGame D) j := by
  classical
  have hinv : ∀ S : Set X, (meetGame D).charFun ((Equiv.swap i j) '' S) =
      (meetGame D).charFun S := by
    intro S
    have hmem : ∀ d : X, (Equiv.swap i j) d ∈ D ↔ d ∈ D := by
      intro d
      by_cases hdi : d = i
      · subst hdi
        simp [hi, hj]
      · by_cases hdj : d = j
        · subst hdj
          simp [hi, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne hdi hdj]
    have hiff : (∃ c ∈ (Equiv.swap i j) '' S, c ∈ D) ↔ (∃ c ∈ S, c ∈ D) := by
      rw [Set.exists_mem_image]
      exact exists_congr fun d => and_congr Iff.rfl (hmem d)
    simp only [meetGame_charFun]
    by_cases hS : ∃ c ∈ S, c ∈ D
    · rw [ite_eq_left (hiff.mpr hS), ite_eq_left hS]
    · rw [ite_eq_right (fun h => hS (hiff.mp h)), ite_eq_right hS]
  have h := shapleyFormula_isSymmetric (Equiv.swap i j) (meetGame D) hinv i
  rw [Equiv.swap_apply_left] at h
  exact h.symm

private theorem shapleyFormula_meetGame (D : Finset X) (i : X) :
    shapleyFormula (meetGame D) i = if i ∈ D then 1 / (D.card : ℝ) else 0 := by
  classical
  split_ifs with hi
  · have heff := shapleyFormula_isEfficient (meetGame D)
    have hchar : (meetGame D).charFun Set.univ = 1 := by
      simp only [meetGame_charFun]
      rw [ite_eq_left ⟨i, Set.mem_univ i, hi⟩]
    rw [hchar, ← sum_subset (subset_univ D)
      (fun j _ hj => shapleyFormula_meetGame_of_not_mem D hj),
      sum_congr rfl (fun j hj => shapleyFormula_meetGame_eq D hj hi), sum_const,
      nsmul_eq_mul] at heff
    have hcard : (D.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i, hi⟩).ne'
    field_simp
    linarith
  · exact shapleyFormula_meetGame_of_not_mem D hi

-- The game in which a coalition is worth `1` when it contains taxa on both sides of `e`.
private noncomputable def sepGame (T : UnrootedBinaryTree X) (e : Sym2 T.V) : CoopGame X where
  charFun S := by
    classical
    exact if ∃ i ∈ S, ∃ j ∈ S, ¬ SameSide T e i j then 1 else 0
  empty := by simp

omit [DecidableEq X] in
private theorem pdGame_eq_sum (T : UnrootedBinaryTree X)
    (α : T.G.edgeSet → ℝ) : pdGame T α = ∑ e : T.G.edgeSet, α e • sepGame T e := by
  classical
  ext S
  rw [charFun_sum]
  simp only [pdGame, sepGame, charFun_smul]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

private theorem sepGame_eq {T : UnrootedBinaryTree X} {p v : T.V} (h : T.G.Adj p v) :
    sepGame T s(p, v) = meetGame (edgeSide T p v) + meetGame (edgeSide T v p) +
      (-1 : ℝ) • meetGame univ := by
  classical
  ext S
  simp only [sepGame, charFun_add, charFun_smul, meetGame_charFun]
  have hsep : (∃ i ∈ S, ∃ j ∈ S, ¬ SameSide T s(p, v) i j) ↔
      (∃ i ∈ S, i ∈ edgeSide T p v) ∧ (∃ j ∈ S, j ∈ edgeSide T v p) := by
    simp only [sameSide_iff h, mem_edgeSide_swap h]
    constructor
    · rintro ⟨i, hi, j, hj, hij⟩
      by_cases hiA : i ∈ edgeSide T p v
      · exact ⟨⟨i, hi, hiA⟩, ⟨j, hj, fun hjA => hij ⟨fun _ => hiA, fun _ => hjA⟩⟩⟩
      · exact ⟨⟨j, hj, by tauto⟩, ⟨i, hi, hiA⟩⟩
    · rintro ⟨⟨i, hi, hiA⟩, ⟨j, hj, hjA⟩⟩
      exact ⟨i, hi, j, hj, fun h' => hjA (h'.mpr hiA)⟩
  have hR : (∃ i ∈ S, i ∈ (univ : Finset X)) ↔
      (∃ i ∈ S, i ∈ edgeSide T p v) ∨ (∃ j ∈ S, j ∈ edgeSide T v p) := by
    simp only [mem_univ, and_true, mem_edgeSide_swap h]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hiA : i ∈ edgeSide T p v
      · exact Or.inl ⟨i, hi, hiA⟩
      · exact Or.inr ⟨i, hi, hiA⟩
    · rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩) <;> exact ⟨i, hi⟩
  by_cases hP : ∃ i ∈ S, i ∈ edgeSide T p v <;> by_cases hQ : ∃ j ∈ S, j ∈ edgeSide T v p <;>
    simp only [hsep, hR, hP, hQ, and_true, and_false, or_true, or_false, ite_true, ite_false] <;>
    norm_num

private theorem shapleyFormula_sepGame {T : UnrootedBinaryTree X} (e : T.G.edgeSet) (i : X) :
    shapleyFormula (sepGame T e) i = shapleyMatrix T i e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h p v =>
    have h : T.G.Adj p v := he
    rw [sepGame_eq h, map_add, map_add, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      shapleyFormula_meetGame, shapleyFormula_meetGame, shapleyFormula_meetGame,
      ite_eq_left (mem_univ i), card_univ]
    simp only [shapleyMatrix, splitCount_eq h, smul_eq_mul]
    have hsum := card_edgeSide_add h
    have hn : (0 : ℝ) < Fintype.card X := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    by_cases hi : i ∈ edgeSide T p v
    · have hi' : i ∉ edgeSide T v p := (mem_edgeSide_swap h i).not.mpr (not_not.mpr hi)
      have hpos : 0 < (edgeSide T p v).card := card_pos.mpr ⟨i, hi⟩
      rw [ite_eq_left hi, ite_eq_right hi', ite_eq_left hi, Nat.cast_sub (by omega)]
      have hA : (0 : ℝ) < (edgeSide T p v).card := by exact_mod_cast hpos
      field_simp
      ring
    · have hi' : i ∈ edgeSide T v p := (mem_edgeSide_swap h i).mpr hi
      have hpos : 0 < (edgeSide T v p).card := card_pos.mpr ⟨i, hi'⟩
      rw [ite_eq_right hi, ite_eq_left hi', ite_eq_right hi, Nat.cast_sub (by omega)]
      have hB : (0 : ℝ) < (edgeSide T v p).card := by exact_mod_cast hpos
      field_simp
      ring

/-- **The Shapley value of the phylogenetic tree game is linear in the edge lengths.** Let $T$ be
an unrooted binary phylogenetic tree on a finite set $X$ of $n$ taxa: a finite tree whose leaves,
the vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree
$3$. Give each edge $k$ a real length $\alpha_k$. Removing an edge $k$ splits the taxa into two
sides: those whose leaves are closer to one endpoint of $k$ than to the other, and the rest. For
$S \subseteq X$ let $PD(S)$ be the sum of the lengths of the edges $k$ for which $S$ contains
taxa on both sides of $k$, and let

$$SV_i = \sum_{S \subseteq X,\ i \in S} \frac{(|S| - 1)!\,(n - |S|)!}{n!}
  \bigl(PD(S) - PD(S \setminus \{i\})\bigr)$$

be the Shapley value of the taxon $i$ in the game with the worths $PD$. Then for every taxon $i$

$$SV_i = \sum_k \frac{f(i, k)}{n\, c(i, k)}\, \alpha_k,$$

summed over the edges $k$ of $T$, where the split count $c(i, k)$ is the number of taxa on the
side of $k$ that contains $i$ and $f(i, k) = n - c(i, k)$.

Source: Wicke and Fischer (2019), Theorem 1 (p. 4 of arXiv:1707.09908v2), who credit it to
Haake, Kashiwada and Su (2008), for positive edge lengths, with $PD(S)$ the total length of the
smallest subtree connecting the taxa of $S$; the statement for real edge lengths, with $PD$ as
above, is derived here. -/
theorem shapleyFormula_pdGame (T : UnrootedBinaryTree X)
    (α : T.G.edgeSet → ℝ) : shapleyFormula (pdGame T α) = (shapleyMatrix T).mulVec α := by
  ext i
  rw [pdGame_eq_sum, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun e _ => ?_
  rw [shapleyFormula_sepGame, mul_comm]

/-! ### Leaf edges and internal edges -/

-- The neighbour of the leaf of the taxon `i`.
noncomputable def leafNeighbor (T : UnrootedBinaryTree X) (i : X) : T.V :=
  (card_eq_one.mp ((T.G.card_neighborFinset_eq_degree _).trans (T.label i).2)).choose

omit [Fintype X] [DecidableEq X] in
-- The leaf of the taxon `i` has the neighbour `leafNeighbor T i` only.
private theorem neighborFinset_label (T : UnrootedBinaryTree X) (i : X) :
    T.G.neighborFinset (T.label i) = {leafNeighbor T i} :=
  (card_eq_one.mp ((T.G.card_neighborFinset_eq_degree _).trans (T.label i).2)).choose_spec

omit [Fintype X] [DecidableEq X] in
-- The leaf of the taxon `i` is adjacent to `leafNeighbor T i`.
theorem adj_leafNeighbor (T : UnrootedBinaryTree X) (i : X) :
    T.G.Adj (T.label i) (leafNeighbor T i) := by
  rw [← SimpleGraph.mem_neighborFinset, neighborFinset_label]
  exact mem_singleton_self _

omit [Fintype X] [DecidableEq X] in
private theorem eq_leafNeighbor {T : UnrootedBinaryTree X} {i : X} {w : T.V}
    (h : T.G.Adj (T.label i) w) : w = leafNeighbor T i := by
  rw [← SimpleGraph.mem_neighborFinset, neighborFinset_label, mem_singleton] at h
  exact h

-- The edge at the leaf of the taxon `i`.
noncomputable def leafEdge (T : UnrootedBinaryTree X) (i : X) : T.G.edgeSet :=
  ⟨s((T.label i : T.V), leafNeighbor T i), adj_leafNeighbor T i⟩

omit [Fintype X] [DecidableEq X] in
private theorem leafEdge_val (T : UnrootedBinaryTree X) (i : X) :
    (leafEdge T i : Sym2 T.V) = s(leafNeighbor T i, (T.label i : T.V)) :=
  Sym2.eq_swap

omit [DecidableEq X] in
-- The side of the edge at the leaf of `i` containing that leaf holds `i` alone.
private theorem edgeSide_leafNeighbor (T : UnrootedBinaryTree X) (i : X) :
    edgeSide T (leafNeighbor T i) (T.label i) = {i} := by
  classical
  ext x
  simp only [edgeSide, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    by_contra hx
    have hne : ((T.label i : T.V)) ≠ T.label x := fun h' =>
      hx (T.label.injective (Subtype.ext h')).symm
    obtain ⟨p, hadj, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hne
    rw [eq_leafNeighbor hadj] at hd
    omega
  · rintro rfl
    rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr (adj_leafNeighbor T x)]
    exact Nat.one_pos

private theorem splitCount_leafEdge (T : UnrootedBinaryTree X) (i j : X) :
    splitCount T (leafEdge T i) j = if j = i then 1 else Fintype.card X - 1 := by
  have h : T.G.Adj (leafNeighbor T i) (T.label i) := (adj_leafNeighbor T i).symm
  rw [leafEdge_val, splitCount_eq h, ← compl_edgeSide T h, edgeSide_leafNeighbor]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, card_compl]

private theorem shapleyMatrix_leafEdge (T : UnrootedBinaryTree X) (hn : 2 ≤ Fintype.card X)
    (i j : X) : shapleyMatrix T j (leafEdge T i) =
      1 / ((Fintype.card X : ℝ) * (Fintype.card X - 1)) +
        if j = i then ((Fintype.card X : ℝ) - 2) / (Fintype.card X - 1) else 0 := by
  have hn' : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  have h1 : (Fintype.card X : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (Fintype.card X : ℝ) ≠ 0 := by linarith
  simp only [shapleyMatrix, splitCount_leafEdge]
  split_ifs with hj
  · rw [Nat.cast_sub (by omega)]
    field_simp
    ring
  · rw [Nat.sub_sub_self (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

omit [DecidableEq X] in
-- Both sides of an edge hold a taxon.
private theorem edgeSide_nonempty {T : UnrootedBinaryTree X} {p v : T.V} (h : T.G.Adj p v)
    (a : X) : (edgeSide T p v).Nonempty := by
  classical
  have hmem : ∀ u, cluster T a u ∈ clusterSet T a := fun u => mem_image_of_mem _ (mem_univ u)
  rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) h with hd | hd
  · have ha := notMem_of_mem_clusterSet T a (hmem p)
    rw [cluster_eq_edgeSide T a h.symm hd] at ha
    exact ⟨a, by rw [← compl_edgeSide T h.symm]; exact mem_compl.mpr ha⟩
  · rw [← cluster_eq_edgeSide T a h hd]
    exact ((isBinaryHierarchy_clusterSet T a).2.1 _ (hmem v)).1

omit [DecidableEq X] in
private theorem card_edgeSet (T : UnrootedBinaryTree X) :
    Fintype.card T.G.edgeSet + 3 = 2 * Fintype.card X := by
  have h1 := T.isTree.card_edgeFinset
  have h2 := T.G.sum_degrees_eq_twice_card_edges
  have hE : T.G.edgeFinset.card = Fintype.card T.G.edgeSet := Set.toFinset_card _
  have hL : (univ.filter fun v => T.G.degree v = 1).card = Fintype.card X := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr T.label).symm
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset T.V))
    (fun v => T.G.degree v = 1)
  have hdeg : ∑ v, T.G.degree v = (univ.filter fun v => T.G.degree v = 1).card +
      3 * (univ.filter fun v => ¬ T.G.degree v = 1).card := by
    rw [← sum_filter_add_sum_filter_not univ (fun v => T.G.degree v = 1),
      sum_congr rfl (fun v hv => (mem_filter.mp hv).2),
      sum_congr rfl (fun v hv => T.degree_eq_three v (mem_filter.mp hv).2)]
    simp [mul_comm]
  rw [card_univ] at hsplit
  omega

omit [DecidableEq X] in
private theorem leafEdge_injective (T : UnrootedBinaryTree X) (hn : 3 ≤ Fintype.card X) :
    Function.Injective (leafEdge T) := by
  classical
  intro i j hij
  by_contra hne
  have h := congrArg Subtype.val hij
  simp only [leafEdge, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hne (T.label.injective (Subtype.ext h1))
  · have hs1 := edgeSide_leafNeighbor T i
    have hs2 := edgeSide_leafNeighbor T j
    rw [h2] at hs1
    rw [← h1] at hs2
    have hadj : T.G.Adj (T.label j) (T.label i) := by
      have := adj_leafNeighbor T i
      rw [h2] at this
      exact this.symm
    have hc := compl_edgeSide T hadj
    rw [hs1, hs2] at hc
    have := congrArg card hc
    rw [card_compl, card_singleton, card_singleton] at this
    omega

-- The internal edges: the edges that are not the edge at a leaf.
noncomputable def internalEdges (T : UnrootedBinaryTree X) :
    Finset T.G.edgeSet := by
  classical
  exact univ.filter fun e => ∀ i, e ≠ leafEdge T i

omit [DecidableEq X] in
private theorem mem_internalEdges {T : UnrootedBinaryTree X}
    {e : T.G.edgeSet} : e ∈ internalEdges T ↔ ∀ i, e ≠ leafEdge T i := by
  classical
  unfold internalEdges
  rw [mem_filter]
  simp

omit [DecidableEq X] in
private theorem card_internalEdges (T : UnrootedBinaryTree X)
    (hn : 3 ≤ Fintype.card X) : (internalEdges T).card = Fintype.card X - 3 := by
  classical
  have hdisj : Disjoint (univ.image (leafEdge T)) (internalEdges T) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact mem_internalEdges.mp he' i rfl
  have hunion : univ.image (leafEdge T) ∪ internalEdges T = univ := by
    ext e
    simp only [mem_union, mem_image, mem_univ, true_and, iff_true, mem_internalEdges]
    by_cases h : ∃ i, leafEdge T i = e
    · exact Or.inl h
    · exact Or.inr fun i hi => h ⟨i, hi.symm⟩
  have hc := card_union_of_disjoint hdisj
  rw [hunion, card_univ, card_image_of_injective _ (leafEdge_injective T hn), card_univ] at hc
  have := card_edgeSet T
  omega

-- The vector `w_I` of an edge `I`: `1` at `I`, `-(f(i, I) - 1) / ((n - 2) c(i, I))` at the edge
-- of the leaf of each taxon `i`, where `f(i, I) = n - c(i, I)`, and `0` at every other edge.
noncomputable def nullVector (T : UnrootedBinaryTree X) (I : T.G.edgeSet) :
    T.G.edgeSet → ℝ := by
  classical
  exact Pi.single I 1 + ∑ i, Pi.single (leafEdge T i)
    (-((((Fintype.card X - splitCount T I i : ℕ) : ℝ) - 1) /
      (((Fintype.card X : ℝ) - 2) * splitCount T I i)))

private theorem mulVec_single_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (j : n) (x : ℝ) (i : m) : M.mulVec (Pi.single j x) i = M i j * x := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

omit [DecidableEq X] in
-- `M` applied to a combination of the leaf-edge columns.
private theorem mulVec_sum_leafEdge (T : UnrootedBinaryTree X) [DecidableEq T.G.edgeSet]
    (hn : 2 ≤ Fintype.card X) (t : X → ℝ) (j : X) :
    (shapleyMatrix T).mulVec (∑ i, Pi.single (leafEdge T i) (t i)) j =
      (∑ i, t i) / ((Fintype.card X : ℝ) * (Fintype.card X - 1)) +
        ((Fintype.card X : ℝ) - 2) / (Fintype.card X - 1) * t j := by
  classical
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  simp only [mulVec_single_apply, shapleyMatrix_leafEdge T hn, add_mul, sum_add_distrib, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [sum_div]
  congr 1
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq X] in
private theorem eq_zero_of_mulVec_sum_leafEdge (T : UnrootedBinaryTree X)
    [DecidableEq T.G.edgeSet] (hn : 3 ≤ Fintype.card X) (t : X → ℝ)
    (h : (shapleyMatrix T).mulVec (∑ i, Pi.single (leafEdge T i) (t i)) = 0) : t = 0 := by
  classical
  have hn' : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  have hj : ∀ j, (∑ i, t i) / ((Fintype.card X : ℝ) * (Fintype.card X - 1)) +
      ((Fintype.card X : ℝ) - 2) / (Fintype.card X - 1) * t j = 0 := fun j => by
    rw [← mulVec_sum_leafEdge T (by omega), h, Pi.zero_apply]
  have hsum : ∑ i, t i = 0 := by
    have := sum_congr rfl fun j (_ : j ∈ (univ : Finset X)) => hj j
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_const_zero] at this
    have h1 : (Fintype.card X : ℝ) - 1 ≠ 0 := by linarith
    have h0 : (Fintype.card X : ℝ) ≠ 0 := by linarith
    field_simp at this
    nlinarith
  funext j
  have := hj j
  rw [hsum, zero_div, zero_add] at this
  have h2 : ((Fintype.card X : ℝ) - 2) / (Fintype.card X - 1) ≠ 0 := by
    apply div_ne_zero <;> linarith
  exact (mul_eq_zero.mp this).resolve_left h2

omit [DecidableEq X] in
open Classical in
private theorem nullVector_apply_internal {T : UnrootedBinaryTree X}
    {I I' : T.G.edgeSet} (hI' : I' ∈ internalEdges T) :
    nullVector T I I' = if I' = I then 1 else 0 := by
  simp only [nullVector, Pi.add_apply, Finset.sum_apply]
  rw [sum_eq_zero fun i _ => Pi.single_eq_of_ne (mem_internalEdges.mp hI' i) _, add_zero]
  by_cases h : I' = I
  · subst h
    simp
  · simp [h]

private theorem coeff_identity (a b : ℝ) (ha : 1 ≤ a) (hn : 3 ≤ a + b) :
    b / ((a + b) * a) * 1 + (-1 / ((a + b) * (a + b - 1)) +
      (a + b - 2) / (a + b - 1) * (-(b - 1) / ((a + b - 2) * a))) = 0 := by
  have h1 : a + b - 1 ≠ 0 := by linarith
  have h2 : a + b - 2 ≠ 0 := by linarith
  have h0 : a + b ≠ 0 := by linarith
  have ha0 : a ≠ 0 := by linarith
  field_simp
  ring

omit [DecidableEq X] in
private theorem mulVec_nullVector {T : UnrootedBinaryTree X}
    (hn : 3 ≤ Fintype.card X) (I : T.G.edgeSet) :
    (shapleyMatrix T).mulVec (nullVector T I) = 0 := by
  classical
  obtain ⟨e, he⟩ := I
  induction e using Sym2.ind with
  | h p v =>
  have h : T.G.Adj p v := he
  obtain ⟨a0⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hab := card_edgeSide_add h
  have ha := card_pos.mpr (edgeSide_nonempty h a0)
  have hb := card_pos.mpr (edgeSide_nonempty h.symm a0)
  have hn' : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  have ha' : (1 : ℝ) ≤ (edgeSide T p v).card := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ (edgeSide T v p).card := by exact_mod_cast hb
  have hab' : ((edgeSide T p v).card : ℝ) + (edgeSide T v p).card = Fintype.card X := by
    exact_mod_cast hab
  have hcoef : ∀ i, (-((((Fintype.card X - splitCount T (⟨s(p, v), he⟩ : T.G.edgeSet) i : ℕ) :
      ℝ) - 1) / (((Fintype.card X : ℝ) - 2) * splitCount T (⟨s(p, v), he⟩ : T.G.edgeSet) i))) =
      if i ∈ edgeSide T p v then
        -(((edgeSide T v p).card : ℝ) - 1) / ((Fintype.card X - 2) * (edgeSide T p v).card)
      else -(((edgeSide T p v).card : ℝ) - 1) / ((Fintype.card X - 2) * (edgeSide T v p).card) := by
    intro i
    change (-((((Fintype.card X - splitCount T s(p, v) i : ℕ) : ℝ) - 1) /
      (((Fintype.card X : ℝ) - 2) * splitCount T s(p, v) i))) = _
    rw [splitCount_eq h]
    split_ifs
    · rw [show Fintype.card X - (edgeSide T p v).card = (edgeSide T v p).card by omega]
      ring
    · rw [show Fintype.card X - (edgeSide T v p).card = (edgeSide T p v).card by omega]
      ring
  have hfilt : (univ.filter fun i => i ∈ edgeSide T p v).card = (edgeSide T p v).card := by
    rw [filter_mem_eq_inter, univ_inter]
  have hfilt' : (univ.filter fun i => i ∉ edgeSide T p v).card = (edgeSide T v p).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset X))
      (fun i => i ∈ edgeSide T p v)
    rw [hfilt, card_univ] at this
    omega
  have hsum : ∑ i, (-((((Fintype.card X - splitCount T (⟨s(p, v), he⟩ : T.G.edgeSet) i : ℕ) :
      ℝ) - 1) / (((Fintype.card X : ℝ) - 2) *
        splitCount T (⟨s(p, v), he⟩ : T.G.edgeSet) i))) = -1 := by
    rw [sum_congr rfl fun i _ => hcoef i, sum_ite, sum_const, sum_const, hfilt, hfilt',
      nsmul_eq_mul, nsmul_eq_mul, ← hab']
    have h2 : ((edgeSide T p v).card : ℝ) + (edgeSide T v p).card - 2 ≠ 0 := by linarith
    have ha0 : ((edgeSide T p v).card : ℝ) ≠ 0 := by linarith
    have hb0 : ((edgeSide T v p).card : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  funext j
  rw [nullVector, Matrix.mulVec_add, Pi.add_apply, mulVec_single_apply,
    mulVec_sum_leafEdge T (by omega), hsum, hcoef j, Pi.zero_apply]
  change ((Fintype.card X - splitCount T s(p, v) j : ℕ) : ℝ) /
    ((Fintype.card X : ℝ) * splitCount T s(p, v) j) * 1 + _ = 0
  rw [splitCount_eq h]
  split_ifs
  · rw [show Fintype.card X - (edgeSide T p v).card = (edgeSide T v p).card by omega, ← hab']
    exact coeff_identity ((edgeSide T p v).card : ℝ) ((edgeSide T v p).card : ℝ) ha'
      (by linarith)
  · rw [show Fintype.card X - (edgeSide T v p).card = (edgeSide T p v).card by omega, ← hab']
    have := coeff_identity ((edgeSide T v p).card : ℝ) ((edgeSide T p v).card : ℝ) hb'
      (by linarith)
    rw [add_comm ((edgeSide T v p).card : ℝ)] at this
    exact this

omit [DecidableEq X] in
/-- **The null space of the Shapley transformation matrix.** Let $T$ be an unrooted binary
phylogenetic tree on a finite set $X$ of $n \ge 3$ taxa: a finite tree whose leaves, the vertices
of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$. Removing
an edge $k$ splits the taxa into two sides: those whose leaves are closer to one endpoint of $k$
than to the other, and the rest. Let $c(i, k)$ be the number of taxa on the side of $k$ that
contains the taxon $i$, let $f(i, k) = n - c(i, k)$, and let $M$ be the matrix with rows indexed
by the taxa, columns by the edges, and entries $M[i, k] = f(i, k) / (n\, c(i, k))$. For each
taxon $i$ let $e_i$ be the edge at the leaf of $i$, and call the other edges internal. Then the
edges $e_i$ are distinct, there are $n - 3$ internal edges, and the null space of $M$, the space
of real vectors $w$ indexed by the edges with $\sum_k M[i, k]\, w_k = 0$ for every taxon $i$, has
dimension $n - 3$. A basis of it is formed by the vectors $w_I$, one for each internal edge $I$,
with

$$(w_I)_{e_i} = -\frac{f(i, I) - 1}{(n - 2)\, c(i, I)}, \qquad (w_I)_I = 1,$$

for every taxon $i$, and $(w_I)_J = 0$ for every other internal edge $J$.

Source: Wicke and Fischer (2019), Theorem 2 (p. 4 of arXiv:1707.09908v2), who credit it to
Haake, Kashiwada and Su (2008), with the numbers of edges recalled on p. 3. -/
theorem ker_shapleyMatrix (T : UnrootedBinaryTree X) (hn : 3 ≤ Fintype.card X) :
    Function.Injective (leafEdge T) ∧ (internalEdges T).card = Fintype.card X - 3 ∧
      Module.finrank ℝ (LinearMap.ker (shapleyMatrix T).mulVecLin) = Fintype.card X - 3 ∧
      LinearIndependent ℝ (fun I : internalEdges T => nullVector T I) ∧
      Submodule.span ℝ (Set.range fun I : internalEdges T => nullVector T I) =
        LinearMap.ker (shapleyMatrix T).mulVecLin := by
  classical
  have hli : LinearIndependent ℝ (fun I : internalEdges T => nullVector T I) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    have h := congrFun hg I
    rw [Finset.sum_apply, Pi.zero_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, nullVector_apply_internal I.2] at h
    rw [sum_eq_single I (fun J _ hJ => by rw [ite_eq_right (fun h' => hJ (Subtype.ext h').symm),
      mul_zero]) (fun h' => absurd (mem_univ I) h'), ite_eq_left rfl, mul_one] at h
    exact h
  have hspan : Submodule.span ℝ (Set.range fun I : internalEdges T => nullVector T I) =
      LinearMap.ker (shapleyMatrix T).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨I, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact mulVec_nullVector hn I.1
    · intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
      set u := w - ∑ I : internalEdges T, w I • nullVector T I with hu
      have hu_ker : (shapleyMatrix T).mulVec u = 0 := by
        rw [hu, Matrix.mulVec_sub, Matrix.mulVec_sum, hw, zero_sub, neg_eq_zero]
        refine sum_eq_zero fun I _ => ?_
        rw [Matrix.mulVec_smul, mulVec_nullVector hn I.1, smul_zero]
      have hu_int : ∀ I ∈ internalEdges T, u I = 0 := by
        intro I hI
        rw [hu, Pi.sub_apply, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, nullVector_apply_internal hI]
        rw [sum_eq_single ⟨I, hI⟩ (fun J _ hJ => by
          rw [ite_eq_right (fun h' => hJ (Subtype.ext h').symm), mul_zero])
          (fun h' => absurd (mem_univ _) h'), ite_eq_left rfl, mul_one, sub_self]
      have hu_eq : u = ∑ i, Pi.single (leafEdge T i) (u (leafEdge T i)) := by
        funext e
        rw [Finset.sum_apply]
        by_cases he : ∃ k, leafEdge T k = e
        · obtain ⟨k, rfl⟩ := he
          rw [sum_eq_single k (fun i _ hik => Pi.single_eq_of_ne
            (fun h' => hik ((leafEdge_injective T hn) h').symm) _)
            (fun h' => absurd (mem_univ k) h'), Pi.single_eq_same]
        · have hI : e ∈ internalEdges T := mem_internalEdges.mpr fun i h' => he ⟨i, h'.symm⟩
          rw [hu_int e hI]
          exact (sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun h' => he ⟨i, h'.symm⟩) _).symm
      have ht := eq_zero_of_mulVec_sum_leafEdge T hn (fun i => u (leafEdge T i))
        (hu_eq ▸ hu_ker)
      have hu0 : u = 0 := by
        rw [hu_eq]
        refine sum_eq_zero fun i _ => ?_
        rw [show u (leafEdge T i) = 0 from congrFun ht i, Pi.single_zero]
      have hw' : w = ∑ I : internalEdges T, w I • nullVector T I := by
        rw [← sub_eq_zero, ← hu, hu0]
      rw [hw']
      exact Submodule.sum_mem _ fun I _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
  refine ⟨leafEdge_injective T hn, card_internalEdges T hn, ?_, hli, hspan⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, card_internalEdges T hn]

/-! ### Isomorphic trees -/

-- The permutation of the taxa induced by a graph isomorphism `φ` from `T` to `T'`: it sends
-- each taxon `x` to the taxon whose leaf in `T'` is the image under `φ` of the leaf of `x`.
noncomputable def taxonPerm {T T' : UnrootedBinaryTree X} (φ : T.G ≃g T'.G) : X ≃ X where
  toFun x := T'.label.symm ⟨φ (T.label x), by rw [φ.degree_eq]; exact (T.label x).2⟩
  invFun x := T.label.symm ⟨φ.symm (T'.label x), by rw [φ.symm.degree_eq]; exact (T'.label x).2⟩
  left_inv x := by
    apply T.label.injective
    ext
    simp
  right_inv x := by
    apply T'.label.injective
    ext
    simp

omit [Fintype X] [DecidableEq X] in
private theorem label_taxonPerm {T T' : UnrootedBinaryTree X} (φ : T.G ≃g T'.G) (x : X) :
    (T'.label (taxonPerm φ x) : T'.V) = φ (T.label x) := by
  simp [taxonPerm]

omit [DecidableEq X] in
private theorem edgeSide_iso {T T' : UnrootedBinaryTree X} (φ : T.G ≃g T'.G) (p v : T.V) :
    edgeSide T' (φ p) (φ v) = (edgeSide T p v).map (taxonPerm φ).toEmbedding := by
  ext x'
  obtain ⟨x, rfl⟩ := (taxonPerm φ).surjective x'
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  simp only [edgeSide, mem_filter, mem_univ, true_and, label_taxonPerm,
    SimpleGraph.Iso.dist_eq]

omit [DecidableEq X] in
private theorem sameSide_iso {T T' : UnrootedBinaryTree X} (φ : T.G ≃g T'.G) (e : Sym2 T.V)
    (i j : X) :
    SameSide T' (Sym2.map φ e) (taxonPerm φ i) (taxonPerm φ j) ↔ SameSide T e i j := by
  induction e using Sym2.ind with
  | h p v =>
    rw [Sym2.map_mk, sameSide_mk, sameSide_mk, edgeSide_iso, edgeSide_iso]
    simp only [mem_map_equiv, Equiv.symm_apply_apply]

omit [DecidableEq X] in
private theorem splitCount_iso {T T' : UnrootedBinaryTree X} (φ : T.G ≃g T'.G) (e : Sym2 T.V)
    (i : X) : splitCount T' (Sym2.map φ e) (taxonPerm φ i) = splitCount T e i := by
  classical
  unfold splitCount
  rw [eq_comm, ← card_map (taxonPerm φ).toEmbedding]
  congr 1
  ext j'
  obtain ⟨j, rfl⟩ := (taxonPerm φ).surjective j'
  simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_apply_apply,
    sameSide_iso]

-- The edge splits of isomorphic trees correspond under the induced permutation of the taxa.
private theorem edgeSplits_iso {T T' : UnrootedBinaryTree X} (φ : T.G ≃g T'.G) :
    edgeSplits T' = (edgeSplits T).image fun A => A.map (taxonPerm φ).toEmbedding := by
  ext A
  simp only [edgeSplits, mem_image, mem_filter, mem_product, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨p', v', h, rfl⟩
    refine ⟨_, ⟨φ.symm p', φ.symm v', φ.symm.map_adj_iff.mpr h, rfl⟩, ?_⟩
    rw [← edgeSide_iso, RelIso.apply_symm_apply, RelIso.apply_symm_apply]
  · rintro ⟨_, ⟨p, v, h, rfl⟩, rfl⟩
    exact ⟨φ p, φ v, φ.map_adj_iff.mpr h, edgeSide_iso φ p v⟩

-- Matrices whose entries correspond under bijections of the rows and of the columns.
private theorem mulVec_reindex {m m' n n' : Type*} [Fintype n] [Fintype n']
    (M : Matrix m n ℝ) (M' : Matrix m' n' ℝ) (σ : m ≃ m') (τ : n ≃ n')
    (h : ∀ i k, M' (σ i) (τ k) = M i k) (w : n → ℝ) (i : m) :
    M'.mulVec (w ∘ τ.symm) (σ i) = M.mulVec w i := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [← τ.sum_comp]
  simp [h]

private theorem mulVec_reindex_eq_zero {m m' n n' : Type*} [Fintype n] [Fintype n']
    (M : Matrix m n ℝ) (M' : Matrix m' n' ℝ) (σ : m ≃ m') (τ : n ≃ n')
    (h : ∀ i k, M' (σ i) (τ k) = M i k) (w : n → ℝ) :
    M'.mulVec (w ∘ τ.symm) = 0 ↔ M.mulVec w = 0 := by
  constructor
  · intro h0
    funext i
    rw [← mulVec_reindex M M' σ τ h w i, h0, Pi.zero_apply, Pi.zero_apply]
  · intro h0
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    rw [mulVec_reindex M M' σ τ h w i, h0, Pi.zero_apply, Pi.zero_apply]

omit [DecidableEq X] in
/-- **Isomorphic trees have permutation-equivalent Shapley transformation matrices.** Let $T$ and
$T'$ be unrooted binary phylogenetic trees on a finite set $X$ of $n$ taxa: finite trees whose
leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices
have degree $3$. Removing an edge $k$ splits the taxa into two sides: those whose leaves are
closer to one endpoint of $k$ than to the other, and the rest. Let $c(i, k)$ be the number of
taxa on the side of $k$ that contains the taxon $i$, let $f(i, k) = n - c(i, k)$, and let $M$ and
$M'$ be the matrices of $T$ and $T'$ with rows indexed by the taxa, columns by the edges, and
entries $f(i, k) / (n\, c(i, k))$. Let $\varphi$ be a graph isomorphism from $T$ to $T'$, which
need not preserve the labels. Then there are a permutation $\sigma$ of $X$ and a bijection $\tau$
from the edges of $T$ to those of $T'$ such that $M'[\sigma(i), \tau(k)] = M[i, k]$ for every
taxon $i$ and edge $k$ of $T$, and a real vector $w$ indexed by the edges of $T$ lies in the null
space of $M$ if and only if $w \circ \tau^{-1}$ lies in the null space of $M'$.

Source: Wicke and Fischer (2019), Theorem 3 (p. 5 of arXiv:1707.09908v2), who credit it to
Haake, Kashiwada and Su (2008), with trees called isomorphic when a bijection between their edges
maps one tree to the other, labels ignored (p. 5). -/
theorem shapleyMatrix_iso (T T' : UnrootedBinaryTree X) (φ : T.G ≃g T'.G) :
    ∃ σ : X ≃ X, ∃ τ : T.G.edgeSet ≃ T'.G.edgeSet,
      (∀ i k, shapleyMatrix T' (σ i) (τ k) = shapleyMatrix T i k) ∧
      ∀ w : T.G.edgeSet → ℝ,
        (shapleyMatrix T').mulVec (w ∘ τ.symm) = 0 ↔ (shapleyMatrix T).mulVec w = 0 := by
  have hM : ∀ i k, shapleyMatrix T' (taxonPerm φ i) (φ.mapEdgeSet k) = shapleyMatrix T i k := by
    intro i k
    simp only [shapleyMatrix]
    rw [show ((φ.mapEdgeSet k : T'.G.edgeSet) : Sym2 T'.V) = Sym2.map φ k from rfl,
      splitCount_iso]
  exact ⟨taxonPerm φ, φ.mapEdgeSet, hM,
    mulVec_reindex_eq_zero _ _ (taxonPerm φ) φ.mapEdgeSet hM⟩

/-! ### Two non-isomorphic trees with the same split counts -/

-- The split counts at the edge with sides `C` and its complement, as a function of the taxon.
private def profile (n : ℕ) (C : Finset X) (i : X) : ℕ := if i ∈ C then C.card else n - C.card

-- The cluster of the leaf `a` seen from `a` is the set of the other taxa.
private theorem cluster_label (T : UnrootedBinaryTree X) (a : X) :
    cluster T a (T.label a) = univ.erase a := by
  ext x
  simp [cluster, SimpleGraph.dist_self]

-- The split counts of the edges of `T` are the profiles of its clusters seen from `a`.
private theorem image_splitCount (T : UnrootedBinaryTree X) (a : X) :
    (univ : Finset T.G.edgeSet).image (fun (e : T.G.edgeSet) i => splitCount T e i) =
      (clusterSet T a).image (profile (Fintype.card X)) := by
  ext f
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with
    | h p v =>
      have h : T.G.Adj p v := he
      rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) h with hd | hd
      · refine ⟨cluster T a p, mem_image_of_mem _ (mem_univ p), ?_⟩
        funext i
        rw [cluster_eq_edgeSide T a h.symm hd]
        change _ = splitCount T s(p, v) i
        rw [Sym2.eq_swap, splitCount_eq h.symm, profile]
        have := card_edgeSide_add h
        split_ifs <;> omega
      · refine ⟨cluster T a v, mem_image_of_mem _ (mem_univ v), ?_⟩
        funext i
        rw [cluster_eq_edgeSide T a h hd]
        change _ = splitCount T s(p, v) i
        rw [splitCount_eq h, profile]
        have := card_edgeSide_add h
        split_ifs <;> omega
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨u, -, rfl⟩ := mem_image.mp hC
    by_cases hu : u = T.label a
    · refine ⟨leafEdge T a, ?_⟩
      funext i
      rw [hu, cluster_label, splitCount_leafEdge, profile]
      have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨a⟩
      by_cases hi : i = a
      · subst hi
        simp only [ite_true, mem_erase, ne_eq, not_true_eq_false, false_and, ite_false,
          card_erase_of_mem (mem_univ i), card_univ]
        omega
      · simp [hi, card_erase_of_mem (mem_univ a)]
    · obtain ⟨p, hup, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hu
      refine ⟨⟨s(p, u), hup.symm⟩, ?_⟩
      funext i
      rw [cluster_eq_edgeSide T a hup.symm hd.symm]
      change splitCount T s(p, u) i = _
      rw [splitCount_eq hup.symm, profile]
      have := card_edgeSide_add hup.symm
      split_ifs <;> omega

-- The clusters, seen from the leaf of the taxon `15`, of the two trees on `16` taxa formed by
-- the rooted subtrees on `A = {0, 1, 2, 3}` (the caterpillar `((0, 1), 2), 3`),
-- `B = {4, 5, 6, 7}` (the balanced tree `(4, 5), (6, 7)`), `C = {8, 9, 10, 11}` (the
-- caterpillar `((8, 9), 10), 11`) and `D = {12, 13, 14, 15}` (the balanced tree
-- `(12, 13), (14, 15)`), with the central edge between `A ∪ C` and `B ∪ D` in the first tree
-- and between `A ∪ D` and `B ∪ C` in the second.
private def clusters₁ : Finset (Finset (Fin 16)) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {11}, {12}, {13}, {14},
    univ.erase 15, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {4, 5}, {6, 7}, {4, 5, 6, 7}, {8, 9},
    {8, 9, 10}, {8, 9, 10, 11}, {12, 13}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, {0, 1, 2, 3, 8, 9, 10, 11}}

private def clusters₂ : Finset (Finset (Fin 16)) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {11}, {12}, {13}, {14},
    univ.erase 15, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {4, 5}, {6, 7}, {4, 5, 6, 7}, {8, 9},
    {8, 9, 10}, {8, 9, 10, 11}, {12, 13}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, {4, 5, 6, 7, 8, 9, 10, 11}}

section Decide

attribute [local instance high] Finset.decidableDforallFinset

set_option maxRecDepth 100000 in
private theorem isBinaryHierarchy_clusters₁ :
    IsBinaryHierarchy (univ.erase (15 : Fin 16)) clusters₁ := by
  unfold IsBinaryHierarchy
  decide

set_option maxRecDepth 100000 in
private theorem isBinaryHierarchy_clusters₂ :
    IsBinaryHierarchy (univ.erase (15 : Fin 16)) clusters₂ := by
  unfold IsBinaryHierarchy
  decide

set_option maxRecDepth 100000 in
private theorem image_profile_clusters :
    clusters₁.image (profile (Fintype.card (Fin 16))) =
      clusters₂.image (profile (Fintype.card (Fin 16))) := by
  decide

set_option maxRecDepth 100000 in
private theorem card_image_profile_clusters :
    (clusters₁.image (profile (Fintype.card (Fin 16)))).card = 29 := by
  decide

-- Some set of the family with eight taxa contains two disjoint sets of the family with four
-- taxa, each of which contains a set of the family with three taxa.
private def HasTwoCaterpillars (S : Finset (Finset (Fin 16))) : Prop :=
  ∃ U ∈ S, U.card = 8 ∧ ∃ S₁ ∈ S, ∃ S₂ ∈ S, S₁ ⊆ U ∧ S₂ ⊆ U ∧ Disjoint S₁ S₂ ∧
    S₁.card = 4 ∧ S₂.card = 4 ∧ (∃ R ∈ S, R ⊆ S₁ ∧ R.card = 3) ∧ (∃ R ∈ S, R ⊆ S₂ ∧ R.card = 3)

private instance : DecidablePred HasTwoCaterpillars := fun S => by
  unfold HasTwoCaterpillars
  infer_instance

set_option maxRecDepth 100000 in
private theorem hasTwoCaterpillars₁ :
    HasTwoCaterpillars (clusters₁ ∪ clusters₁.image (·ᶜ)) := by
  decide

set_option maxRecDepth 100000 in
private theorem not_hasTwoCaterpillars₂ :
    ¬ HasTwoCaterpillars (clusters₂ ∪ clusters₂.image (·ᶜ)) := by
  decide

end Decide

private theorem HasTwoCaterpillars.image {S : Finset (Finset (Fin 16))}
    (h : HasTwoCaterpillars S) (σ : Fin 16 ≃ Fin 16) :
    HasTwoCaterpillars (S.image fun A => A.map σ.toEmbedding) := by
  obtain ⟨U, hU, hU8, S₁, hS₁, S₂, hS₂, h1U, h2U, hd, h14, h24, ⟨R₁, hR₁, hR₁S, hR₁3⟩,
    ⟨R₂, hR₂, hR₂S, hR₂3⟩⟩ := h
  exact ⟨_, mem_image_of_mem _ hU, by rw [card_map, hU8], _, mem_image_of_mem _ hS₁, _,
    mem_image_of_mem _ hS₂, map_subset_map.mpr h1U, map_subset_map.mpr h2U,
    (disjoint_map σ.toEmbedding).mpr hd, by rw [card_map, h14], by rw [card_map, h24],
    ⟨_, mem_image_of_mem _ hR₁, map_subset_map.mpr hR₁S, by rw [card_map, hR₁3]⟩,
    ⟨_, mem_image_of_mem _ hR₂, map_subset_map.mpr hR₂S, by rw [card_map, hR₂3]⟩⟩

/-- **Split counts and Shapley values do not determine the topology of the tree.** Call an
unrooted binary phylogenetic tree on a finite set $X$ of taxa a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$, and whose other vertices have degree $3$.
Removing an edge $k$ splits the taxa into two sides: those whose leaves are closer to one endpoint
of $k$ than to the other, and the rest. There are two such trees $T_1$ and $T_2$ on the same set
of $16$ taxa, with no graph isomorphism between them (labels ignored), and a bijection $\tau$ from
the edges of $T_1$ to those of $T_2$ such that $c_2(i, \tau(k)) = c_1(i, k)$ for every taxon $i$
and edge $k$ of $T_1$, where $c_j(i, k)$ is the number of taxa on the side of the edge $k$ of $T_j$
that contains $i$. Moreover, with $M_j[i, k] = (16 - c_j(i, k)) / (16\, c_j(i, k))$:

- $M_2[i, \tau(k)] = M_1[i, k]$ for every taxon $i$ and edge $k$ of $T_1$;
- a real vector $w$ indexed by the edges of $T_1$ satisfies $\sum_k M_1[i, k]\, w_k = 0$ for every
  taxon $i$ if and only if $w \circ \tau^{-1}$ satisfies the same equations with $M_2$;
- for every assignment of real lengths $\alpha$ to the edges of $T_1$, the Shapley values of the
  phylogenetic tree games of $T_1$ with the lengths $\alpha$ and of $T_2$ with the lengths
  $\alpha \circ \tau^{-1}$ agree at every taxon. The phylogenetic tree game of a tree with edge
  lengths gives a coalition $S$ the worth $PD(S)$, the sum of the lengths of the edges for which
  $S$ contains taxa on both sides, and the Shapley value of a taxon $i$ is
  $\sum_{S \ni i} \frac{(|S| - 1)!\,(16 - |S|)!}{16!} \bigl(PD(S) - PD(S \setminus \{i\})\bigr)$.

Source: Wicke and Fischer (2019), Theorem 4 and Theorem 6 (pp. 6 and 10 of
arXiv:1707.09908v2), proved there with the pair of trees that Remark 2 (p. 6) describes, for
positive edge lengths, with $PD(S)$ the total length of the smallest subtree connecting the taxa
of $S$; the proof that the two trees are not isomorphic, which the source takes as clear, and
the statement for real edge lengths are derived here. -/
theorem exists_not_iso_shapleyMatrix :
    ∃ T₁ T₂ : UnrootedBinaryTree (Fin 16), IsEmpty (T₁.G ≃g T₂.G) ∧
      ∃ τ : T₁.G.edgeSet ≃ T₂.G.edgeSet,
        (∀ i k, splitCount T₂ (τ k) i = splitCount T₁ k i) ∧
        (∀ i k, shapleyMatrix T₂ i (τ k) = shapleyMatrix T₁ i k) ∧
        (∀ w, (shapleyMatrix T₂).mulVec (w ∘ τ.symm) = 0 ↔ (shapleyMatrix T₁).mulVec w = 0) ∧
        ∀ α : T₁.G.edgeSet → ℝ,
          shapleyFormula (pdGame T₂ (α ∘ τ.symm)) = shapleyFormula (pdGame T₁ α) := by
  obtain ⟨T₁, hT₁⟩ := exists_clusterSet_eq 15 clusters₁ isBinaryHierarchy_clusters₁
  obtain ⟨T₂, hT₂⟩ := exists_clusterSet_eq 15 clusters₂ isBinaryHierarchy_clusters₂
  refine ⟨T₁, T₂, ⟨fun φ => ?_⟩, ?_⟩
  · have hsplits := edgeSplits_iso φ
    rw [← splitSet_eq_edgeSplits T₁ 15, ← splitSet_eq_edgeSplits T₂ 15, splitSet, splitSet,
      hT₁, hT₂] at hsplits
    have h := hasTwoCaterpillars₁.image (taxonPerm φ)
    rw [← hsplits] at h
    exact not_hasTwoCaterpillars₂ h
  · have himg₁ := image_splitCount T₁ 15
    have himg₂ := image_splitCount T₂ 15
    rw [hT₁] at himg₁
    rw [hT₂, ← image_profile_clusters] at himg₂
    have hE : ∀ T : UnrootedBinaryTree (Fin 16), Fintype.card T.G.edgeSet = 29 := by
      intro T
      have := card_edgeSet T
      rw [Fintype.card_fin] at this
      omega
    set P := clusters₁.image (profile (Fintype.card (Fin 16))) with hP
    let f₁ : T₁.G.edgeSet → P := fun e => ⟨fun i => splitCount T₁ e i, by
      rw [← himg₁]
      exact mem_image_of_mem _ (mem_univ e)⟩
    let f₂ : T₂.G.edgeSet → P := fun e => ⟨fun i => splitCount T₂ e i, by
      rw [← himg₂]
      exact mem_image_of_mem _ (mem_univ e)⟩
    have hf₁ : Function.Bijective f₁ := by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨?_, by rw [hE, Fintype.card_coe, hP, card_image_profile_clusters]⟩
      rintro ⟨g, hg⟩
      rw [← himg₁] at hg
      obtain ⟨e, -, rfl⟩ := mem_image.mp hg
      exact ⟨e, rfl⟩
    have hf₂ : Function.Bijective f₂ := by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨?_, by rw [hE, Fintype.card_coe, hP, card_image_profile_clusters]⟩
      rintro ⟨g, hg⟩
      rw [← himg₂] at hg
      obtain ⟨e, -, rfl⟩ := mem_image.mp hg
      exact ⟨e, rfl⟩
    let τ := (Equiv.ofBijective f₁ hf₁).trans (Equiv.ofBijective f₂ hf₂).symm
    have hτ : ∀ i k, splitCount T₂ (τ k) i = splitCount T₁ k i := by
      intro i k
      have := (Equiv.ofBijective f₂ hf₂).apply_symm_apply (f₁ k)
      exact congrFun (congrArg Subtype.val this) i
    have hM : ∀ i k, shapleyMatrix T₂ (Equiv.refl _ i) (τ k) = shapleyMatrix T₁ i k := by
      intro i k
      simp only [shapleyMatrix, Equiv.refl_apply, hτ]
    refine ⟨τ, hτ, hM, mulVec_reindex_eq_zero _ _ (Equiv.refl _) τ hM, fun α => ?_⟩
    rw [shapleyFormula_pdGame, shapleyFormula_pdGame]
    funext i
    exact mulVec_reindex _ _ (Equiv.refl _) τ hM α i

end Domains.Biology.Phylogenetics.UnrootedShapleyTransformation
