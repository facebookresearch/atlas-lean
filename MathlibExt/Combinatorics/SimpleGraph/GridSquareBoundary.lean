/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Expander
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# A square obstructs vertex expansion in finite grids

In the Cartesian product of two path graphs, the external neighbourhood of an interior square
consists of four strips. Its corners have no diagonal neighbours. Thus the ratio of the number
of outside neighbours to the number of vertices in the square is exactly $4/k$ for side $k$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint author draft
of 8 January 2007, §7.5, Figure 7.1, printed p. 125,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses a square in a grid to rule out a positive uniform expansion constant. Here the
finite grid has no wraparound and the counted boundary is the external vertex neighbourhood.
-/

public section

namespace SimpleGraph.GridSquare

open Finset

private abbrev Side (k r : ℕ) := Fin (k + r + 2)
private def left (k r : ℕ) : Side k r := ⟨1, by omega⟩
private def right (k r : ℕ) : Side k r := ⟨k, by omega⟩
private def after (k r : ℕ) : Side k r := ⟨k + 1, by omega⟩
private def inside (k r : ℕ) := Icc (left k r) (right k r)
private def endPts (k r : ℕ) : Finset (Side k r) := {0, after k r}

/-- **Interior square in a finite path grid.**
In the grid of side $k + r + 2$, take vertices with both coordinates in $1,\ldots,k$. There is at
least one layer of unused vertices in every direction. For $k=0$ the square is empty.

Source: Arora and Barak, 8 January 2007 draft, §7.5, Figure 7.1, p. 125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The coordinate placement specifies an
interior copy of the square in the source's finite grid. -/
def square (k r : ℕ) : Finset (Fin (k + r + 2) × Fin (k + r + 2)) :=
  inside k r ×ˢ inside k r

private theorem in_iff {k r} {z : Side k r} : z ∈ inside k r ↔ 1 ≤ z.val ∧ z.val ≤ k := by
  rw [inside, Finset.mem_Icc]; rfl

private theorem end_iff {k r} {z : Side k r} : z ∈ endPts k r ↔ z.val = 0 ∨ z.val = k + 1 := by
  simp only [endPts, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_zero, after]

private theorem line {k r : ℕ} (hk : 0 < k) (z : Side k r) (hz : z ∉ inside k r) :
    (∃ u ∈ inside k r, (pathGraph (k + r + 2)).Adj u z) ↔ z ∈ endPts k r := by
  rw [end_iff, in_iff] at *
  constructor
  · rintro ⟨u, hu, ha⟩
    rw [in_iff] at hu; rw [pathGraph_adj] at ha; omega
  · rintro (h | h)
    · refine ⟨left k r, in_iff.mpr ⟨le_rfl, hk⟩, pathGraph_adj.mpr (Or.inr ?_)⟩
      change z.val + 1 = 1; omega
    · refine ⟨right k r, in_iff.mpr ⟨hk, le_rfl⟩, pathGraph_adj.mpr (Or.inl ?_)⟩
      exact h.symm

private theorem ends_out {k r} {z : Side k r} (h : z ∈ endPts k r) : z ∉ inside k r := by
  rw [end_iff] at h; rw [in_iff]; omega

private theorem boundary {k r : ℕ} (hk : 0 < k) :
    ((pathGraph (k + r + 2)) □ (pathGraph (k + r + 2))).externalNeighborSet (square k r) =
      ↑((endPts k r ×ˢ inside k r) ∪ (inside k r ×ˢ endPts k r)) := by
  ext ⟨a, b⟩
  simp only [mem_externalNeighborSet, square, mem_coe, mem_union, mem_product, Prod.exists,
    boxProd_adj]
  constructor
  · rintro ⟨hout, u, v, ⟨hu, hv⟩, ⟨ha, rfl⟩ | ⟨hb, rfl⟩⟩
    · exact Or.inl ⟨(line hk a (fun hx ↦ hout ⟨hx, hv⟩)).mp ⟨u, hu, ha⟩, hv⟩
    · exact Or.inr ⟨hu, (line hk b (fun hx ↦ hout ⟨hu, hx⟩)).mp ⟨v, hv, hb⟩⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · obtain ⟨u, hu, hx⟩ := (line hk a (ends_out ha)).mpr ha
      exact ⟨fun h ↦ ends_out ha h.1, u, b, ⟨hu, hb⟩, Or.inl ⟨hx, rfl⟩⟩
    · obtain ⟨v, hv, hx⟩ := (line hk b (ends_out hb)).mpr hb
      exact ⟨fun h ↦ ends_out hb h.2, a, v, ⟨ha, hv⟩, Or.inr ⟨hx, rfl⟩⟩

/-- **An interior square has exactly four outside neighbours per unit of side length.**
For $k>0$ a square of side $k$ in this finite grid has $k^2$ vertices and exactly $4k$ distinct
external neighbours. Each of the four strips contains $k$ vertices; none contains a diagonal
corner. The result requires a surrounding layer, not periodic boundary conditions.

Source: Arora and Barak, 8 January 2007 draft, §7.5, Figure 7.1, p. 125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives a linear boundary bound;
the exact count uses the stated path-product convention. -/
theorem square_counts (k r : ℕ) (hk : 0 < k) :
    (square k r).card = k ^ 2 ∧
    (((pathGraph (k + r + 2)) □ (pathGraph (k + r + 2))).externalNeighborSet
      (square k r)).ncard = 4 * k := by
  have hI : (inside k r).card = k := by simp [inside, Fin.card_Icc, left, right]
  have hE : (endPts k r).card = 2 := by
    have h : (0 : Side k r) ≠ after k r := by
      intro he; have := congrArg Fin.val he; simp [after] at this
    simp [endPts, h]
  have dis : Disjoint (endPts k r ×ˢ inside k r) (inside k r ×ˢ endPts k r) := by
    apply Finset.disjoint_left.mpr; intro z h1 h2
    exact ends_out (mem_product.mp h1).1 (mem_product.mp h2).1
  constructor
  · simp [square, card_product, hI, pow_two]
  · rw [boundary hk, Set.ncard_coe_finset, card_union_of_disjoint dis]
    simp [card_product, hI, hE]; omega

/-- **No positive uniform vertex-expansion constant works for all square grids.**
For every real $h>0$ there are arbitrarily large side lengths whose finite path grids fail the
uniform vertex-expander condition at $h$. The witnessing square occupies at most half the grid;
its outside-to-inside ratio is $4/k$, which eventually falls strictly below $h$.

Source: Arora and Barak, 8 January 2007 draft, §7.5, Figure 7.1, p. 125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the grid obstruction, not a claim
about arbitrary planar graph families. -/
theorem arbitrarily_large_bad_grids (h : ℝ) (hh : 0 < h) (N : ℕ) :
    ∃ n ≥ N, ¬((pathGraph n) □ (pathGraph n)).IsUniformVertexExpander h := by
  obtain ⟨t, ht⟩ := exists_nat_gt (4 / h)
  let k := max N t + 1
  have hk : 0 < k := Nat.succ_pos _
  have ht' : t ≤ k := by dsimp [k]; omega
  have hlarge : (4 : ℝ) < h * k := by
    have htk : (t : ℝ) ≤ k := by exact_mod_cast ht'
    have := (div_lt_iff₀ hh).mp (ht.trans_le htk); linarith
  refine ⟨k + k + 2, by dsimp [k]; omega, ?_⟩
  intro good
  have ⟨hi, he⟩ := square_counts k k hk
  have hb := good.2 (square k k) (by
    rw [Set.ncard_coe_finset, hi]; simp [Nat.card_eq_fintype_card]; nlinarith [sq_nonneg (k : ℝ)])
  rw [Set.ncard_coe_finset, hi, he] at hb
  push_cast at hb
  nlinarith [mul_lt_mul_of_pos_right hlarge (show (0 : ℝ) < k by exact_mod_cast hk)]

end SimpleGraph.GridSquare
