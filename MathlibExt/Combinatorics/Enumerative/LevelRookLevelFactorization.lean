/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactorization
public import MathlibExt.Combinatorics.Enumerative.LevelRookLevelCounts
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Factorization by level numbers

The raw boundary ranks of a square Ferrers diagram have equal multisets.
The last-column corner of each nonempty zone is paired with the corresponding
level corner, so adding the zone remainder to both factors preserves the
product. The exact level-cell count identifies the resulting factors.

The mathematical result is Barrese, Loehr, Remmel and Sagan,
*Bijections on m-level Rook Placements*, European J. Combin. 57 (2016),
Theorem 26. The boundary-rank argument is an alternative to the source's
compression and m-transpose bijections.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- Let `m > 0` and let the Ferrers board have `n` weakly increasing column heights `b_i`,
each at most `m * n`. Put `c_i = b_i / m` using integer division. Let `a_l` count the
columns with `c_i ≤ l` and let `r_l` be the sum of `b_i % m` over the columns with `c_i = l`.
The zone product equals the product of `x - m * (a_l - l - 1) + r_l` over `0 ≤ l < n`. -/
theorem levelRookZoneProduct_eq_levelProduct (m : ℕ) (hm : 0 < m) (b : List ℕ)
    (hb : b.Pairwise (· ≤ ·)) (hbn : ∀ h ∈ b, h ≤ m * b.length) (x : ℤ) :
    levelRookZoneProduct m b x =
      ∏ l ∈ range b.length,
        (x - (m : ℤ) *
          ((ferrersPrefixCount b.length (fun i => b.getD i 0 / m) l : ℤ) - l - 1) +
            levelRookZoneRemainder m b l) := by
  classical
  let n := b.length
  let c (i : ℕ) := b.getD i 0 / m
  let f (z : ℤ) := x - (m : ℤ) * z
  let g (l : ℕ) := f ((ferrersPrefixCount n c l : ℤ) - l - 1) + levelRookZoneRemainder m b l
  have hheight (i : ℕ) (hi : i < n) : b.getD i 0 ≤ m * n := by
    rw [b.getD_eq_getElem _ hi]
    exact hbn _ (List.getElem_mem hi)
  have hc : ∀ i j, i ≤ j → j < n → c i ≤ c j := by
    intro i j hij hj
    dsimp only [c]
    rcases hij.eq_or_lt with rfl | hlt
    · rfl
    · rw [b.getD_eq_getElem _ (hlt.trans hj), b.getD_eq_getElem _ hj]
      exact Nat.div_le_div_right (List.pairwise_iff_getElem.mp hb _ _ _ _ hlt)
  have hbound : ∀ i < n, c i ≤ n := by
    intro i hi
    exact (Nat.div_le_div_right (c := m) (hheight i hi)).trans_eq
      (Nat.mul_div_cancel_left n hm)
  have htop : levelRookZoneRemainder m b n = 0 := by
    unfold levelRookZoneRemainder
    apply sum_eq_zero
    intro i hi
    have hi := mem_range.mp hi
    change (if c i = n then ((b.getD i 0 % m : ℕ) : ℤ) else 0) = 0
    by_cases he : c i = n
    · rw [ite_eq_left he]
      have hd := Nat.div_add_mod (b.getD i 0) m
      change b.getD i 0 / m = n at he
      rw [he] at hd
      have hhi := hheight i hi
      have hz : b.getD i 0 % m = 0 := by omega
      simp only [hz, Nat.cast_zero]
    · rw [ite_eq_right he]
  have hcol (i : ℕ) (hi : i < n) :
      levelRookZoneFactor m b x i =
        if i ∈ ferrersLastCorners n c then g (c i) else f ((i : ℤ) - c i) := by
    change x + (c i * m : ℕ) - (m : ℤ) * i +
      (if i + 1 = n ∨ c (i + 1) ≠ c i then levelRookZoneRemainder m b (c i) else 0) = _
    by_cases hiA : i ∈ ferrersLastCorners n c
    · obtain ⟨_, _, hlast⟩ := mem_filter.mp hiA
      rw [ite_eq_left hiA, ite_eq_left hlast]
      dsimp only [g, f]
      rw [ferrersBoundary_corner_rank n c hc i hiA]
      push_cast
      ring
    · have hcorr : (if i + 1 = n ∨ c (i + 1) ≠ c i then
          levelRookZoneRemainder m b (c i) else 0) = 0 := by
        by_cases hlast : i + 1 = n ∨ c (i + 1) ≠ c i
        · have he : c i = n := by
            have hle := hbound i hi
            by_contra hne
            exact hiA (mem_filter.mpr ⟨mem_range.mpr hi, by omega, hlast⟩)
          rw [ite_eq_left hlast, he, htop]
        · rw [ite_eq_right hlast]
      rw [ite_eq_right hiA, hcorr]
      dsimp only [f]
      push_cast
      ring
  have hrow (l : ℕ) (hl : l < n) :
      (if l ∈ ferrersOccupiedLevels n c then g l else
        f ((ferrersPrefixCount n c l : ℤ) - l - 1)) = g l := by
    by_cases hlB : l ∈ ferrersOccupiedLevels n c
    · rw [ite_eq_left hlB]
    · have hnot : l ∉ (range n).image c :=
        fun he => hlB (mem_filter.mpr ⟨mem_range.mpr hl, he⟩)
      have hrem : levelRookZoneRemainder m b l = 0 := by
        unfold levelRookZoneRemainder
        apply sum_eq_zero
        intro i hi
        have hne : c i ≠ l := fun he => hnot (mem_image.mpr ⟨i, hi, he⟩)
        change (if c i = l then ((b.getD i 0 % m : ℕ) : ℤ) else 0) = 0
        rw [ite_eq_right hne]
      rw [ite_eq_right hlB]
      simp only [g, hrem, add_zero]
  calc
    levelRookZoneProduct m b x =
        ∏ i ∈ range n, if i ∈ ferrersLastCorners n c then g (c i) else f ((i : ℤ) - c i) :=
      prod_congr rfl fun i hi => hcol i (mem_range.mp hi)
    _ = ∏ l ∈ range n, if l ∈ ferrersOccupiedLevels n c then g l else
        f ((ferrersPrefixCount n c l : ℤ) - l - 1) :=
      ferrersBoundary_modified_prod n c hc hbound f g
    _ = ∏ l ∈ range n, g l := prod_congr rfl fun l hl => hrow l (mem_range.mp hl)

/-- **Level-number factorization of the $m$-level rook polynomial.** Let $m \ge 1$ and let
$B = (b_1, \dots, b_n)$ be a Ferrers board, that is $b_1 \le \dots \le b_n$, with $b_i \le mn$ for
every $i$. Number the rows from $0$ at the bottom, so that column $i$ has the cells in rows
$0, \dots, b_i - 1$, and for $1 \le j \le n$ let $l_j$ be the number of cells of $B$ whose row $r$
satisfies $\lfloor r/m \rfloor = n - j$ (the $j$-th level from the top). Then for every integer $x$,
$$
\sum_{k=0}^{n} r_{k,m}(B)\, x\downarrow_{n-k,m} = \prod_{j=1}^{n} \bigl(x + l_j - m(j-1)\bigr),
$$
where $r_{k,m}(B)$ is the $k$-th $m$-level rook number of $B$ and
$x\downarrow_{k,m} = x(x-m)\cdots(x-(k-1)m)$ is the $m$-falling factorial.

The bound $b_i \le mn$ makes $B$ lie in $n$ levels, as in the paper's setting; without it the
formula fails ($m = 1$, $B = (2)$).

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Theorem 4 (Barrese, Loehr, Remmel and Sagan) (`integers-2024-A58-thm-4`). -/
theorem levelRookNumber_factorization_levels (m : ℕ) (hm : 1 ≤ m) (b : List ℕ)
    (hb : b.Pairwise (· ≤ ·)) (hbn : ∀ h ∈ b, h ≤ m * b.length) (x : ℤ) :
    ∑ k ∈ range (b.length + 1),
        (levelRookNumber m b k : ℤ) * mFallingFactorial x (b.length - k) m =
      ∏ j ∈ range b.length,
        (x + ((ferrersBoardCells b).filter fun c => c.2 / m = b.length - 1 - j).card - m * j) := by
  have hm0 : 0 < m := by omega
  let g (l : ℕ) : ℤ := x - (m : ℤ) *
    ((ferrersPrefixCount b.length (fun i => b.getD i 0 / m) l : ℤ) - l - 1) +
      levelRookZoneRemainder m b l
  have hzone :
      (∑ k ∈ range (b.length + 1),
        (levelRookNumber m b k : ℤ) * mFallingFactorial x (b.length - k) m) =
      levelRookZoneProduct m b x := by
    simpa only [levelRookZoneProduct, levelRookZoneFactor, levelRookZoneRemainder, sum_filter]
      using levelRookNumber_factorization_zones m hm b hb x
  have hlevel :
      (∏ j ∈ range b.length,
        (x + ((ferrersBoardCells b).filter fun c => c.2 / m = b.length - 1 - j).card - m * j)) =
      ∏ l ∈ range b.length, g l := by
    calc
      _ = ∏ j ∈ range b.length, g (b.length - 1 - j) := by
        apply prod_congr rfl
        intro j hj
        have hj := mem_range.mp hj
        rw [levelRookLevel_card_eq m hm0 b (b.length - 1 - j)]
        have ha : ferrersPrefixCount b.length (fun i => b.getD i 0 / m)
            (b.length - 1 - j) ≤ b.length := by
          exact (card_le_card (filter_subset _ _)).trans_eq (card_range b.length)
        have hl : ((b.length - 1 - j : ℕ) : ℤ) = (b.length : ℤ) - 1 - j := by omega
        dsimp only [g]
        rw [Nat.cast_sub ha, hl]
        ring
      _ = _ := prod_range_reflect g b.length
  exact hzone.trans ((levelRookZoneProduct_eq_levelProduct m hm0 b hb hbn x).trans hlevel.symm)

end

end MetaMathlibExt
