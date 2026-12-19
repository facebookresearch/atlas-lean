/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Three-heap histories with paired unit removals -/

@[expose] public section
namespace MathlibExt.GameTheory.PairPlayCensus
open Finset

/-- **History of paired removals.** A move removes one counter from each of two different
positive heaps. In a game of $n$ moves on three heaps, mark the stages that omit the first
heap by $X$ and those that omit the second by $Y$. The unmarked stages omit the third. The
marks are disjoint subsets of $0,\ldots,n-1$; equal counters within a heap are not labeled.
The consumed counters at a prefix of $k$ stages are counted directly from those stage marks.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.8, p. 16, describes normal-play heap
reduction. The paired unit-removal histories are defined here. -/
def used (X Y : Finset ℕ) (k : ℕ) :=
  ((range k\X).card, (range k\Y).card, ((range k) ∩ (X ∪ Y)).card)

/-- **Exact play census at prescribed remainders.** Start from heaps $a,b,c$ and require
remainders $d,e,f$ after $n$ moves. Put $u=\max(0,n+d-a)$ and $v=\max(0,n+e-b)$. A history
exists exactly if $a+u=n+d$, $b+v=n+e$, $c=f+u+v$ and $u+v≤n$. In that case there are
$\binom n u\binom{n-u}v$ distinct histories, with no prefix overdrawing any heap. Otherwise
the count is zero. A history need not be maximal: it stops at a terminal position exactly
when at most one prescribed remainder is positive. No optimal-play assumption is made.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.8, p. 16, gives the ordinary Nim
setting. The endpoint test and paired-removal counts are proved here. -/
theorem census (n a b c d e f : ℕ) :
    let u := n + d - a; let v := n + e - b
    let ok := a + u=n + d ∧ b + v=n + e ∧ c=f + u + v ∧ u + v ≤ n
    let fits := fun X Y : Finset ℕ => X ⊆ range n ∧ Y ⊆ range n ∧ Disjoint X Y ∧
      (∀ k ≤ n, (used X Y k).1 ≤ a ∧ (used X Y k).2.1 ≤ b ∧ (used X Y k).2.2 ≤ c) ∧
      a=d + (used X Y n).1 ∧ b=e + (used X Y n).2.1 ∧ c=f + (used X Y n).2.2
    ∃ S : Finset (Σ _ : Finset ℕ, Finset ℕ), (∀ X Y, ⟨X, Y⟩ ∈ S ↔ fits X Y) ∧
      S.card=(if ok then n.choose u * (n - u).choose v else 0) ∧ (S.Nonempty ↔ ok) := by
  classical
  intro u v ok fits
  have ends (X Y : Finset ℕ) (sx : X ⊆ range n) (sy : Y ⊆ range n) (dis : Disjoint X Y) :
      used X Y n=(n - X.card, n - Y.card, X.card + Y.card) := by
    dsimp [used]; rw [card_sdiff_of_subset sx, card_sdiff_of_subset sy, card_range,
      inter_eq_right.mpr (union_subset sx sy), card_union_of_disjoint dis]
  have characterize X Y : fits X Y ↔ ok ∧ X ∈ (range n).powersetCard u ∧
      Y ∈ (range n\X).powersetCard v := by
    constructor
    · rintro ⟨sx, sy, dis, _, ha, hb, hc⟩; rw [ends X Y sx sy dis] at ha hb hc
      have xn := card_le_card sx; have yn := card_le_card sy
      have sz := card_le_card (union_subset sx sy)
      rw [card_union_of_disjoint dis, card_range] at sz
      simp only [card_range] at xn yn; dsimp at ha hb hc
      have cx : X.card=u := by dsimp [u]; omega
      have cy : Y.card=v := by dsimp [v]; omega
      refine ⟨by dsimp [ok]; omega, mem_powersetCard.mpr ⟨sx, cx⟩, mem_powersetCard.mpr ⟨?_, cy⟩⟩
      intro i h; exact mem_sdiff.mpr ⟨sy h, fun hx => disjoint_left.mp dis hx h⟩
    · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, x, y⟩; obtain ⟨sx, cx⟩ := mem_powersetCard.mp x
      obtain ⟨sd, cy⟩ := mem_powersetCard.mp y
      have sy := sd.trans sdiff_subset; have dis : Disjoint X Y := by
        exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sd hy)).2 hx
      have z := ends X Y sx sy dis; rw [cx, cy] at z
      refine ⟨sx, sy, dis, ?_, by rw [z]; dsimp; omega, by rw [z]; dsimp; omega,
        by rw [z]; dsimp; omega⟩
      intro k kn; have le := range_mono kn
      have h₁' := card_le_card (show range k\X ⊆ range n\X from
        fun i hi => mem_sdiff.mpr ⟨le (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩)
      have h₂' := card_le_card (show range k\Y ⊆ range n\Y from
        fun i hi => mem_sdiff.mpr ⟨le (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩)
      have h₃' := card_le_card (inter_subset_inter le (Subset.rfl : X ∪ Y ⊆ X ∪ Y))
      dsimp [used] at z ⊢; simp only [Prod.mk.injEq] at z; omega
  let S := ((range n).powersetCard u).sigma (fun X => (range n\X).powersetCard v)
  have card : S.card=n.choose u * (n - u).choose v := by
    dsimp [S]; rw [card_sigma]; have same X (h : X ∈ (range n).powersetCard u) :
        ((range n\X).powersetCard v).card=(n - u).choose v := by
      rw [card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp h).1,
        card_range, (mem_powersetCard.mp h).2]
    rw [sum_congr rfl same, sum_const, smul_eq_mul, card_powersetCard, card_range]
  by_cases yes : ok
  · refine ⟨S, fun X Y => by rw [characterize]; simp [S, yes], by simp [yes, card], ?_⟩
    have h : u + v ≤ n := yes.2.2.2
    have cp : 0 < S.card := by
      rw [card]; exact mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact iff_of_true (card_pos.mp cp) yes
  · exact ⟨∅, fun X Y => by rw [characterize]; simp [yes], by simp [yes], by simp [yes]⟩

end MathlibExt.GameTheory.PairPlayCensus
