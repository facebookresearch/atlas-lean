/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import MathlibExt.GameTheory.SpragueGrundyZero
import MathlibExt.GameTheory.ChocolateBarNSPropertyExistsOfLtXor
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic

/-!
# Silver Dollar on a single strip

Coins have no distinguished type. We list occupied natural-numbered cells in decreasing order,
so the first entry is the rightmost coin. All moves lower the sum of the coordinates; a finite
input position therefore needs no additional right boundary.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §§1.2–1.3, pp. 3–5; the single-strip formula on p. 5 is recalled there
from Berlekamp, Conway and Guy, *Winning Ways*, Chapter 11.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SilverDollar

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy

/-- **Legal slides on a coin strip.** For a list of occupied cells in strictly decreasing order
(cell $0$ is the left endpoint), enumerate the positions obtained by sliding one coin left.
The destination must be smaller than the original cell and larger than every coin to its left;
all remaining coins stay fixed. There is no special coin. The empty list has no moves.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.2, pp. 3–4 (single-strip rules). -/
def slides : List ℕ → Finset (List ℕ)
  | [] => ∅
  | a :: xs => ((range a).filter (fun b => ∀ c ∈ xs, c < b)).image (fun b => b :: xs) ∪
      (slides xs).image (List.cons a)

private theorem slide_cases {a : ℕ} {xs q : List ℕ} (h : q ∈ slides (a :: xs)) :
    (∃ b < a, (∀ c ∈ xs, c < b) ∧ q = b :: xs) ∨ (∃ ys ∈ slides xs, q = a :: ys) := by
  simpa [slides, eq_comm, and_assoc] using h

private theorem move_head {a b : ℕ} {xs : List ℕ} (h : b < a) (hb : ∀ c ∈ xs, c < b) :
    b :: xs ∈ slides (a :: xs) := by
  apply mem_union_left
  exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_range.mpr h, hb⟩, rfl⟩

private theorem move_tail {xs ys : List ℕ} (a : ℕ) (h : ys ∈ slides xs) :
    a :: ys ∈ slides (a :: xs) := mem_union_right _ (mem_image_of_mem _ h)

/-- **Strict descent of strip positions.** For lists of natural cell numbers, every step in
`slides` strictly lowers the sum of the occupied coordinates. In particular, legal play on a
strictly decreasing input cannot continue indefinitely.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.2, pp. 3–4. The coordinate-sum bound is proved here. -/
theorem sum_lt_of_slide {xs ys : List ℕ} (h : ys ∈ slides xs) : ys.sum < xs.sum := by
  induction xs generalizing ys with
  | nil => simp [slides] at h
  | cons a xs ih =>
    rcases slide_cases h with ⟨b, hb, -, rfl⟩ | ⟨ys, hy, rfl⟩
    · simp [hb]
    · simpa using ih hy

private theorem below_of_slide {a : ℕ} {xs ys : List ℕ} (h : ys ∈ slides xs)
    (hx : ∀ c ∈ xs, c < a) : ∀ c ∈ ys, c < a := by
  induction xs generalizing ys with
  | nil => simp [slides] at h
  | cons b xs ih =>
    obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp hx
    rcases slide_cases h with ⟨c, hc, -, rfl⟩ | ⟨ys, hy, rfl⟩
    · exact List.forall_mem_cons.mpr ⟨hc.trans hb, ht⟩
    · exact List.forall_mem_cons.mpr ⟨hb, ih hy ht⟩

private theorem ordered_of_slide {xs ys : List ℕ} (h : ys ∈ slides xs) (hx : xs.Pairwise (· > ·)) :
    ys.Pairwise (· > ·) := by
  induction xs generalizing ys with
  | nil => simp [slides] at h
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hx
    rcases slide_cases h with ⟨b, -, hb, rfl⟩ | ⟨ys, hy, rfl⟩
    · exact List.pairwise_cons.mpr ⟨hb, ht⟩
    · exact List.pairwise_cons.mpr ⟨below_of_slide hy ha, ih hy ht⟩

/-- **Normal-play strip game.** From strictly decreasing occupied cell numbers, two players
alternate legal leftward slides on one strip; a player unable to slide loses. A move decreases
the sum of cell numbers. The starting list may be empty and cell $0$ may be occupied.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §§1.1–1.2, pp. 2–4. The ranked game representation is given here. -/
def game (p : List ℕ) : ImpartialGame where
  Pos := List ℕ
  eqDec := inferInstance
  moves := slides
  rank := List.sum
  rank_lt := fun _ _ h => sum_lt_of_slide h
  start := p

/-- **Alternating gap xor.** For a strictly decreasing list of distinct occupied cells, pair
consecutive entries starting on the right. Each pair $a>b$ contributes the number of empty
cells between its two coins, $a-b-1$. A leftover leftmost coin contributes its coordinate,
the number of cells before it. Combine the contributions by bitwise xor; the empty xor is zero.
On arbitrary lists natural subtraction truncates, so the pair term is $\max(a-b-1,0)$.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.3, p. 5, unnumbered two-case formula. -/
def gapXor : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: xs => (a - b - 1) ^^^ gapXor xs

private theorem xor_reduce {a b k : ℕ} (h : k < a ^^^ b) :
    (∃ u < a, k = u ^^^ b) ∨ ∃ v < b, k = a ^^^ v := by
  simpa using HasNSProperty.exists_of_lt_xor (hasNSProperty_const a) (le_refl a) h

private theorem avoids : ∀ {p q : List ℕ}, p.Pairwise (· > ·) → q ∈ slides p → gapXor q ≠ gapXor p
  | [], _, _, h => by simp [slides] at h
  | [a], _, _, h => by
    rcases slide_cases h with ⟨b, hb, -, rfl⟩ | ⟨ys, hy, -⟩
    · exact hb.ne
    · simp [slides] at hy
  | a :: b :: xs, _, hp, h => by
    have hab : b < a := (List.pairwise_cons.mp hp).1 b (by simp)
    rcases slide_cases h with ⟨c, hc, hbc, rfl⟩ | ⟨ys, hy, rfl⟩
    · have hb := hbc b (by simp)
      exact fun he => by have := Nat.xor_left_inj.mp he; omega
    · rcases slide_cases hy with ⟨c, hc, -, rfl⟩ | ⟨zs, hz, rfl⟩
      · exact fun he => by have := Nat.xor_left_inj.mp he; omega
      · exact fun he => avoids (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2 hz
          (Nat.xor_right_inj.mp he)

private theorem reaches : ∀ {p : List ℕ} {k : ℕ}, p.Pairwise (· > ·) → k < gapXor p →
    ∃ q ∈ slides p, gapXor q = k
  | [], _, _, h => by exact (Nat.not_lt_zero _ h).elim
  | [a], k, _, h => ⟨[k], move_head h (by simp), rfl⟩
  | a :: b :: xs, k, hp, h => by
    have hab : b < a := (List.pairwise_cons.mp hp).1 b (by simp)
    have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1
    rcases xor_reduce (a := a-b-1) (b := gapXor xs) h with ⟨m, hm, rfl⟩ | ⟨v, hv, rfl⟩
    · let c := b + 1 + m
      have hc : c < a := by dsimp [c]; omega
      refine ⟨c :: b :: xs, move_head hc (List.forall_mem_cons.mpr ⟨by dsimp [c]; omega, ?_⟩), ?_⟩
      · exact fun j hj => lt_trans (hb j hj) (by dsimp [c]; omega)
      · change (c - b - 1) ^^^ gapXor xs = m ^^^ gapXor xs
        rw [show c - b - 1 = m by dsimp [c]; omega]
    · obtain ⟨qs, hq, he⟩ := reaches (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2 hv
      exact ⟨a :: b :: qs, move_tail a (move_tail b hq), congrArg ((a-b-1) ^^^ ·) he⟩

/-- **Silver Dollar has the nim-value of its paired gaps.** For any strictly decreasing list
of occupied natural cells on a single strip, with no distinguished coin, one legal move slides
one coin left without passing or landing on another. Under last-move-wins play the game is
equivalent to a Nim heap of size `gapXor p`: xor the intervening empty-cell counts in pairs
formed from the right and include the origin gap of an unpaired coin. Equivalence here means
that adding any impartial game gives the same winning status in both sums. For a pair $a>b$ the
gap is $\max(a-b-1,0)$, where the maximum expresses natural-number subtraction.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.3, p. 5, the unnumbered display for ordinary Silver Dollar, citing
*Winning Ways*, Chapter 11. The equivalence for the explicit slide game is proved here. -/
theorem equiv_nimHeap_gapXor (p : List ℕ) (hp : p.Pairwise (· > ·)) :
    SpragueGrundy.Equiv (game p) (nimHeap (gapXor p)) := by
  induction p using (measure List.sum).wf.induction with
  | h p ih =>
    obtain ⟨n, hn⟩ := sprague_grundy (game p)
    have hmex := spragueGrundyValue_eq_mex_options (game p) n hn
    rcases lt_trichotomy n (gapXor p) with hlt | he | hgt
    · obtain ⟨q, hq, he⟩ := reaches hp hlt
      have hqv := ih q (sum_lt_of_slide hq) (ordered_of_slide hq hp)
      exact (hmex.1 q hq (he ▸ hqv)).elim
    · exact he ▸ hn
    · obtain ⟨q, hq, hg⟩ := hmex.2 _ hgt
      have hqv := ih q (sum_lt_of_slide hq) (ordered_of_slide hq hp)
      have he := (equiv_nimHeap_iff_eq_of_equiv_nimHeap hqv _).mp hg
      exact (avoids hp hq he.symm).elim

/-- **Losing positions and winning slides.** On one strip with ordinary coins at distinct natural
cells listed in decreasing order, a player who cannot move loses. The player to move loses under
optimal play exactly when the xor of the right-paired empty gaps (including the origin gap for
odd length) vanishes. Otherwise some legal slide leaves a losing position for the opponent.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.1, p. 3 and §1.3, p. 5. The winning-slide statement for the coordinate
representation is proved here. -/
theorem losing_iff_and_winning_slide (p : List ℕ) (hp : p.Pairwise (· > ·)) :
    (IsP (game p) p ↔ gapXor p = 0) ∧
    (gapXor p ≠ 0 → ∃ q ∈ slides p, IsP (game q) q) := by
  have status (s : List ℕ) (hs : s.Pairwise (· > ·)) :=
    isP_start_iff_of_equiv_nimHeap (game s) _ (equiv_nimHeap_gapXor s hs)
  refine ⟨status p hp, fun h => ?_⟩
  obtain ⟨q, hq, he⟩ := reaches hp (Nat.pos_of_ne_zero h)
  exact ⟨q, hq, (status q (ordered_of_slide hq hp)).2 he⟩

end MathlibExt.GameTheory.SilverDollar
