/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Terminal domino placements on a finite strip -/

@[expose] public section
namespace MathlibExt.GameTheory.TerminalDominoCensus

open Finset

/-- **Gap encoding of a completed strip.** A strip of $n$ cells with $k$ nonoverlapping
dominoes has $k+1$ gaps of uncovered cells, counted before, between, and after the ordered
dominoes. A nonnegative integer gap vector determines the board by interleaving its gaps
and the $k$ dominoes. It fills exactly $n$ cells when $2k+\sum_i g_i=n$. It is terminal
when no gap fits another domino. Such a placement is reachable by laying its disjoint
dominoes in any order. Placements are counted with the strip oriented, not up to reflection.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.8, p. 33, describes the strip game.
The terminal gap representation is defined here. -/
def Terminal (n k : ℕ) (g : Fin (k + 1) → ℕ) := 2 * k + (∑ i, g i)=n ∧ ∀ i, g i ≤ 1

/-- **Terminal boards and all possible lengths of play.** A full play of $k$ moves on an
$n$-cell strip exists exactly when $2k≤n≤3k+1$. For those lengths the number of distinct
terminal boards is $\binom{k+1}{n-2k}$: the occupied singleton gaps specify the board
uniquely. When $n<2k$ the count is zero rather than a binomial with a truncated difference;
when $n>3k+1$ the binomial is zero. All intermediate integer lengths occur, including
the zero-move games for $n=0,1$. Different histories reaching the same board count once.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.8, p. 33, asks for winning play in
specific parity cases. The terminal-board count and attainable lengths are proved here. -/
theorem census (n k : ℕ) :
    (∃ g, Terminal n k g) ↔ 2 * k ≤ n ∧ n ≤ 3 * k + 1 := by
  classical
  constructor
  · rintro ⟨g, fill, cap⟩; have h := sum_le_sum (s := univ) fun i _ => cap i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h; omega
  · rintro ⟨lo, hi⟩; let G := (univ : Finset (Fin (k + 1))).filter fun i => i.val<n - 2 * k
    have card : G.card=n - 2 * k := by
      dsimp [G]; rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    refine ⟨fun i => if i ∈ G then 1 else 0, ?_, ?_⟩
    · rw [← card_filter]; simp [card, show 2 * k + (n - 2 * k)=n by omega]
    · intro i; dsimp only; split_ifs <;> omega

/-- **Exact terminal-board enumeration.** The canonical list of terminal gap vectors on
an oriented length-$n$ strip with $k$ dominoes has no repeated board. For $2k≤n$ it has
$\binom{k+1}{n-2k}$ members and otherwise it is empty. In the binomial's natural-number
form the gap count is $\max(0,n-2k)$; the separate length guard excludes overfull strips.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.8, p. 33, specifies legal placements.
The bijection with subsets of the gaps and enumeration are proved here. -/
theorem boards (n k : ℕ) :
    ∃ T : Finset (Fin (k + 1) → ℕ), (∀ g, g ∈ T ↔ Terminal n k g) ∧
      T.card=(if 2 * k ≤ n then (k + 1).choose (n - 2 * k) else 0) := by
  classical
  let mark (S : Finset (Fin (k + 1))) i : ℕ := if i ∈ S then 1 else 0
  have inj : Function.Injective mark := by
    intro S Q eq; ext i; have h := congrFun eq i; dsimp [mark] at h; split_ifs at h <;> simp_all
  by_cases fit : 2 * k ≤ n
  · let sets := (univ : Finset (Fin (k + 1))).powersetCard (n - 2 * k)
    refine ⟨sets.image mark, ?_, ?_⟩
    · intro g; constructor
      · intro h; obtain ⟨S, hS, rfl⟩ := mem_image.mp h; have sg := (mem_powersetCard.mp hS).2
        refine ⟨?_, ?_⟩
        · dsimp [mark]; rw [← card_filter]; simp [sg, show 2 * k + (n - 2 * k)=n by omega]
        · intro i; dsimp [mark]; split_ifs <;> omega
      · rintro ⟨fill, cap⟩; let S := univ.filter fun i => g i=1
        have eq : mark S=g := by
          funext i; dsimp [mark, S]; simp only [mem_filter, mem_univ, true_and]
          split_ifs <;> have h := cap i <;> omega
        refine mem_image.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, eq⟩
        have h : (∑ i, g i)=S.card := by rw [← eq]; dsimp [mark]; rw [← card_filter]; simp
        omega
    · rw [card_image_of_injective _ inj, card_powersetCard, card_univ, Fintype.card_fin,
        ite_eq_left fit]
  · refine ⟨∅, ?_, by simp [fit]⟩; intro g; simp only [notMem_empty, false_iff]
    rintro ⟨fill, _⟩; omega

end MathlibExt.GameTheory.TerminalDominoCensus
