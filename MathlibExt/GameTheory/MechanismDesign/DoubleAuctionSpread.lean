/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # The pivotal spread in a unit double auction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DoubleAuctionSpread

open Finset

/-- **Surplus at a traded quantity.** Buyers are ordered by decreasing unit value $b_j$
and sellers by increasing unit cost $c_j$, from index zero. Pairing the first $q$ on each
side yields total gains from trade $W(q)=\sum_{j<q}(b_j-c_j)$. An agent can trade at most
one unit. Only entries below the number of available agents affect feasible trades.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, asks about bilateral
trade and VCG payments. This sorted multi-agent surplus is defined here. -/
def surplus (b c : ℕ → ℝ) (q : ℕ) := ∑ j ∈ range q, (b j - c j)

private def skip (a : ℕ → ℝ) (i j : ℕ) := if j < i then a j else a (j + 1)

private theorem skipped (a : ℕ → ℝ) (i q : ℕ) (hi : i ≤ q) :
    (∑ j ∈ range q, skip a i j)=(∑ j ∈ range (q + 1), a j) - a i := by
  induction q, hi using Nat.le_induction with
  | base =>
    rw [sum_range_succ, add_sub_cancel_right]; apply sum_congr rfl
    intro j hj; exact ite_eq_left (mem_range.mp hj)
  | succ q h ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := a) (n := q + 1)]
    simp [skip, not_lt.mpr h]; ring

private theorem peak (w : ℕ → ℝ) (k n : ℕ) (kn : k < n) (lo : ∀ j < k, 0 ≤ w j)
    (hi : ∀ j, k < j → w j ≤ 0) :
    IsGreatest {z : ℝ | ∃ q ≤ n, z=∑ j ∈ range q, w j} ((∑ j ∈ range k, w j) + max 0 (w k)) := by
  have upper (q) : (∑ j ∈ range q, w j) ≤ (∑ j ∈ range k, w j) + max 0 (w k) := by
    rcases le_or_gt q k with h | h
    · have eq := sum_Ico_eq_sub w h
      have nn := sum_nonneg (s := Ico q k) fun j hj => lo j (mem_Ico.mp hj).2
      linarith [le_max_left 0 (w k)]
    · have eq := sum_Ico_eq_sub w h
      have nn := sum_nonpos (s := Ico (k + 1) q) fun j hj => hi j (mem_Ico.mp hj).1
      rw [sum_range_succ] at eq; linarith [le_max_right 0 (w k)]
  refine ⟨?_, ?_⟩
  · rcases le_total (w k) 0 with h | h
    · exact ⟨k, kn.le, by simp [h]⟩
    · exact ⟨k + 1, kn, by rw [sum_range_succ, max_eq_right h]⟩
  · rintro _ ⟨q, _, rfl⟩; exact upper q

/-- **Competitive pivot prices and the deficit.** Take a sorted unit market with $n+1$
agents per side. Let $k+1≤n$ trades clear: $b_k≥c_k$ and $b_{k+1}≤c_{k+1}$. Deleting any
winning buyer leaves maximum surplus $W-b_i+L$, and deleting any winning seller leaves
$W+c_i-U$, where $W$ is the original optimum, $L=\max(c_k,b_{k+1})$, and
$U=\min(b_k,c_{k+1})$. Thus each winning buyer pays the lower competitive price $L$ and
each winning seller receives the upper price $U$ under the pivot rule. The deficit is the
number of trades times $U-L$. This width is the least of the marginal winning surplus,
the losing bid-ask spread, and the adjacent buyer and seller rank gaps. Ties are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, asks about bilateral
VCG, and Figure 16.2, p. 290, gives the externality payment. The multi-unit market formulas
with one unit per agent are proved here. -/
theorem pivots (b c : ℕ → ℝ) (hb : Antitone b) (hc : Monotone c) (i k n : ℕ) (win : i ≤ k)
    (edge : k < n) (on : c k ≤ b k) (off : b (k + 1) ≤ c (k + 1)) :
    let W := surplus b c (k + 1); let L := max (c k) (b (k + 1)); let U := min (b k) (c (k + 1))
    let del := fun (a : ℕ → ℝ) j => if j < i then a j else a (j + 1)
    IsGreatest {z : ℝ | ∃ q ≤ n + 1, z=surplus b c q} W ∧
      IsGreatest {z : ℝ | ∃ q ≤ n, z=surplus (del b) c q} (W - b i + L) ∧
      IsGreatest {z : ℝ | ∃ q ≤ n, z=surplus b (del c) q} (W + c i - U) ∧
      0 ≤ U - L ∧ U - L=min (min (b k - c k) (c (k + 1) - b (k + 1)))
        (min (b k - b (k + 1)) (c (k + 1) - c k)) := by
  intro W L U del
  have pre (j) (h : j < k) : c j ≤ b (j + 1) := (hc h.le).trans (on.trans (hb h))
  have post (j) (h : k < j) : b j ≤ c j := (hb h).trans (off.trans (hc h))
  have O := peak (fun j => b j - c j) k (n + 1) (by omega) (fun j h => by
    exact sub_nonneg.mpr ((pre j h).trans (hb (Nat.le_succ j))))
    (fun j h => sub_nonpos.mpr (post j h))
  have B := peak (fun j => del b j - c j) k n edge (fun j h => by
    dsimp [del]; split_ifs <;> linarith [pre j h, hb (Nat.le_succ j)]) (fun j h => by
    dsimp [del]; split_ifs <;> linarith [post j h, hb (Nat.le_succ j)])
  have C := peak (fun j => b j - del c j) k n edge (fun j h => by
    have l := hc (show j + 1 ≤ k by omega); dsimp [del]
    split_ifs <;> linarith [pre j h, hb h.le, on, hc h.le])
    (fun j h => by dsimp [del]; split_ifs <;> linarith [post j h, hc (Nat.le_succ j)])
  have bo := skipped b i k win; have co := skipped c i k win
  change (∑ j ∈ range k, del b j)=_ at bo; change (∑ j ∈ range k, del c j)=_ at co
  have base : W=(∑ j ∈ range (k + 1), b j)-∑ j ∈ range (k + 1), c j := sum_sub_distrib _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [W, surplus]; rw [sum_range_succ]; simpa only [max_eq_right (sub_nonneg.mpr on)] using O
  · convert B using 1
    · rfl
    rw [base, sum_sub_distrib, bo, sum_range_succ (f := c)]; dsimp [del, L]
    rw [ite_eq_right (not_lt.mpr win)]; rcases le_total (c k) (b (k + 1)) with h | h <;> grind
  · convert C using 1
    · rfl
    rw [base, sum_sub_distrib, co, sum_range_succ (f := b)]; dsimp [del, U]
    rw [ite_eq_right (not_lt.mpr win)]; rcases le_total (b k) (c (k + 1)) with h | h <;> grind
  · dsimp [U, L]; have a := hb (Nat.le_succ k); have b' := hc (Nat.le_succ k); grind

end MathlibExt.GameTheory.DoubleAuctionSpread
