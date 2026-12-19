/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # The loss from fixing one priority boundary in asset-backed consideration -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriorityTrancheLoss
open Finset

/-- **Market value of a monotone split of ordered cash-flow layers.** Layer $i$ adds a
nonnegative increment $w_i$ to realized assets when the cash flow reaches that layer.
The two financiers value a unit of this layer at $a_i,b_i$ respectively (for example,
state-price tails). The first receives $x_i$ of its increment, the second the rest. Both
payout schedules are nondecreasing exactly when $0≤x_i≤w_i$ at each layer. Valuation is
linear within each layer. A senior cutoff $k$ gives the first financier all layers below
$k$ and no layers at or above $k$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns claims on
limited assets. The cash-flow layer pricing rule is defined here. -/
def price (n : ℕ) (w a b x : ℕ → ℝ) := ∑ i ∈ range n, (a i * x i + b i * (w i - x i))

/-- **Exact value sacrificed by a single priority switch.** With $n$ nonnegative cash
increments, unrestricted monotone splitting achieves $V=\sum_i w_i\max(a_i,b_i)$.
For a senior cutoff $k$ its shortfall sums $w_i\max(0,b_i-a_i)$ before $k$ and
$w_i\max(0,a_i-b_i)$ after it. The least such penalty over $0≤k≤n$ is exactly the value
of allowing more than one switch. It vanishes if and only if there is a cutoff with
no positive-width layer assigned to its strictly lower-valuing financier. Tied or
zero-width layers never force a loss. A cutoff is best exactly when no move across a
contiguous block in either direction improves its cumulative relative valuation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes assets
and claims. The single-switch loss and its complete cutoff test are proved here. -/
theorem priority (n : ℕ) (w a b : ℕ → ℝ) (width : ∀ i < n, 0 ≤ w i) :
    let V := ∑ i ∈ range n, w i * max (a i) (b i)
    let Z := fun k i : ℕ => if i < k then w i else 0
    let S := fun k => price n w a b (Z k)
    let g := fun i => w i * (a i - b i)
    let err := fun k =>
      ∑ i ∈ range n, w i * (if i < k then max 0 (b i - a i) else max 0 (a i - b i))
    let E := (range (n + 1)).inf' (by simp) err
    IsGreatest {v | ∃ x : ℕ → ℝ, (∀ i < n, x i ∈ Set.Icc 0 (w i)) ∧ price n w a b x=v} V ∧
      (∀ k, V - S k=err k) ∧ IsGreatest {v | ∃ k ≤ n, S k=v} (V - E) ∧
      (E=0 ↔ ∃ k ≤ n,∀ i < n, 0 < w i → if i < k then b i ≤ a i else a i ≤ b i) ∧
      ∀ k ≤ n, (S k=V - E ↔ (∀ j ≤ k, 0 ≤ ∑ i ∈ Ico j k, g i) ∧
        ∀ j, k ≤ j → j ≤ n → (∑ i ∈ Ico k j, g i) ≤ 0) := by
  classical
  intro V Z S g err E
  have top x (valid : ∀ i < n, x i ∈ Set.Icc 0 (w i)) : price n w a b x ≤ V := by
    apply sum_le_sum; intro i hi; have h := valid i (mem_range.mp hi)
    nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr (le_max_left (a i) (b i))),
      mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (le_max_right (a i) (b i)))]
  have gap k : V - S k=err k := by
    dsimp [V, S, price, err, Z]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> rcases le_total (a i) (b i) with l|l <;>
      simp [l, sub_nonneg.mpr l, sub_nonpos.mpr l] <;> ring
  have pp k i (hi : i < n) : 0 ≤ w i * (if i < k then max 0 (b i - a i) else max 0 (a i - b i)) :=
    mul_nonneg (width i hi) (by split_ifs <;> exact le_max_left ..)
  obtain ⟨m, hm, em⟩ := exists_mem_eq_inf' (s := range (n + 1)) (by simp) err
  change E=err m at em; have mn := Nat.le_of_lt_succ (mem_range.mp hm)
  have low k (hk : k ≤ n) : E ≤ err k := inf'_le err (mem_range.mpr (by omega))
  have maxS k (hk : k ≤ n) : S k ≤ V - E := by linarith only [gap k, low k hk]
  have edge j (hj : j<n) : S (j + 1) - S j=g j := by
    dsimp [S, price]; rw [← sum_sub_distrib]; calc
      _ = ∑ i ∈ range n, if i=j then g i else 0 := by
        apply sum_congr rfl; intro i _; dsimp [Z, g]; split_ifs <;> first | omega | subst_vars; ring
      _ = _ := by simp [mem_range.mpr hj]
  have walk {j k : ℕ} (jk : j ≤ k) (kn : k ≤ n) : ∑ i ∈ Ico j k, g i=S k - S j := by
    rw [← sum_Ico_sub S jk]; apply sum_congr rfl; intro i hi
    exact (edge _ ((mem_Ico.mp hi).2.trans_le kn)).symm
  refine ⟨⟨?_, by rintro _ ⟨x, v, rfl⟩; exact top x v⟩, gap,⟨⟨m, mn, by linarith only [gap m, em]⟩,
    by rintro _ ⟨k, h, rfl⟩; exact maxS k h⟩, ?_, ?_⟩
  · let x := fun i => if b i ≤ a i then w i else 0
    refine ⟨x, ?_, ?_⟩
    · intro i hi; dsimp [x]; split_ifs
      · exact ⟨width i hi, le_rfl⟩
      · exact ⟨le_rfl, width i hi⟩
    · apply sum_congr rfl; intro i _; dsimp [x]; split_ifs with h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right (le_of_not_ge h)]; ring
  · constructor
    · intro eq; refine ⟨m, mn, ?_⟩; intro i hi pos
      have zero := (sum_eq_zero_iff_of_nonneg (fun i hi => pp m i (mem_range.mp hi))).1
        (show err m=0 by rw [← em, eq]) i (mem_range.mpr hi)
      have h := (mul_eq_zero.mp zero).resolve_left pos.ne'; split_ifs at h ⊢ <;> grind
    · rintro ⟨k, hk, cut⟩; have zero : err k=0 := by
        apply sum_eq_zero; intro i hi; rcases eq_or_lt_of_le (width i (mem_range.mp hi)) with z|p
        · rw [← z, zero_mul]
        · have u := cut i (mem_range.mp hi) p; split_ifs at * <;> grind
      exact le_antisymm ((low k hk).trans_eq zero)
        (em ▸ sum_nonneg (fun i hi => pp m i (mem_range.mp hi)))
  · intro k kn; have mx : S k=V - E ↔ ∀ j ≤ n, S j ≤ S k := by
      constructor
      · intro h j jn; rw [h]; exact maxS _ jn
      · intro h; exact le_antisymm (maxS k kn) (by linarith only [h m mn, gap m, em])
    rw [mx]; constructor
    · intro h; exact ⟨fun j hj => by rw [walk hj kn]; linarith only [h j (hj.trans kn)],
        fun j kj jn => by rw [walk kj jn]; linarith only [h j jn]⟩
    · rintro ⟨l, r⟩ j jn; rcases le_total j k with jk|kj
      · have h := l j jk; rw [walk jk kn] at h; linarith
      · have h := r j kj jn; rw [walk kj jn] at h; linarith

end MathlibExt.GameTheory.PriorityTrancheLoss
