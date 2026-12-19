/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When restarted gain products tend to zero

For factors in `[0, 1]`, the accumulated loss `∑ (1 - q k)` controls the
product from both sides. The lower bound is one minus the loss; the upper
bound is the exponential of the negative loss. The products tend to zero
from every fixed restart exactly when the total loss diverges. Requiring
all restarts, rather than just the origin, accounts for zero factors.
-/

public section

open Filter Topology BigOperators

private def lossPrefix (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 - q k)

private theorem lossPrefix_add (q : ℕ → ℝ) (N n : ℕ) :
    lossPrefix q (N + n) = lossPrefix q N + lossPrefix (fun k ↦ q (N + k)) n := by
  induction n with
  | zero => simp [lossPrefix]
  | succ n ih =>
    have old : lossPrefix q (N + n + 1) = lossPrefix q (N + n) + (1 - q (N + n)) :=
      Finset.sum_range_succ _ _
    have shifted : lossPrefix (fun k ↦ q (N + k)) (n + 1) =
        lossPrefix (fun k ↦ q (N + k)) n + (1 - q (N + n)) := Finset.sum_range_succ _ _
    rw [Nat.add_succ, old, shifted, ih, add_assoc]

/-- The product of gains in `[0, 1]` is at least one minus the accumulated loss. -/
theorem one_sub_gain_loss_sum_le_prod (q : ℕ → ℝ) (h₀ : ∀ k, 0 ≤ q k)
    (h₁ : ∀ k, q k ≤ 1) (n : ℕ) :
    1 - (∑ k ∈ Finset.range n, (1 - q k)) ≤ ∏ k ∈ Finset.range n, q k := by
  let P (j : ℕ) : ℝ := ∏ k ∈ Finset.range j, q k
  change 1 - lossPrefix q n ≤ P n
  induction n with
  | zero => simp [lossPrefix, P]
  | succ n ih =>
    have hp : P (n + 1) = P n * q n := Finset.prod_range_succ _ _
    have hs : lossPrefix q (n + 1) = lossPrefix q n + (1 - q n) := Finset.sum_range_succ _ _
    have nonneg : 0 ≤ lossPrefix q n := Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (h₁ k)
    rw [hp, hs]
    calc
      1 - (lossPrefix q n + (1 - q n)) =
          (1 - lossPrefix q n) * q n - (1 - q n) * lossPrefix q n := by ring
      _ ≤ (1 - lossPrefix q n) * q n :=
        sub_le_self _ (mul_nonneg (sub_nonneg.mpr (h₁ n)) nonneg)
      _ ≤ P n * q n := mul_le_mul_of_nonneg_right ih (h₀ n)

/-- The product of nonnegative gains is at most the exponential of the negative sum of losses. -/
theorem gain_prod_le_exp_neg_loss_sum (q : ℕ → ℝ) (h₀ : ∀ k, 0 ≤ q k) (n : ℕ) :
    (∏ k ∈ Finset.range n, q k) ≤ Real.exp (-(∑ k ∈ Finset.range n, (1 - q k))) := by
  let P (j : ℕ) : ℝ := ∏ k ∈ Finset.range j, q k
  change P n ≤ Real.exp (-lossPrefix q n)
  induction n with
  | zero => simp [lossPrefix, P]
  | succ n ih =>
    have hp : P (n + 1) = P n * q n := Finset.prod_range_succ _ _
    have hs : lossPrefix q (n + 1) = lossPrefix q n + (1 - q n) := Finset.sum_range_succ _ _
    have hq : q n ≤ Real.exp (-(1 - q n)) := by
      linarith [Real.add_one_le_exp (-(1 - q n))]
    rw [hp, hs, neg_add, Real.exp_add]
    exact mul_le_mul ih hq (h₀ n) (Real.exp_nonneg _)

/-- Divergence of the loss sum forces the gain product to vanish from every fixed restart. -/
theorem tendsto_gainProduct_of_divergent_loss (q : ℕ → ℝ) (h₀ : ∀ k, 0 ≤ q k)
    (diverges : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - q k)) atTop atTop) (N : ℕ) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, q (N + k)) atTop (𝓝 0) := by
  have shift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
    exact hn.trans (by simpa only [Nat.add_comm] using Nat.le_add_right n N)
  have shifted : Tendsto (fun n ↦ lossPrefix q (N + n)) atTop atTop := diverges.comp shift
  have tail : Tendsto (lossPrefix (fun k ↦ q (N + k))) atTop atTop := by
    have h := Filter.tendsto_atTop_add_const_right atTop (-lossPrefix q N) shifted
    have eq (n : ℕ) : lossPrefix q (N + n) + -lossPrefix q N =
        lossPrefix (fun k ↦ q (N + k)) n := by rw [lossPrefix_add]; ring
    simpa only [eq] using h
  have expDecay := Real.tendsto_exp_neg_atTop_nhds_zero.comp tail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds expDecay
  · exact Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun k _ ↦ h₀ (N + k)
  · exact Eventually.of_forall fun n ↦ gain_prod_le_exp_neg_loss_sum _ (fun k ↦ h₀ (N + k)) n

/-- For gains in `[0, 1]`, decay after every fixed restart is equivalent to divergence of
accumulated loss. The reverse implication does not require strictly positive gains. -/
theorem restarted_gainProduct_tendsto_zero_iff_divergent_loss (q : ℕ → ℝ)
    (h₀ : ∀ k, 0 ≤ q k) (h₁ : ∀ k, q k ≤ 1) :
    (∀ N, Tendsto (fun n ↦ ∏ k ∈ Finset.range n, q (N + k)) atTop (𝓝 0)) ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - q k)) atTop atTop := by
  refine ⟨?_, tendsto_gainProduct_of_divergent_loss q h₀⟩
  intro decays
  apply tendsto_atTop.mpr
  intro b
  have hit : ∃ N, b ≤ lossPrefix q N := by
    apply Classical.byContradiction
    intro noHit
    have hs : Summable (fun k ↦ 1 - q k) :=
      summable_of_sum_range_le (fun k ↦ sub_nonneg.mpr (h₁ k))
        (fun n ↦ le_of_lt (lt_of_not_ge (fun h ↦ noHit ⟨n, h⟩)))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat (1 / 4) (by norm_num)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (decays N) (1 / 2) (by norm_num)
    have start := hN N le_rfl
    have finish := hN (N + m) (Nat.le_add_right N m)
    rw [Real.dist_eq, abs_lt] at start finish
    have small := hm m le_rfl
    rw [Real.dist_eq, sub_zero] at small
    have upper := (le_abs_self _).trans_lt small
    have lower := one_sub_gain_loss_sum_le_prod (fun k ↦ q (N + k))
      (fun k ↦ h₀ (N + k)) (fun k ↦ h₁ (N + k)) m
    change 1 - lossPrefix (fun k ↦ q (N + k)) m ≤ ∏ k ∈ Finset.range m, q (N + k) at lower
    have split := lossPrefix_add q N m
    dsimp only [lossPrefix] at split lower
    linarith [start.1, finish.2]
  obtain ⟨N, hN⟩ := hit
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ hN.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hn))
    (fun k _ _ ↦ sub_nonneg.mpr (h₁ k))
