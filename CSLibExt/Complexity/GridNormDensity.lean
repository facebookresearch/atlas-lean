/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.GridRegularity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace Cslib.GridNormWanted

open Cslib.Complexity.GridRegularity Finset
open scoped BigOperators

private theorem pow_expect_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (n : ℕ) : (𝔼 i, f i) ^ n ≤ 𝔼 i, f i ^ n := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ => (Fintype.card ι : ℝ)⁻¹) f
    (fun _ _ => by positivity) (by simp [hc]) (fun i _ => hf i) n
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← mul_sum] using h

private theorem pow_expect_eq {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ℕ) :
    (𝔼 i, f i) ^ n = 𝔼 p : Fin n → ι, ∏ j, f (p j) := by
  simpa only [Fintype.piFinset_univ] using expect_pow univ f n

private theorem mean_as_expect {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → NNReal) :
    mean A = 𝔼 x, 𝔼 y, (A x y : ℝ) := by
  simp_rw [mean, Fintype.expect_eq_sum_div_card, ← sum_div]
  ring

private theorem grid_as_expect {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → NNReal)
    (k l : ℕ) : gridAverage A k l =
      𝔼 x : Fin k → X, 𝔼 y : Fin l → Y, ∏ i, ∏ j, (A (x i) (y j) : ℝ) := by
  simp_rw [gridAverage, Fintype.expect_eq_sum_div_card, ← sum_div]
  simp [Nat.cast_pow, div_div, mul_comm]

private theorem mean_pow_le_grid {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (A : X → Y → NNReal) (k l : ℕ) : (mean A) ^ (k * l) ≤ gridAverage A k l := by
  classical
  let f (x : X) (y : Fin l → Y) : ℝ := ∏ j, (A x (y j) : ℝ)
  have h : (mean A) ^ l ≤ 𝔼 y, 𝔼 x, f x y := calc
    (mean A) ^ l ≤ 𝔼 x, (𝔼 y, (A x y : ℝ)) ^ l := by
      rw [mean_as_expect]; exact pow_expect_le _ (fun _ => by positivity) _
    _ = 𝔼 x, 𝔼 y, f x y := by simp only [pow_expect_eq, f]
    _ = _ := expect_comm _ _ _
  rw [Nat.mul_comm k l, pow_mul, grid_as_expect]
  calc
    _ ≤ (𝔼 y, 𝔼 x, f x y) ^ k := by
      apply pow_le_pow_left₀ _ h
      rw [mean_as_expect]; positivity
    _ ≤ 𝔼 y, (𝔼 x, f x y) ^ k := pow_expect_le _ (fun _ => by dsimp [f]; positivity) _
    _ = 𝔼 y, 𝔼 x : Fin k → X, ∏ i, f (x i) y := by simp only [pow_expect_eq]
    _ = _ := expect_comm _ _ _

/-- **The grid norm bounds the density of a Boolean matrix.** Let $A$ be the $0$–$1$ matrix
of a Boolean relation on two nonempty finite sets. For positive integers $k$ and $l$, the
mean of its entries is at most its $(k,l)$-grid norm: the $kl$-th root of the mean product of
entries in a grid of $k$ rows and $l$ columns sampled uniformly with replacement.

Sources: Zander Kelley, Shachar Lovett and Raghu Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124 (2023),
arXiv:2308.12451; Amir Abboud, Nick Fischer, Zander Kelley, Shachar Lovett and Raghu Meka,
"New Graph Decompositions and Combinatorial Boolean Matrix Multiplication Algorithms",
STOC (2024), arXiv:2311.09095; Zander Kelley and Raghu Meka, "Strong Bounds for
3-Progressions", FOCS (2023), arXiv:2302.05537.
Kelley, Lovett and Meka, §4.1, Claim 4.2. The Boolean grid-norm density bound is proved here. -/
theorem grid_norm_ge_density {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (B : X → Y → Bool) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    density B ≤ gridNorm (fun x y => if B x y then 1 else 0) k l := by
  let A : X → Y → NNReal := fun x y => if B x y then 1 else 0
  change mean A ≤ (gridAverage A k l) ^ (1 / ((k * l : ℕ) : ℝ))
  rw [one_div, Real.le_rpow_inv_iff_of_pos, Real.rpow_natCast]
  · exact mean_pow_le_grid A k l
  · rw [mean_as_expect]; positivity
  · rw [grid_as_expect]; positivity
  · exact_mod_cast Nat.mul_pos hk hl

end Cslib.GridNormWanted
