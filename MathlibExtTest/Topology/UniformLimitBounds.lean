/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.UniformLimitBounds

open Filter Set Topology

-- Peaks at distinct points: the pointwise limit is zero even at the peak locations.
example : ∃ (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ), Function.Injective x ∧ (∀ n, f n (x n) = 1) ∧
    Tendsto (fun n ↦ f n (x 0)) atTop (𝓝 0) := by
  obtain ⟨f, x, hx, hmem, h1, hlim⟩ := Real.exists_unit_peaks_tendsto_zero
  exact ⟨f, x, hx, h1, hlim (x 0) (hmem 0)⟩

-- No such sequence converges uniformly to zero on the unit interval.
example (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (hx : Function.Injective x) (hmem : ∀ n, x n ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ n, f n (x n) = 1) : ¬ TendstoUniformlyOn f 0 atTop (Icc (0 : ℝ) 1) :=
  fun hu ↦ Real.not_exists_unit_peaks_tendstoUniformlyOn_zero ⟨f, x, hx, hmem, h1, hu⟩

-- Distinctness is not needed: a peak repeated at the single point `1 / 2` also fails.
example (f : ℕ → ℝ → ℝ) (h1 : ∀ n, f n (1 / 2) = 1) :
    ¬ TendstoUniformlyOn f 0 atTop (Icc (0 : ℝ) 1) :=
  fun hu ↦ Real.not_exists_unit_values_tendstoUniformlyOn_zero
    ⟨f, fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩, h1, hu⟩

-- Constant shifts of a bounded function are eventually bounded.
example (F : ℝ → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ B, ∀ x ∈ (univ : Set ℝ), |F x + 1 / ((n : ℝ) + 1)| ≤ B := by
  refine Real.eventually_bounded_of_tendstoUniformlyOn (F := F) ?_ ⟨1, fun x _ ↦ hF x⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    x _
  rw [Real.dist_eq, show F x - (F x + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring, abs_neg,
    abs_of_pos (by positivity)]
  exact hn

-- A common bound survives the limit: `x ^ n` on the unit interval stays in `[-1, 1]`.
example (F : ℝ → ℝ) (hp : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 (F x))) :
    ∀ x ∈ Icc (0 : ℝ) 1, |F x| ≤ 1 :=
  Real.abs_le_of_tendsto_of_abs_le (fun n x hx ↦ by
    rw [abs_of_nonneg (pow_nonneg hx.1 n)]; exact pow_le_one₀ hx.1 hx.2) hp

-- The square root is a uniform limit of Lipschitz functions but is not itself Lipschitz.
example : ¬ ∃ K, LipschitzOnWith K (fun x : ℝ ↦ √x) (Icc 0 1) :=
  Real.exists_lipschitz_tendstoUniformlyOn_sqrt.choose_spec.2.2

-- The square-root example has no common Lipschitz constant; with one (here `2`), Mathlib's
-- closedness of Lipschitz maps passes it to the pointwise limit, as Exercise 6.2.18(b) asks.
example (F : ℝ → ℝ) (hp : ∀ x ∈ (univ : Set ℝ),
    Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1) + x) atTop (𝓝 (F x))) :
    LipschitzOnWith 2 F univ := by
  -- Mathlib: Lipschitz maps with a fixed constant form a closed set for pointwise convergence.
  refine lipschitzOnWith_iff_restrict.mpr <|
    (isClosed_setOfPred_lipschitzWith (α := (univ : Set ℝ)) (β := ℝ) 2).mem_of_tendsto
      (tendsto_pi_nhds.mpr (fun x : (univ : Set ℝ) ↦ hp x x.2) :
        Tendsto (fun n : ℕ ↦ (univ : Set ℝ).domRestrict (fun x ↦ x / ((n : ℝ) + 1) + x)) atTop
          (𝓝 ((univ : Set ℝ).domRestrict F)))
      (.of_forall fun n ↦ LipschitzOnWith.to_restrict ?_)
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hn : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have : x / ((n : ℝ) + 1) + x - (y / ((n : ℝ) + 1) + y) = (1 / ((n : ℝ) + 1) + 1) * (x - y) := by
    field_simp
  rw [this, abs_mul, abs_of_pos (by positivity)]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
