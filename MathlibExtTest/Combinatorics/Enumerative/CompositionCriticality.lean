/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionCriticality
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Tests for the criticality of a composition schema

* The criticality is less, equal or greater exactly when $\tau_h < \rho_g$, $\tau_h = \rho_g$ or
  $\tau_h > \rho_g$.
* The supremum in the definition is the limit of $h(x)$ as $x$ increases to $\rho_h$.
* With $g(z) = h(z) = z$, both radii are infinite and $\tau_h = \infty$: the schema is critical,
  with $\tau_h = \rho_g = \infty$.
* With $g(z) = 1/(1 - z)$, of radius $1$, and $h(z) = z$: the schema is supercritical.
* With $g(z) = z$ and $h(z) = \sum_{n \ge 1} z^n / n^2$, of radius $1$, $\tau_h$ is finite: the
  schema is subcritical.
-/

open MathlibExt.Combinatorics.Enumerative.CompositionCriticality FormalMultilinearSeries Filter
  Topology Set
open scoped ENNReal NNReal

namespace MathlibExtTest.Combinatorics.Enumerative.CompositionCriticality

/-- The criticality is less exactly when $\tau_h < \rho_g$. -/
theorem compositionCriticality_eq_lt_iff (g h : ℕ → ℝ≥0) :
    compositionCriticality g h = .lt ↔
      (⨆ x : ℝ≥0∞, ⨆ _ : x < (ofScalars ℝ fun n ↦ (h n : ℝ)).radius,
          ∑' n, (h n : ℝ≥0∞) * x ^ n) < (ofScalars ℝ fun n ↦ (g n : ℝ)).radius :=
  compare_lt_iff_lt

/-- The criticality is equal exactly when $\tau_h = \rho_g$. -/
theorem compositionCriticality_eq_eq_iff (g h : ℕ → ℝ≥0) :
    compositionCriticality g h = .eq ↔
      (⨆ x : ℝ≥0∞, ⨆ _ : x < (ofScalars ℝ fun n ↦ (h n : ℝ)).radius,
          ∑' n, (h n : ℝ≥0∞) * x ^ n) = (ofScalars ℝ fun n ↦ (g n : ℝ)).radius :=
  compare_eq_iff_eq

/-- The criticality is greater exactly when $\tau_h > \rho_g$. -/
theorem compositionCriticality_eq_gt_iff (g h : ℕ → ℝ≥0) :
    compositionCriticality g h = .gt ↔
      (ofScalars ℝ fun n ↦ (g n : ℝ)).radius < ⨆ x : ℝ≥0∞,
        ⨆ _ : x < (ofScalars ℝ fun n ↦ (h n : ℝ)).radius, ∑' n, (h n : ℝ≥0∞) * x ^ n :=
  compare_gt_iff_gt

/-- The supremum in the definition is the limit of $h(x)$ as $x$ increases to $\rho_h$. -/
theorem tendsto_tau (h : ℕ → ℝ≥0) :
    Tendsto (fun x : ℝ≥0∞ ↦ ∑' n, (h n : ℝ≥0∞) * x ^ n)
      (𝓝[<] (ofScalars ℝ fun n ↦ (h n : ℝ)).radius)
      (𝓝 (⨆ x : ℝ≥0∞, ⨆ _ : x < (ofScalars ℝ fun n ↦ (h n : ℝ)).radius,
        ∑' n, (h n : ℝ≥0∞) * x ^ n)) := by
  have hmono : Monotone fun x : ℝ≥0∞ ↦ ∑' n, (h n : ℝ≥0∞) * x ^ n := fun a b hab ↦
    tsum_le_tsum fun n ↦ by gcongr
  simpa [sSup_image] using hmono.tendsto_nhdsLT (ofScalars ℝ fun n ↦ (h n : ℝ)).radius

/-- The series $z$ has infinite radius of convergence. -/
theorem radius_X :
    (ofScalars ℝ fun n ↦ ((if n = 1 then 1 else 0 : ℝ≥0) : ℝ)).radius = ∞ :=
  radius_eq_top_of_forall_image_add_eq_zero _ 2 fun m ↦
    ofScalars_eq_zero_of_scalar_zero _ (by simp)

/-- The series $z$ tends to infinity at its radius, so $\tau_h = \infty$ for $h(z) = z$. -/
theorem tau_X :
    (⨆ x : ℝ≥0∞, ⨆ _ : x < (ofScalars ℝ fun n ↦ ((if n = 1 then 1 else 0 : ℝ≥0) : ℝ)).radius,
      ∑' n, ((if n = 1 then 1 else 0 : ℝ≥0) : ℝ≥0∞) * x ^ n) = ∞ := by
  have hsum : ∀ x : ℝ≥0∞, ∑' n, ((if n = 1 then 1 else 0 : ℝ≥0) : ℝ≥0∞) * x ^ n = x := by
    intro x
    rw [tsum_eq_single 1 fun n hn ↦ by simp [hn]]
    simp
  simp only [radius_X, hsum, ENNReal.iSup_lt_eq_self]

/-- With $g(z) = h(z) = z$ the schema is critical, with $\tau_h = \rho_g = \infty$. -/
theorem compositionCriticality_X_X :
    compositionCriticality (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 1 then 1 else 0) =
      .eq :=
  (compositionCriticality_eq_eq_iff _ _).2 (by rw [tau_X, radius_X])

/-- The geometric series $1/(1 - z)$ has radius of convergence $1$. -/
theorem radius_geometric : (ofScalars ℝ fun _ ↦ ((1 : ℝ≥0) : ℝ)).radius = 1 := by
  rw [ofScalars_radius_eq_inv_of_tendsto ℝ _ one_ne_zero (by simp)]
  simp

/-- With $g(z) = 1/(1 - z)$ and $h(z) = z$ the schema is supercritical: $\tau_h = \infty > 1$. -/
theorem compositionCriticality_geometric_X :
    compositionCriticality (fun _ ↦ 1) (fun n ↦ if n = 1 then 1 else 0) = .gt :=
  (compositionCriticality_eq_gt_iff _ _).2 (by rw [tau_X, radius_geometric]; simp)

/-- The series $\sum_{n \ge 1} z^n / n^2$ has radius of convergence $1$. -/
theorem radius_dilog :
    (ofScalars ℝ fun n ↦ ((if n = 0 then 0 else 1 / (n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)).radius = 1 := by
  have hc : Tendsto (fun n : ℕ ↦
      ‖((if n.succ = 0 then 0 else 1 / (n.succ : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)‖ /
        ‖((if n = 0 then 0 else 1 / (n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)‖) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1)) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
    refine hlim.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn' : n ≠ 0 := by omega
    simp only [Nat.succ_ne_zero, hn', ite_false, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
      NNReal.coe_natCast, Nat.cast_succ, norm_div, norm_one, norm_pow, Real.norm_natCast]
    rw [Real.norm_of_nonneg (by positivity)]
    push_cast
    field_simp
  rw [ofScalars_radius_eq_inv_of_tendsto ℝ _ one_ne_zero (by simpa using hc)]
  simp

/-- With $g(z) = z$ and $h(z) = \sum_{n \ge 1} z^n / n^2$ the schema is subcritical:
$\tau_h \le \sum_{n \ge 1} 1 / n^2 < \infty = \rho_g$. -/
theorem compositionCriticality_X_dilog :
    compositionCriticality (fun n ↦ if n = 1 then 1 else 0)
      (fun n ↦ if n = 0 then 0 else 1 / (n : ℝ≥0) ^ 2) = .lt := by
  refine (compositionCriticality_eq_lt_iff _ _).2 ?_
  rw [radius_X, radius_dilog]
  have hsum : Summable fun n : ℕ ↦ (if n = 0 then 0 else 1 / (n : ℝ≥0) ^ 2 : ℝ≥0) := by
    rw [← NNReal.summable_coe]
    refine (Real.summable_one_div_nat_pow.2 one_lt_two).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ tsum_le_tsum fun n ↦ ?_)
    (lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 hsum))
  exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hx.le)

end MathlibExtTest.Combinatorics.Enumerative.CompositionCriticality
