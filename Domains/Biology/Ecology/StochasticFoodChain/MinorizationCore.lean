/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Flow
public import Mathlib

/-!
# Deterministic core of the minorization for the food chain

For a noise path `w` that stays within `1/2` of `0` up to time `t₀`, and a constant-drift shift
`u ∈ ℝⁿ` (the path `pathOf w t₀ u = w + (min t t₀ / t₀) • u`), the log-coordinate value
`ψ u = log (flow x (pathOf w t₀ u) t₀)` is a small Lipschitz perturbation of `u ↦ u + log x + w t₀`.
For small `t₀`, uniformly for `x` in a compact subset of the open orthant, `ψ` is injective-like
(bi-Lipschitz), covers the unit ball around `0`, and pulls Lebesgue measure back with a uniform
lower bound.
-/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain


open MeasureTheory Filter Set FoodChainFlow WantedExt.Biology.StochasticFoodChainWanted
open scoped NNReal Topology ENNReal

namespace Domains.Biology.Ecology.StochasticFoodChain.MinorCore
variable {n : ℕ}

/- The noise path shifted by a constant drift reaching `u` at time `t₀`. -/
noncomputable def pathOf (w : ℝ≥0 → Fin n → ℝ) (t₀ : ℝ≥0) (u : Fin n → ℝ) :
    ℝ≥0 → Fin n → ℝ :=
  fun t => w t + (((min t t₀ : ℝ≥0) : ℝ) / t₀) • u

theorem continuous_pathOf {w : ℝ≥0 → Fin n → ℝ} (hw : Continuous w) (t₀ : ℝ≥0)
    (u : Fin n → ℝ) : Continuous (pathOf w t₀ u) := by
  unfold pathOf
  have hc : Continuous fun t : ℝ≥0 => (((min t t₀ : ℝ≥0) : ℝ) / t₀) :=
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _
  exact hw.add (hc.smul continuous_const)

theorem pathOf_zero {w : ℝ≥0 → Fin n → ℝ} (hw0 : w 0 = 0) (t₀ : ℝ≥0) (u : Fin n → ℝ) :
    pathOf w t₀ u 0 = 0 := by
  simp [pathOf, hw0]

theorem pathOf_self (w : ℝ≥0 → Fin n → ℝ) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (u : Fin n → ℝ) :
    pathOf w t₀ u t₀ = w t₀ + u := by
  have : ((t₀ : ℝ) / t₀) = 1 := div_self (by exact_mod_cast ht₀.ne')
  simp [pathOf, this]

theorem pathOf_sub (w : ℝ≥0 → Fin n → ℝ) (t₀ : ℝ≥0) (u u' : Fin n → ℝ) (s : ℝ≥0) :
    pathOf w t₀ u s - pathOf w t₀ u' s = (((min s t₀ : ℝ≥0) : ℝ) / t₀) • (u - u') := by
  simp only [pathOf, smul_sub]; abel

theorem coef_le_one (s t₀ : ℝ≥0) : (((min s t₀ : ℝ≥0) : ℝ) / t₀) ≤ 1 := by
  rcases eq_or_ne t₀ 0 with h | h
  · simp [h]
  · rw [div_le_one (by positivity)]
    exact_mod_cast min_le_right s t₀

theorem coef_nonneg (s t₀ : ℝ≥0) : 0 ≤ (((min s t₀ : ℝ≥0) : ℝ) / t₀) := by positivity

theorem abs_pathOf_sub_le (w : ℝ≥0 → Fin n → ℝ) (t₀ : ℝ≥0) (u u' : Fin n → ℝ) (s : ℝ≥0)
    (k : Fin n) : |pathOf w t₀ u s k - pathOf w t₀ u' s k| ≤ ‖u - u'‖ := by
  have h := congrFun (pathOf_sub w t₀ u u' s) k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h, abs_mul, abs_of_nonneg (coef_nonneg s t₀)]
  have hn := norm_le_pi_norm (u - u') k
  rw [Real.norm_eq_abs, Pi.sub_apply] at hn
  calc _ ≤ 1 * |u k - u' k| := mul_le_mul_of_nonneg_right (coef_le_one s t₀) (abs_nonneg _)
    _ ≤ ‖u - u'‖ := by rw [one_mul]; exact hn

theorem pathOf_le (w : ℝ≥0 → Fin n → ℝ) (t₀ : ℝ≥0) (u : Fin n → ℝ) {s : ℝ≥0} {lam : ℝ}
    (hw : ‖w s‖ ≤ lam) (k : Fin n) : pathOf w t₀ u s k ≤ lam + ‖u‖ := by
  simp only [pathOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : w s k ≤ lam := (le_abs_self _).trans ((norm_le_pi_norm (w s) k).trans hw)
  have h2 : (((min s t₀ : ℝ≥0) : ℝ) / t₀) * u k ≤ ‖u‖ := by
    calc _ ≤ |(((min s t₀ : ℝ≥0) : ℝ) / t₀) * u k| := le_abs_self _
      _ = (((min s t₀ : ℝ≥0) : ℝ) / t₀) * |u k| := by
          rw [abs_mul, abs_of_nonneg (coef_nonneg s t₀)]
      _ ≤ 1 * ‖u‖ := by
          gcongr
          · exact coef_le_one s t₀
          · exact norm_le_pi_norm u k
      _ = ‖u‖ := one_mul _
  linarith

/- `bnd` is monotone in the time horizon. -/
theorem bnd_mono_T {A E W : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) {x : State n}
    (hx : x ∈ closedOrthant n) {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T') :
    ∀ m, bnd A E W T x m ≤ bnd A E W T' x m
  | 0 => by
    simp only [bnd]
    gcongr
    exact coordinate_nonneg hx 0
  | m + 1 => by
    simp only [bnd]
    have ih := bnd_mono_T (W := W) hA hE hx hT hTT' m
    have h0 := bnd_nonneg (A := A) (E := E) (W := W) (T := T) hx m
    have h1 : E * T * bnd A E W T x m ≤ E * T' * bnd A E W T' x m :=
      mul_le_mul (mul_le_mul_of_nonneg_left hTT' hE) ih h0 (by
        have := hT.trans hTT'; positivity)
    have h2 : A * T ≤ A * T' := mul_le_mul_of_nonneg_left hTT' hA
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (coordinate_nonneg hx _)

/- Lipschitz bound of the drift in log coordinates, given an upper bound on the states. -/
theorem abs_logDrift_sub_le_log (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ)
    {y y' : State n} (hy : ∀ j, 0 < y j) (hy' : ∀ j, 0 < y' j) {Bm : ℝ}
    (hb : ∀ j, y j ≤ Bm) (hb' : ∀ j, y' j ≤ Bm) (k : Fin n) :
    |logDrift a Γ y k - logDrift a Γ y' k| ≤
      lipC a * Bm * ∑ j, |Real.log (y j) - Real.log (y' j)| := by
  refine (abs_logDrift_sub_le a Γ y y' k).trans ?_
  have hs : ∑ j, |y j - y' j| ≤ ∑ j, Bm * |Real.log (y j) - Real.log (y' j)| := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h := abs_exp_sub_exp_le (Real.log (y j)) (Real.log (y' j))
    rw [Real.exp_log (hy j), Real.exp_log (hy' j)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (max_le (hb j) (hb' j)) (abs_nonneg _))
  rw [← Finset.mul_sum] at hs
  calc lipC a * ∑ j, |y j - y' j| ≤ lipC a * (Bm * ∑ j, |Real.log (y j) - Real.log (y' j)|) :=
        mul_le_mul_of_nonneg_left hs (lipC_nonneg a)
    _ = _ := by ring

theorem lipC_pos {a : Coefficients n} (ha : a.Positive) : 0 < lipC a := by
  unfold lipC
  have : 0 ≤ ∑ j, (|a.attack j| + |a.efficiency j|) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have := abs_pos.mpr ha.1.ne'
  linarith

theorem continuous_logDrift_path {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ}
    {y : ℝ≥0 → State n} (hy : Continuous y) (k : Fin n) :
    Continuous fun r : ℝ => logDrift a Γ (y r.toNNReal) k :=
  (continuous_logDrift a Γ k).comp (hy.comp continuous_real_toNNReal)

/- **Perturbation estimate.** Two shifted solutions from the same positive start differ, in log
coordinates at time `t₀`, by the shift difference up to an error `κ ‖u - u'‖`, with
`κ = n² · lipC · Bm · t₀ · exp (n · lipC · Bm · t₀)` and `Bm` an upper bound of both paths on
`[0, t₀]`. -/
theorem perturb {a : Coefficients n} (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (hn : 0 < n) {x : State n} (hx : ∀ k, 0 < x k) {w : ℝ≥0 → Fin n → ℝ} (hw : Continuous w)
    (hw0 : w 0 = 0) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (u u' : Fin n → ℝ) {Bm : ℝ} (hBm : 0 < Bm)
    (hb : ∀ s ≤ t₀, ∀ k, flow a Γ x (pathOf w t₀ u) s k ≤ Bm)
    (hb' : ∀ s ≤ t₀, ∀ k, flow a Γ x (pathOf w t₀ u') s k ≤ Bm) (k : Fin n) :
    |Real.log (flow a Γ x (pathOf w t₀ u) t₀ k) - Real.log (flow a Γ x (pathOf w t₀ u') t₀ k)
        - (u k - u' k)| ≤
      (n : ℝ) ^ 2 * lipC a * Bm * t₀ * ‖u - u'‖ * Real.exp (n * lipC a * Bm * t₀) := by
  have hxc : x ∈ closedOrthant n := fun k => (hx k).le
  set y := flow a Γ x (pathOf w t₀ u) with hy_def
  set y' := flow a Γ x (pathOf w t₀ u') with hy'_def
  have hsol : IsSolution a Γ (pathOf w t₀ u) x y :=
    isSolution_flow ha (continuous_pathOf hw t₀ u) (pathOf_zero hw0 t₀ u) hxc
  have hsol' : IsSolution a Γ (pathOf w t₀ u') x y' :=
    isSolution_flow ha (continuous_pathOf hw t₀ u') (pathOf_zero hw0 t₀ u') hxc
  set D : Fin n → ℝ → ℝ := fun j s =>
    ∫ r in (0 : ℝ)..s, (logDrift a Γ (y r.toNNReal) j - logDrift a Γ (y' r.toNNReal) j) with hD
  have hDc : ∀ j, Continuous (D j) := fun j =>
    intervalIntegral.continuous_primitive (fun p q => ((continuous_logDrift_path hsol.1 j).sub
      (continuous_logDrift_path hsol'.1 j)).intervalIntegrable p q) 0
  -- log difference = D + path difference
  have hlog : ∀ s : ℝ, 0 ≤ s → ∀ j, Real.log (y s.toNNReal j) - Real.log (y' s.toNNReal j) =
      D j s + (pathOf w t₀ u s.toNNReal j - pathOf w t₀ u' s.toNNReal j) := by
    intro s hs j
    have e := ((hsol.2.2 s.toNNReal j).2 (hx j)).2
    have e' := ((hsol'.2.2 s.toNNReal j).2 (hx j)).2
    rw [Real.coe_toNNReal _ hs] at e e'
    rw [e, e']
    simp only [hD]
    rw [intervalIntegral.integral_sub ((continuous_logDrift_path hsol.1 j).intervalIntegrable _ _)
      ((continuous_logDrift_path hsol'.1 j).intervalIntegrable _ _)]
    ring
  set δ : ℝ → ℝ := fun s => ∑ j, |D j s| with hδ
  have hδc : Continuous δ := continuous_finsetSum _ fun j _ => (hDc j).abs
  have hδ0 : ∀ s, 0 ≤ δ s := fun s => Finset.sum_nonneg fun j _ => abs_nonneg _
  set du := ‖u - u'‖
  set Lc := lipC a * Bm with hLc
  have hLc0 : 0 < Lc := mul_pos (lipC_pos ha) hBm
  -- pointwise bound on the integrand
  have hint : ∀ r ∈ Icc (0 : ℝ) t₀, ∀ j,
      |logDrift a Γ (y r.toNNReal) j - logDrift a Γ (y' r.toNNReal) j| ≤
        Lc * (δ r + n * du) := by
    intro r hr j
    have hrt : r.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr hr.2
    refine (abs_logDrift_sub_le_log a Γ (fun i => ((hsol.2.2 _ i).2 (hx i)).1)
      (fun i => ((hsol'.2.2 _ i).2 (hx i)).1) (hb _ hrt) (hb' _ hrt) j).trans ?_
    rw [hLc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (lipC_nonneg a) hBm.le)
    calc ∑ i, |Real.log (y r.toNNReal i) - Real.log (y' r.toNNReal i)|
        ≤ ∑ i, (|D i r| + du) := Finset.sum_le_sum fun i _ => by
          rw [hlog r hr.1 i]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_pathOf_sub_le w t₀ u u' _ i))
      _ = δ r + n * du := by
          rw [Finset.sum_add_distrib]; simp [hδ]
  -- integral inequality for `δ`
  have hgr : ∀ s ∈ Icc (0 : ℝ) t₀,
      δ s ≤ (n : ℝ) ^ 2 * Lc * t₀ * du + (n * Lc) * ∫ r in (0 : ℝ)..s, δ r := by
    intro s hs
    have hj : ∀ j, |D j s| ≤ Lc * (∫ r in (0 : ℝ)..s, δ r) + Lc * n * du * t₀ := by
      intro j
      have h1 : |D j s| ≤ ∫ r in (0 : ℝ)..s,
          |logDrift a Γ (y r.toNNReal) j - logDrift a Γ (y' r.toNNReal) j| :=
        intervalIntegral.abs_integral_le_integral_abs hs.1
      have h2 : (∫ r in (0 : ℝ)..s,
          |logDrift a Γ (y r.toNNReal) j - logDrift a Γ (y' r.toNNReal) j|) ≤
          ∫ r in (0 : ℝ)..s, Lc * (δ r + n * du) :=
        intervalIntegral.integral_mono_on hs.1
          (((continuous_logDrift_path hsol.1 j).sub
            (continuous_logDrift_path hsol'.1 j)).abs.intervalIntegrable _ _)
          ((continuous_const.mul (hδc.add continuous_const)).intervalIntegrable _ _)
          (fun r hr => hint r ⟨hr.1, hr.2.trans hs.2⟩ j)
      have h3 : (∫ r in (0 : ℝ)..s, Lc * (δ r + n * du)) =
          Lc * (∫ r in (0 : ℝ)..s, δ r) + Lc * n * du * s := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (hδc.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp only [smul_eq_mul, sub_zero]
        ring
      have h4 : Lc * n * du * s ≤ Lc * n * du * t₀ :=
        mul_le_mul_of_nonneg_left hs.2 (by positivity)
      linarith
    calc δ s = ∑ j, |D j s| := rfl
      _ ≤ ∑ _j : Fin n, (Lc * (∫ r in (0 : ℝ)..s, δ r) + Lc * n * du * t₀) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hKpos : 0 < (n : ℝ) * Lc := mul_pos (by exact_mod_cast hn) hLc0
  have hG := gronwall_integral hKpos hδc (fun s _ => hδ0 s) hgr (t₀ : ℝ)
    ⟨NNReal.coe_nonneg t₀, le_rfl⟩
  -- conclusion at time `t₀`
  have hlt := hlog t₀ (NNReal.coe_nonneg t₀) k
  rw [Real.toNNReal_coe, pathOf_self w ht₀, pathOf_self w ht₀] at hlt
  simp only [Pi.add_apply] at hlt
  have hk : |D k t₀| ≤ δ t₀ :=
    Finset.single_le_sum (f := fun j => |D j t₀|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  have : Real.log (y t₀ k) - Real.log (y' t₀ k) - (u k - u' k) = D k t₀ := by linarith
  rw [this]
  calc |D k t₀| ≤ δ t₀ := hk
    _ ≤ (n : ℝ) ^ 2 * Lc * t₀ * du * Real.exp (n * Lc * t₀) := hG
    _ = _ := by rw [hLc]; ring_nf

/- The drift part of a log coordinate over `[0, t₀]` is at most `M t₀`. -/
theorem drift_bound {a : Coefficients n} (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    {x : State n} (hx : ∀ k, 0 < x k) {w : ℝ≥0 → Fin n → ℝ} (hw : Continuous w)
    (hw0 : w 0 = 0) {t₀ : ℝ≥0} (u : Fin n → ℝ) {Bm : ℝ}
    (hb : ∀ s ≤ t₀, ∀ k, flow a Γ x (pathOf w t₀ u) s k ≤ Bm) (k : Fin n) :
    |Real.log (flow a Γ x (pathOf w t₀ u) t₀ k) - Real.log (x k) - pathOf w t₀ u t₀ k| ≤
      (growthBound a Γ + lipC a * (n * Bm)) * t₀ := by
  have hxc : x ∈ closedOrthant n := fun k => (hx k).le
  set y := flow a Γ x (pathOf w t₀ u) with hy_def
  have hsol : IsSolution a Γ (pathOf w t₀ u) x y :=
    isSolution_flow ha (continuous_pathOf hw t₀ u) (pathOf_zero hw0 t₀ u) hxc
  have e := ((hsol.2.2 t₀ k).2 (hx k)).2
  have : Real.log (y t₀ k) - Real.log (x k) - pathOf w t₀ u t₀ k =
      ∫ r in (0 : ℝ)..(t₀ : ℝ), logDrift a Γ (y r.toNNReal) k := by linarith
  rw [this]
  have hbound : ∀ r ∈ Icc (0 : ℝ) t₀, |logDrift a Γ (y r.toNNReal) k| ≤
      growthBound a Γ + lipC a * (n * Bm) := by
    intro r hr
    have hrt : r.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr hr.2
    refine (abs_logDrift_le a Γ _ k).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (lipC_nonneg a)))
    calc ∑ j, |y r.toNNReal j| ≤ ∑ _j : Fin n, Bm := Finset.sum_le_sum fun j _ => by
          rw [abs_of_nonneg ((hsol.2.2 _ j).2 (hx j)).1.le]; exact hb _ hrt j
      _ = n * Bm := by simp
  calc |∫ r in (0 : ℝ)..(t₀ : ℝ), logDrift a Γ (y r.toNNReal) k|
      ≤ ∫ r in (0 : ℝ)..(t₀ : ℝ), |logDrift a Γ (y r.toNNReal) k| :=
        intervalIntegral.abs_integral_le_integral_abs (NNReal.coe_nonneg t₀)
    _ ≤ ∫ r in (0 : ℝ)..(t₀ : ℝ), (growthBound a Γ + lipC a * (n * Bm)) :=
        intervalIntegral.integral_mono_on (NNReal.coe_nonneg t₀)
          ((continuous_logDrift_path hsol.1 k).abs.intervalIntegrable _ _)
          intervalIntegrable_const hbound
    _ = _ := by simp; ring

/- The log-coordinate map `ψ`. -/
noncomputable def psi (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (x : State n)
    (w : ℝ≥0 → Fin n → ℝ) (t₀ : ℝ≥0) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun k => Real.log (flow a Γ x (pathOf w t₀ u) t₀ k)

/- Coordinatewise logarithm. -/
noncomputable def logv (x : State n) : Fin n → ℝ := fun k => Real.log (x k)

/- Abstract surjectivity and measure bound for a small Lipschitz perturbation of a translation on
a ball: if `‖ψ u - ψ u' - (u - u')‖ ≤ ‖u - u'‖ / 2` on `closedBall c 4` and `‖ψ c‖ ≤ 3/4`, then
`ψ` covers `closedBall 0 1` from `closedBall c 4`, and pulls back Lebesgue measure with the
factor `(3/2)⁻ⁿ`. -/
theorem measure_bound_of_perturb {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {c : Fin n → ℝ}
    (hP : ∀ u ∈ Metric.closedBall c 4, ∀ u' ∈ Metric.closedBall c 4,
      ‖ψ u - ψ u' - (u - u')‖ ≤ ‖u - u'‖ / 2)
    (hc : ‖ψ c‖ ≤ 3 / 4) (A' : Set (Fin n → ℝ)) :
    ((3 / 2 : ℝ≥0∞) ^ n)⁻¹ * volume (A' ∩ Metric.closedBall 0 1) ≤
      volume (Metric.closedBall c 4 ∩ ψ ⁻¹' A') := by
  set Bu := Metric.closedBall c 4
  have hcB : c ∈ Bu := Metric.mem_closedBall_self (by norm_num)
  -- surjectivity onto the unit ball
  have hsurj : ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) 1, ∃ u ∈ Bu, ψ u = z := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    set T : (Fin n → ℝ) → (Fin n → ℝ) := fun u => u + (z - ψ u) with hT
    have hTT : ∀ u ∈ Bu, ∀ u' ∈ Bu, ‖T u - T u'‖ ≤ ‖u - u'‖ / 2 := by
      intro u hu u' hu'
      have : T u - T u' = -(ψ u - ψ u' - (u - u')) := by simp only [hT]; abel
      rw [this, norm_neg]; exact hP u hu u' hu'
    have hmaps : MapsTo T Bu Bu := by
      intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      have h1 := hTT u hu c hcB
      have h2 : T c - c = z - ψ c := by simp only [hT]; abel
      calc ‖T u - c‖ = ‖(T u - T c) + (T c - c)‖ := by congr 1; abel
        _ ≤ ‖T u - T c‖ + ‖T c - c‖ := norm_add_le _ _
        _ ≤ ‖u - c‖ / 2 + (‖z‖ + ‖ψ c‖) := by
            rw [h2]; exact add_le_add h1 (norm_sub_le _ _)
        _ ≤ 4 := by linarith
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T Bu Bu) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num,
        LipschitzWith.of_dist_le_mul fun p q => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq]
      change dist (T p) (T q) ≤ _
      rw [dist_eq_norm, dist_eq_norm]
      have := hTT p p.2 q q.2
      push_cast
      linarith
    obtain ⟨u, hu, hfix, -⟩ :=
      ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
      hmaps hcontr hcB (edist_ne_top _ _)
    refine ⟨u, hu, ?_⟩
    have : u + (z - ψ u) = u := hfix
    have h0 : z - ψ u = 0 := by
      have := congrArg (fun v => v - u) this; simpa using this
    exact (sub_eq_zero.mp h0).symm
  -- Lipschitz on the ball
  have hlip : LipschitzOnWith (3 / 2 : ℝ≥0) ψ Bu := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu u' hu' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h := hP u hu u' hu'
    have : ψ u - ψ u' = (ψ u - ψ u' - (u - u')) + (u - u') := by abel
    rw [this]
    calc ‖(ψ u - ψ u' - (u - u')) + (u - u')‖ ≤ ‖ψ u - ψ u' - (u - u')‖ + ‖u - u'‖ :=
          norm_add_le _ _
      _ ≤ ‖u - u'‖ / 2 + ‖u - u'‖ := by linarith
      _ = ((3 / 2 : ℝ≥0) : ℝ) * ‖u - u'‖ := by push_cast; ring
  -- measure comparison
  set S := Bu ∩ ψ ⁻¹' A'
  have hsub : A' ∩ Metric.closedBall 0 1 ⊆ ψ '' S := by
    rintro z ⟨hzA, hzB⟩
    obtain ⟨u, hu, rfl⟩ := hsurj z hzB
    exact ⟨u, ⟨hu, hzA⟩, rfl⟩
  have hH := (hlip.mono (inter_subset_left : S ⊆ Bu)).hausdorffMeasure_image_le
    (d := (Fintype.card (Fin n) : ℝ)) (Nat.cast_nonneg _)
  rw [hausdorffMeasure_pi_real, Fintype.card_fin, ENNReal.rpow_natCast] at hH
  have h1 : volume (A' ∩ Metric.closedBall 0 1) ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) ^ n * volume S :=
    (measure_mono hsub).trans hH
  have hpos : ((3 / 2 : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfin : ((3 / 2 : ℝ≥0∞) ^ n) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hc32 : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [hc32] at h1
  calc ((3 / 2 : ℝ≥0∞) ^ n)⁻¹ * volume (A' ∩ Metric.closedBall 0 1)
      ≤ ((3 / 2 : ℝ≥0∞) ^ n)⁻¹ * ((3 / 2 : ℝ≥0∞) ^ n * volume S) := by gcongr
    _ = volume S := by rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]

/- **Deterministic core of the minorization, uniform over a compact set of starts.**
For a compact `K` in the open orthant there are `mK` (a bound for `‖log x‖` on `K`) and a time
`tbar > 0` such that for every `t₀ ∈ (0, tbar]`, every continuous noise path `w` with `w 0 = 0`
staying within `1/2` of `0` on `[0, t₀]`, every start `x ∈ K` and every set `A'` of
log-states, the shifts `u` in `closedBall (-log x) 4` landing in `A'` at time `t₀` have Lebesgue
measure at least `(3/2)⁻ⁿ · volume (A' ∩ closedBall 0 1)`. All constants depend only on `K`. -/
theorem core {a : Coefficients n} (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    {K : Set (State n)} (hK : IsCompact K) (hKo : K ⊆ openOrthant n) :
    ∃ mK : ℝ, (∀ x ∈ K, ‖logv x‖ ≤ mK) ∧ ∃ tbar : ℝ≥0, 0 < tbar ∧
      ∀ t₀ : ℝ≥0, 0 < t₀ → t₀ ≤ tbar →
      ∀ w : ℝ≥0 → Fin n → ℝ, Continuous w → w 0 = 0 → (∀ s ≤ t₀, ‖w s‖ ≤ 1 / 2) →
      ∀ x ∈ K, ∀ A' : Set (Fin n → ℝ),
        ((3 / 2 : ℝ≥0∞) ^ n)⁻¹ * volume (A' ∩ Metric.closedBall 0 1) ≤
          volume (Metric.closedBall (-logv x) 4 ∩ psi a Γ x w t₀ ⁻¹' A') := by
  -- bound on `‖log x‖`
  have hlogc : ContinuousOn (fun x : State n => logv x) K := by
    refine continuousOn_pi.mpr fun k => ?_
    exact Real.continuousOn_log.comp (continuous_apply k).continuousOn
      (fun x hx => (ne_of_gt (hKo hx k)))
  obtain ⟨mK, hmK⟩ := hK.exists_bound_of_continuousOn hlogc
  refine ⟨mK, hmK, ?_⟩
  set G := growthBound a Γ
  set E := effBound a
  set W : ℝ := 1 / 2 + (mK + 4)
  -- uniform bound on the a priori bounds
  have hbc : ContinuousOn (fun x : State n => ∑ k : Fin n, bnd G E W 1 x k.val) K :=
    (continuous_finsetSum _ fun k _ => continuous_bnd G E W 1 k.val).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hbc
  set Bm : ℝ := max C 0 + 1
  have hBm : 0 < Bm := by positivity
  have hbndK : ∀ x ∈ K, ∀ k : Fin n, bnd G E W 1 x k.val ≤ Bm := by
    intro x hx k
    have hxc : x ∈ closedOrthant n := fun j => (hKo hx j).le
    have h1 : bnd G E W 1 x k.val ≤ ∑ j : Fin n, bnd G E W 1 x j.val :=
      Finset.single_le_sum (f := fun j : Fin n => bnd G E W 1 x j.val)
        (fun j _ => bnd_nonneg hxc _) (Finset.mem_univ k)
    have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC x hx))
    have : C ≤ max C 0 := le_max_left _ _
    linarith
  set Lc := lipC a * Bm
  have hLc : 0 < Lc := mul_pos (lipC_pos ha) hBm
  set M := G + lipC a * (n * Bm)
  have hM : 0 ≤ M := add_nonneg growthBound_nonneg
    (mul_nonneg (lipC_nonneg a) (mul_nonneg (Nat.cast_nonneg n) hBm.le))
  set κ₀ : ℝ := (n : ℝ) ^ 2 * Lc * Real.exp (n * Lc)
  have hκ₀ : 0 < κ₀ := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set tr : ℝ := min 1 (min (1 / (4 * (M + 1))) (1 / (2 * κ₀)))
  have htr : 0 < tr := by
    have : 0 < M + 1 := by linarith
    positivity
  refine ⟨tr.toNNReal, Real.toNNReal_pos.mpr htr, ?_⟩
  intro t₀ ht₀ ht₀le w hw hw0 hwb x hx A'
  have hxpos : ∀ k, 0 < x k := hKo hx
  have hxc : x ∈ closedOrthant n := fun j => (hxpos j).le
  have ht₀r : (t₀ : ℝ) ≤ tr := by
    have := (NNReal.coe_le_coe.mpr ht₀le); rwa [Real.coe_toNNReal _ htr.le] at this
  have ht1 : (t₀ : ℝ) ≤ 1 := ht₀r.trans (min_le_left _ _)
  have htM : M * t₀ ≤ 1 / 4 := by
    have h1 : (t₀ : ℝ) ≤ 1 / (4 * (M + 1)) :=
      ht₀r.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 0 < M + 1 := by linarith
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [NNReal.coe_nonneg t₀]
  have htκ : κ₀ * t₀ ≤ 1 / 2 := by
    have h1 : (t₀ : ℝ) ≤ 1 / (2 * κ₀) := ht₀r.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set Bu := Metric.closedBall (-logv x) 4
  -- paths from the ball stay below `Bm` on `[0, t₀]`
  have hbound : ∀ u ∈ Bu, ∀ s ≤ t₀, ∀ k, flow a Γ x (pathOf w t₀ u) s k ≤ Bm := by
    intro u hu s hs k
    have hu' : ‖u‖ ≤ mK + 4 := by
      have h1 := norm_le_norm_add_norm_sub' u (-logv x)
      have hu2 : ‖u - -logv x‖ ≤ 4 := by
        have := Metric.mem_closedBall.mp hu; rwa [dist_eq_norm] at this
      rw [norm_neg] at h1
      linarith [hmK x hx]
    have hsol := isSolution_flow ha (continuous_pathOf hw t₀ u) (pathOf_zero hw0 t₀ u) hxc
      (Γ := Γ)
    have hW : ∀ s ≤ t₀, ∀ k, pathOf w t₀ u s k ≤ W := fun s hs k => by
      have := pathOf_le w t₀ u (hwb s hs) k
      have hW' : W = 1 / 2 + (mK + 4) := rfl
      linarith
    have h1 := hsol.le_bnd ha hxc hW s hs k
    have h2 := bnd_mono_T (W := W) (growthBound_nonneg (a := a) (Γ := Γ))
      (effBound_nonneg (a := a)) hxc
      (NNReal.coe_nonneg t₀) ht1 k.val
    exact h1.trans (h2.trans (hbndK x hx k))
  -- the perturbation estimate on the ball
  have hP : ∀ u ∈ Bu, ∀ u' ∈ Bu, ‖psi a Γ x w t₀ u - psi a Γ x w t₀ u' - (u - u')‖ ≤
      ‖u - u'‖ / 2 := by
    intro u hu u' hu'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    have h := perturb ha Γ hn hxpos hw hw0 ht₀ u u' hBm (hbound u hu) (hbound u' hu') k
    rw [Real.norm_eq_abs]
    simp only [Pi.sub_apply, psi]
    refine h.trans ?_
    have hexp : Real.exp (n * lipC a * Bm * t₀) ≤ Real.exp (n * Lc) := by
      apply Real.exp_le_exp.mpr
      have : (n : ℝ) * lipC a * Bm * t₀ = n * Lc * t₀ := by ring
      rw [this]
      have : 0 ≤ (n : ℝ) * Lc := by positivity
      nlinarith
    have hdu := norm_nonneg (u - u')
    calc (n : ℝ) ^ 2 * lipC a * Bm * t₀ * ‖u - u'‖ * Real.exp (n * lipC a * Bm * t₀)
        ≤ (n : ℝ) ^ 2 * lipC a * Bm * t₀ * ‖u - u'‖ * Real.exp (n * Lc) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by positivity) (lipC_nonneg a)) hBm.le) (NNReal.coe_nonneg _)) hdu)
      _ = κ₀ * t₀ * ‖u - u'‖ := by ring
      _ ≤ 1 / 2 * ‖u - u'‖ := by gcongr
      _ = ‖u - u'‖ / 2 := by ring
  -- the centre lands near `0`
  have hcB : -logv x ∈ Bu := Metric.mem_closedBall_self (by norm_num)
  have hc : ‖psi a Γ x w t₀ (-logv x)‖ ≤ 3 / 4 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => ?_
    have h := drift_bound ha Γ hxpos hw hw0 (-logv x) (hbound _ hcB) k
    rw [pathOf_self w ht₀] at h
    simp only [Pi.add_apply, Pi.neg_apply, logv] at h
    have hwk : |w t₀ k| ≤ 1 / 2 :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (w t₀) k).trans (hwb t₀ le_rfl)
    rw [Real.norm_eq_abs]
    simp only [psi]
    have e : Real.log (flow a Γ x (pathOf w t₀ (-logv x)) t₀ k) =
        (Real.log (flow a Γ x (pathOf w t₀ (-logv x)) t₀ k) - Real.log (x k) -
          (w t₀ k + -Real.log (x k))) + w t₀ k := by ring
    rw [e]
    calc _ ≤ |Real.log (flow a Γ x (pathOf w t₀ (-logv x)) t₀ k) - Real.log (x k) -
          (w t₀ k + -Real.log (x k))| + |w t₀ k| := abs_add_le _ _
      _ ≤ M * t₀ + 1 / 2 := add_le_add h hwk
      _ ≤ 3 / 4 := by linarith
  exact measure_bound_of_perturb hP hc A'

end Domains.Biology.Ecology.StochasticFoodChain.MinorCore
end
