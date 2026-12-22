/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import MathlibExt.Analysis.Series.StolzCesaro

/-! # The critical real power tower -/

public section

open Filter Set
open scoped Topology

namespace Real

private lemma normalized_tower {x : ℕ → ℝ}
    (h : ∀ n, x (n + 1) = exp (1 / exp 1) ^ x n) (n : ℕ) :
    x (n + 1) / exp 1 - 1 = exp (x n / exp 1 - 1) - 1 := by
  rw [h, rpow_def_of_pos (exp_pos _) _, log_exp, exp_sub]; ring_nf

private lemma normalized_basin {y : ℕ → ℝ} (h : ∀ n, y (n + 1) = exp (y n) - 1) :
    (y 0 ≤ 0 → Tendsto y atTop (𝓝 0)) ∧ (0 < y 0 → Tendsto y atTop atTop) := by
  have hmon : Monotone y := monotone_nat_of_le_succ fun n => by
    rw [h]; linarith [add_one_le_exp (y n)]
  have hlim (hb : BddAbove (range y)) : Tendsto y atTop (𝓝 0) := by
    have ht := tendsto_atTop_ciSup hmon hb
    have hnext := (continuous_exp.continuousAt.tendsto.comp ht).sub_const 1
    have hfix : (⨆ n, y n) = exp (⨆ n, y n) - 1 :=
      tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1))
        (by simpa only [Function.comp_def, h] using hnext)
    have hz : (⨆ n, y n) = 0 := by by_contra hn; linarith [add_one_lt_exp hn]
    rwa [hz] at ht
  constructor
  · intro h₀; apply hlim; refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact h₀
    | succ n ih => rw [h]; linarith [exp_le_one_iff.mpr ih]
  · intro h₀
    apply hmon.tendsto_atTop_atTop
    intro b; by_contra! hn
    have hb : BddAbove (range y) := ⟨b, by rintro _ ⟨n, rfl⟩; exact (hn n).le⟩
    exact h₀.not_ge (hmon.ge_of_tendsto (hlim hb) 0)

/-- **Basin of the critical real power tower.** Write $e=\exp(1)$. For any real initial value
$x_0$, define $x_{n+1}=(e^{1/e})^{x_n}$. Then $x_n\to e$ exactly when $x_0\le e$, and
$x_n\to+\infty$ exactly when $x_0>e$.

Source: proved here. -/
theorem critical_tower_basin {x : ℕ → ℝ} (h : ∀ n, x (n + 1) = exp (1 / exp 1) ^ x n) :
    (Tendsto x atTop (𝓝 (exp 1)) ↔ x 0 ≤ exp 1) ∧ (Tendsto x atTop atTop ↔ exp 1 < x 0) := by
  let y (n : ℕ) := x n / exp 1 - 1
  have hE := exp_pos 1
  have hy := normalized_basin (y := y) (normalized_tower h)
  have hundo (n : ℕ) : (y n + 1) * exp 1 = x n := by dsimp [y]; field_simp; ring
  rcases le_or_gt (x 0) (exp 1) with hlo | hhi
  · have hy₀ : y 0 ≤ 0 := by dsimp [y]; linarith [(div_le_one hE).mpr hlo]
    have ht := ((hy.1 hy₀).add_const 1).mul_const (exp 1)
    have hx : Tendsto x atTop (𝓝 (exp 1)) := by simpa only [hundo, zero_add, one_mul] using ht
    exact ⟨iff_of_true hx hlo, iff_of_false (not_tendsto_atTop_of_tendsto_nhds hx) hlo.not_gt⟩
  · have hy₀ : 0 < y 0 := sub_pos.mpr ((one_lt_div hE).mpr hhi)
    have ht := ((hy.2 hy₀).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const hE
    have hx : Tendsto x atTop atTop := by simpa only [hundo] using ht
    exact ⟨iff_of_false (fun h => not_tendsto_atTop_of_tendsto_nhds h hx) hhi.not_ge,
      iff_of_true hx hhi⟩

private lemma reciprocal_exp_step : Tendsto (fun t : ℝ => t⁻¹ - (exp t - 1)⁻¹)
    (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h₁ : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have he := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_exp 0)
    simp only [exp_zero] at he
    exact he.congr' (Eventually.of_forall fun t => by simp [slope_def_field])
  have h₂ : Tendsto (fun t : ℝ => (exp t - 1 - t) / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => exp t - 1) (g' := fun t => 2 * t)
    · exact Eventually.of_forall fun t => ((hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)
    · exact Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); exact mul_ne_zero (by norm_num) ht
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have hc : Continuous (fun t : ℝ => exp t - 1 - t) := by fun_prop
      simpa only [exp_zero, sub_self, sub_zero] using hc.tendsto 0
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · simpa only [div_mul_eq_div_div_swap] using h₁.div_const 2
  have hq := h₂.div h₁ (by norm_num)
  rw [div_one] at hq
  apply hq.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have he : exp t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using ht)
  change ((exp t - 1 - t) / t ^ 2) / ((exp t - 1) / t) = t⁻¹ - (exp t - 1)⁻¹
  field_simp

/-- **First-order convergence rate at the critical power-tower base.** Write $e=\exp(1)$ and
let $x_0<e$ be real. The iteration $x_{n+1}=(e^{1/e})^{x_n}$ satisfies
$n(e-x_n)\to 2e$ as $n\to\infty$.

Source: proved here. -/
theorem tendsto_nat_mul_critical_tower_gap {x : ℕ → ℝ}
    (h : ∀ n, x (n + 1) = exp (1 / exp 1) ^ x n) (h₀ : x 0 < exp 1) :
    Tendsto (fun n : ℕ => n * (exp 1 - x n)) atTop (𝓝 (2 * exp 1)) := by
  let y (n : ℕ) := x n / exp 1 - 1
  have hE := exp_pos 1
  have hy (n : ℕ) : y (n + 1) = exp (y n) - 1 := normalized_tower h n
  have hn (n : ℕ) : y n < 0 := by
    induction n with
    | zero => exact sub_neg.mpr ((div_lt_one hE).mpr h₀)
    | succ n ih => rw [hy]; exact sub_neg.mpr (exp_lt_one_iff.mpr ih)
  have ht : Tendsto y atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(normalized_basin hy).1 (hn 0).le, Eventually.of_forall fun n => (hn n).ne⟩
  let u (n : ℕ) := -(y n)⁻¹
  have hdiff : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 (1 / 2)) := by
    convert reciprocal_exp_step.comp ht using 1
    funext n; dsimp [u, Function.comp_def]; rw [hy]; ring
  have hs := MetaMathlibExt.stolz_cesaro (a := u) (b := fun n => (n : ℝ)) Nat.strictMono_cast
    tendsto_natCast_atTop_atTop (by simpa using hdiff)
  have hi := (hs.inv₀ (by norm_num)).mul_const (exp 1)
  convert hi using 1
  · funext n; dsimp [u, y]; rw [inv_div]; field_simp; ring
  · norm_num

end Real
