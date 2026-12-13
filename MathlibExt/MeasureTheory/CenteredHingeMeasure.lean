/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # Recovering a finite measure from centered hinge integrals -/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory.Measure

local notation "H[" μ "]" => (fun t : ℝ => ∫ x : ℝ, max (x - t) 0 - max x 0 ∂μ)

private lemma hinge_bound (x t u : ℝ) : |max (x - u) 0 - max (x - t) 0| ≤ |u - t| := by
  simpa only [show (x - u) - (x - t) = -(u - t) by ring, abs_neg] using
    abs_max_sub_max_le_abs (x - u) (x - t) 0

private lemma hinge_int (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => max (x - t) 0 - max x 0) μ := by
  apply (integrable_const |t|).mono' (by fun_prop)
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hinge_bound x 0 t

private lemma integral_slope (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) {S U : Set ℝ}
    (ht : t ∉ S) (hU : MeasurableSet U)
    (h : ∀ x : ℝ, ∀ᶠ u in 𝓝[S] t,
      (max (x - u) 0 - max (x - t) 0) / (u - t) = U.indicator (fun _ => (-1 : ℝ)) x) :
    HasDerivWithinAt H[μ] (-μ.real U) S t := by
  let D (u x : ℝ) := (max (x - u) 0 - max (x - t) 0) / (u - t)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := D)
    (l := 𝓝[S] t) (f := U.indicator (fun _ => (-1 : ℝ))) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun u => by dsimp [D]; fun_prop) (Eventually.of_forall fun u =>
      Eventually.of_forall fun x => by
        change |(max (x - u) 0 - max (x - t) 0) / (u - t)| ≤ 1
        rw [abs_div]
        by_cases he : u = t
        · simp [he]
        · exact (div_le_one (abs_pos.mpr (sub_ne_zero.mpr he))).mpr (hinge_bound x t u))
    (integrable_const 1) (Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' ((h x).mono fun _ he => he.symm))
  rw [integral_indicator hU, setIntegral_const] at hlim
  apply (hasDerivWithinAt_iff_tendsto_slope' ht).mpr
  have hsl (u : ℝ) : slope H[μ] t u = ∫ x, D u x ∂μ := by
    rw [slope_def_field]; dsimp only [D]
    rw [integral_div, ← integral_sub (hinge_int μ u) (hinge_int μ t)]
    congr 1; apply integral_congr_ae; filter_upwards with x; ring
  rw [funext hsl]; simpa only [smul_eq_mul, mul_neg_one] using hlim

/-- **One-sided derivatives of the centered hinge integral.** For a finite Borel measure $\mu$ on
$\mathbb R$, put $H(t)=\int [(x-t)_+-x_+]\,d\mu(x)$, where $u_+=\max(u,0)$. At each $t$ its
right derivative is $-\mu((t,\infty))$ and its left derivative is $-\mu([t,\infty))$.
No first moment is assumed.

Source: proved here. -/
theorem centered_hinge_one_sided (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    HasDerivWithinAt H[μ] (-μ.real (Ioi t)) (Ioi t) t ∧
      HasDerivWithinAt H[μ] (-μ.real (Ici t)) (Iio t) t := by
  constructor
  · apply integral_slope μ t (lt_irrefl t) measurableSet_Ioi; intro x
    by_cases hx : t < x
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)]
        with u hu hu'
      rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr (show u < x from hu').le),
        max_eq_left (sub_nonneg.mpr hx.le)]
      apply (div_eq_iff (sub_ne_zero.mpr hu.ne')).mpr; ring
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [indicator_of_notMem hx, max_eq_right (by change x - u ≤ 0; linarith [show t < u from hu]),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]; simp
  · apply integral_slope μ t (lt_irrefl t) measurableSet_Ici; intro x
    by_cases hx : t ≤ x
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr ((show u < t from hu).le.trans hx)),
        max_eq_left (sub_nonneg.mpr hx)]
      apply (div_eq_iff (sub_ne_zero.mpr hu.ne)).mpr; ring
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hx))] with u hu
      rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (show x < u from hu).le),
        max_eq_right (sub_nonpos.mpr (lt_of_not_ge hx).le)]; simp

/-- **Atoms are the corners of the centered hinge integral.** For a finite Borel measure $\mu$
on the real line, the function $t\mapsto\int[(x-t)_+-x_+]\,d\mu(x)$ is differentiable at $t$
if and only if $\mu(\{t\})=0$, where $u_+=\max(u,0)$.

Source: proved here. -/
theorem differentiableAt_centered_hinge_iff (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    DifferentiableAt ℝ H[μ] t ↔ μ {t} = 0 := by
  obtain ⟨hr, hl⟩ := centered_hinge_one_sided μ t
  have hu : μ.real (Ici t) = μ.real (Ioi t) + μ.real {t} := by
    rw [← Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton t)]
  constructor
  · intro hd
    have he₁ := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)
    have he₂ := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio t)
    rw [hr.derivWithin (uniqueDiffWithinAt_Ioi t)] at he₁
    rw [hl.derivWithin (uniqueDiffWithinAt_Iio t)] at he₂
    have hz : μ.real {t} = 0 := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (by simp)).mp
      (hz.trans ENNReal.toReal_zero.symm)
  · intro hz
    have he : μ.real (Ici t) = μ.real (Ioi t) := by simp [hu, measureReal_def, hz]
    rw [he] at hl
    have hf := hl.Iic_of_Iio.union hr.Ici_of_Ioi
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hf
    exact hf.differentiableAt

/-- **Dense samples of the centered hinge integral determine a finite measure.** Let $D$ be
dense in $\mathbb R$. Finite Borel measures $\mu,\nu$ agree if and only if their integrals of
$(x-t)_+-x_+$ agree for each $t\in D$, where $u_+=\max(u,0)$. No moment or equal-mass
hypothesis is required.

Source: proved here. -/
theorem eq_iff_centered_hinge_eqOn_dense (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {D : Set ℝ} (hD : Dense D) : μ = ν ↔ EqOn H[μ] H[ν] D := by
  constructor
  · rintro rfl; exact fun _ _ => rfl
  · intro he
    have hc (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Continuous H[ρ] := by
      apply continuous_iff_continuousAt.mpr; intro t
      obtain ⟨hr, hl⟩ := centered_hinge_one_sided ρ t
      have ht := hl.Iic_of_Iio.continuousWithinAt.union hr.Ici_of_Ioi.continuousWithinAt
      simpa only [Iic_union_Ici, continuousWithinAt_univ] using ht
    have hh : H[μ] = H[ν] := hD.denseRange_val.equalizer (hc μ) (hc ν) (funext fun t => he t.prop)
    apply ext_of_Ici; intro t
    have h₁ := (centered_hinge_one_sided μ t).2.derivWithin (uniqueDiffWithinAt_Iio t)
    have h₂ := (centered_hinge_one_sided ν t).2.derivWithin (uniqueDiffWithinAt_Iio t)
    rw [hh, h₂] at h₁
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top μ _)).mp
      (neg_inj.mp h₁) |>.symm

end MeasureTheory.Measure
