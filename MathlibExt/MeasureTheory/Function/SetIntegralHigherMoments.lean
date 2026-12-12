/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Higher moments from power bounds on set integrals

Apply the bound on set integrals to a superlevel set of the norm. This gives power decay at
high levels. At low levels global integrability suffices, even when the underlying measure
has infinite mass.
-/

public section

open Set Filter Real MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {f : X → E}

/-- **A power bound on set integrals gives a power bound on superlevel mass.**
Let $f$ be integrable with values in a normed abelian group. Suppose $C>0$, $0<α<1$, and the
integral of $\|f\|$ on each measurable set $A$ of finite mass is at most $C\mu(A)^α$. Then
for every $t>0$, the mass of $\{x:\|f(x)\|\ge t\}$ is at most $(C/t)^{1/(1-α)}$.

Source: derived here. The existence of a higher moment on the real line is posed as an exercise
in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.23,
p. 158, https://bass.math.uconn.edu/. The hint on p. 444 bounds the masses of dyadic bands;
the test on a whole superlevel set is used here. -/
theorem superlevel_le_of_setIntegral_power_bound (hf : Integrable f μ) {C α : ℝ}
    (hC : 0 < C) (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : ∀ s, MeasurableSet s → μ s < ∞ → (∫ x in s, ‖f x‖ ∂μ) ≤ C * μ.real s ^ α)
    {t : ℝ} (ht : 0 < t) :
    μ {x | t ≤ ‖f x‖} ≤ ENNReal.ofReal ((C / t) ^ (1 - α)⁻¹) := by
  let s := {x | t ≤ ‖f x‖}
  have hs : NullMeasurableSet s μ := nullMeasurableSet_le aemeasurable_const hf.1.norm.aemeasurable
  have hfin : μ s < ∞ := hf.measure_norm_ge_lt_top ht
  have hb := h (toMeasurable μ s) (measurableSet_toMeasurable _ _) (by simpa using hfin)
  rw [setIntegral_congr_set hs.toMeasurable_ae_eq, measureReal_congr hs.toMeasurable_ae_eq] at hb
  have hl := setIntegral_mono_on₀ (f := fun _ ↦ t) (integrableOn_const hfin.ne) hf.norm.integrableOn
    hs (fun _ hx ↦ hx)
  rw [setIntegral_const, smul_eq_mul] at hl
  have hpos : 0 < 1 - α := sub_pos.mpr hα.2
  rw [← ENNReal.ofReal_toReal hfin.ne]
  apply ENNReal.ofReal_le_ofReal
  change μ.real s ≤ _
  by_cases hz : μ.real s = 0
  · rw [hz]; positivity
  have hm := (measureReal_nonneg (μ := μ) (s := s)).lt_of_ne (Ne.symm hz)
  apply (Real.le_rpow_inv_iff_of_pos hm.le (div_nonneg hC.le ht.le) hpos).mpr
  rw [Real.rpow_sub hm, Real.rpow_one, div_le_div_iff₀ (Real.rpow_pos_of_pos hm α) ht]
  exact hl.trans hb

/-- **Power control on measurable sets gives every strictly subcritical higher moment.**
Suppose $f$ is integrable on a measure space, takes values in a normed abelian group, and
$\int_A\|f\|\,d\mu\le C\mu(A)^α$ for every measurable set $A$ of finite mass, with $C>0$ and
$0<α<1$. Then $f\in L^p(\mu)$ for each $1<p<1/(1-α)$, without a finite-total-mass assumption.

Source: derived here. The existence question on the real line is posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.23,
p. 158, https://bass.math.uconn.edu/. The hint on p. 444 obtains a dyadic tail estimate and
invokes Exercise 15.15. The full exponent range is proved here by integrating superlevel masses. -/
theorem memLp_of_setIntegral_power_bound (hf : Integrable f μ) {C α p : ℝ}
    (hC : 0 < C) (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : ∀ s, MeasurableSet s → μ s < ∞ → (∫ x in s, ‖f x‖ ∂μ) ≤ C * μ.real s ^ α)
    (hp : p ∈ Ioo (1 : ℝ) (1 - α)⁻¹) : MemLp f (ENNReal.ofReal p) μ := by
  let q := (1 - α)⁻¹
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  let F (x : X) := ‖f x‖ ^ p
  have hm : AEMeasurable F μ := hf.1.norm.aemeasurable.pow_const p
  have hF (x : X) : 0 ≤ F x := rpow_nonneg (norm_nonneg _) _
  have hFin : Integrable F μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF)).mpr
    rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hF) hm,
      ← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    apply (lintegral_union_le _ _ _).trans_lt
    apply ENNReal.add_lt_top.mpr
    constructor
    · have hle (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : F ⁻¹' Ioi t ⊆ {x | t < ‖f x‖} := by
        intro x hx
        change t < ‖f x‖ ^ p at hx
        change t < ‖f x‖
        by_contra! hn
        have hpow := Real.rpow_le_self_of_le_one (norm_nonneg _) (hn.trans ht.2) hp.1.le
        exact hx.not_ge (hpow.trans hn)
      have hmeas : Measurable (fun t : ℝ ↦ μ {x | t < ‖f x‖}) :=
        Antitone.measurable fun t u htu ↦ measure_mono (fun x hx ↦ htu.trans_lt hx)
      apply (setLIntegral_mono hmeas fun t ht ↦ measure_mono (hle t ht)).trans_lt
      apply (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt
      rw [← lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall (fun x ↦ norm_nonneg (f x)))
        hf.1.norm.aemeasurable]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x ↦ norm_nonneg (f x)))).mp
        hf.norm.2
    · have hexp : -(p⁻¹ * q) < -1 := by
        have := (lt_div_iff₀ hp0).mpr (show 1 * p < q by simpa only [one_mul] using hp.2)
        rwa [div_eq_inv_mul, ← neg_lt_neg_iff] at this
      let B (t : ℝ) := C ^ q * t ^ (-(p⁻¹ * q))
      have hB : IntegrableOn B (Ioi 1) := (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
      have hbound (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
          μ {x | t < F x} ≤ ENNReal.ofReal (B t) := by
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hsub : {x | t < F x} ⊆ {x | t ^ p⁻¹ ≤ ‖f x‖} := fun x hx ↦
          ((Real.rpow_inv_lt_iff_of_pos ht0.le (norm_nonneg _) hp0).mpr hx).le
        apply (measure_mono hsub).trans
        have hh := superlevel_le_of_setIntegral_power_bound hf hC hα h
          (Real.rpow_pos_of_pos ht0 p⁻¹)
        convert hh using 1
        congr 1
        dsimp [B, q]
        rw [Real.div_rpow hC.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
          Real.rpow_neg ht0.le, div_eq_mul_inv]
      have hmB : Measurable (fun t ↦ ENNReal.ofReal (B t)) := by dsimp [B]; fun_prop
      apply (setLIntegral_mono hmB hbound).trans_lt
      apply (hasFiniteIntegral_iff_ofReal _).mp hB.2
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (rpow_nonneg hC.le _) (rpow_nonneg (zero_le_one.trans ht.le) _)
  apply (integrable_norm_rpow_iff hf.1 (by simp [hp0]) ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hp0.le] using hFin

/-- **A power bound on Borel set integrals implies some higher moment on the real line.**
Suppose $f$ is Lebesgue integrable on the line with real values. If some $C>0$ and $0<α<1$
satisfy $\int_A |f|\le C m(A)^α$ on every Borel set $A$, with $m$ Lebesgue measure, then
$f\in L^p(m)$ for some finite real $p>1$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.23, p. 158, https://bass.math.uconn.edu/. The hint on p. 444
uses level bands and the dyadic test from Exercise 15.15. Here the existence conclusion follows
from the subcritical moment estimate. -/
theorem exists_memLp_gt_one_of_borel_setIntegral_power {f : ℝ → ℝ} (hf : Integrable f)
    (h : ∃ C α : ℝ, 0 < C ∧ α ∈ Ioo (0 : ℝ) 1 ∧ ∀ s : Set ℝ, MeasurableSet s →
      ENNReal.ofReal (∫ x in s, |f x|) ≤ ENNReal.ofReal C * volume s ^ α) :
    ∃ p : ℝ, 1 < p ∧ MemLp f (ENNReal.ofReal p) volume := by
  obtain ⟨C, α, hC, hα, hs⟩ := h
  have hr : 1 < (1 - α)⁻¹ := one_lt_inv_iff₀.mpr ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  obtain ⟨p, hp, hp'⟩ := exists_between hr
  refine ⟨p, hp, memLp_of_setIntegral_power_bound hf hC hα (fun s hm hfin ↦ ?_) ⟨hp, hp'⟩⟩
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα.1.le hfin.ne)) (hs s hm)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ abs_nonneg (f x)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow, Measure.real_def]
    using H

end MeasureTheory
