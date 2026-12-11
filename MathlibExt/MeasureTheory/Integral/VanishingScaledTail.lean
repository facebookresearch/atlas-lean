/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A nonintegrable function with vanishing scaled tails

The logarithm in the denominator makes the superlevel sets small enough that their mass
times the level tends to zero. Yet the integrals obtained by cutting off a neighborhood of
zero grow without bound.
-/

public section

open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology

namespace MeasureTheory

local notation "profile" => (fun x : ℝ ↦ 1 / (x * (1 - log x)))

private lemma log_factor_pos {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : 0 < 1 - log x := by
  linarith [log_nonpos h.1 h.2]

private lemma profile_mass {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    (∫ x in a..1, profile x) = log (1 - log a) := by
  have hx (x : ℝ) (h : x ∈ Icc a 1) : 0 < x := ha.1.trans_le h.1
  have hy (x : ℝ) (h : x ∈ Icc a 1) : 0 < 1 - log x := log_factor_pos ⟨(hx x h).le, h.2⟩
  have hc : ContinuousOn log (Icc a 1) := continuousOn_log.mono fun x h ↦ (hx x h).ne'
  have hd : ContinuousOn (fun x : ℝ ↦ 1 - log x) (Icc a 1) := continuousOn_const.sub hc
  have hp : ContinuousOn (fun x : ℝ ↦ -log (1 - log x)) (Icc a 1) :=
    (hd.log fun x h ↦ (hy x h).ne').neg
  have hf : ContinuousOn profile (Icc a 1) :=
    continuousOn_const.div (continuousOn_id.mul hd) fun x h ↦ mul_ne_zero (hx x h).ne' (hy x h).ne'
  have he := integral_eq_sub_of_hasDerivAt_of_le ha.2 hp (f' := profile) (fun x h ↦ by
    have hx' := hx x ⟨h.1.le, h.2.le⟩
    have hy' := hy x ⟨h.1.le, h.2.le⟩
    apply (((hasDerivAt_log hx'.ne').const_sub 1).log hy'.ne').neg.congr_deriv
    simp only [mul_inv_rev, div_eq_mul_inv]
    ring) (hf.intervalIntegrable_of_Icc ha.2)
  simpa using he

private lemma profile_tail {t : ℝ} (ht : 1 < t) :
    t * volume.real (Icc (0 : ℝ) 1 ∩ {x | t ≤ profile x}) ≤ 1 / (1 + log t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : 0 < 1 + log t := by linarith [log_pos ht]
  have hsub : Icc (0 : ℝ) 1 ∩ {x | t ≤ profile x} ⊆ Icc 0 (1 / (t * (1 + log t))) := by
    rintro x ⟨hx, hh⟩
    refine ⟨hx.1, ?_⟩
    rcases hx.1.eq_or_lt with h | h
    · subst x; positivity
    have h1 := log_factor_pos hx
    have hprod := (le_div_iff₀ (mul_pos h h1)).mp hh
    have hxt : x ≤ t⁻¹ := by
      rw [← one_div, le_div_iff₀ ht0]
      nlinarith [mul_nonneg (mul_nonneg ht0.le h.le) (neg_nonneg.mpr (log_nonpos hx.1 hx.2))]
    have hl := log_le_log h hxt
    rw [log_inv] at hl
    rw [le_div_iff₀ (mul_pos ht0 hlog)]
    calc x * (t * (1 + log t)) ≤ t * (x * (1 - log x)) := by
           rw [← mul_assoc, mul_comm x t, mul_assoc]
           gcongr
           linarith
         _ ≤ 1 := hprod
  have hm := measureReal_mono (μ := volume) hsub (by simp [Real.volume_Icc])
  rw [volume_real_Icc_of_le (by positivity), sub_zero] at hm
  calc t * _ ≤ t * (1 / (t * (1 + log t))) := mul_le_mul_of_nonneg_left hm ht0.le
       _ = _ := by field_simp

/-- **Exact truncated mass and a quantitative bound for a logarithmic tail.**
On $[0,1]$ put $f(x)=1/[x(1-\log x)]$ for $x>0$ and $f(0)=0$. For $0<a\le1$ the integral
from $a$ to $1$ is $\log(1-\log a)$. For every $t>1$ the Lebesgue mass in $[0,1]$ where
$f\ge t$, multiplied by $t$, is at most $1/(1+\log t)$.

Source: derived here. A counterexample is posed as an exercise in Richard F. Bass, *Real Analysis
for Graduate Students*, version 5.0, §8.3, Exercise 8.5, p. 75, https://bass.math.uconn.edu/.
The hint on p. 431 proposes the reciprocal of $x\log(1/x)$. Here the added one in the
logarithmic factor removes the singularity at the right endpoint. -/
theorem reciprocal_log_mass_and_tail :
    (∀ a ∈ Ioc (0 : ℝ) 1, (∫ x in a..1, profile x) = log (1 - log a)) ∧
      ∀ t > (1 : ℝ), t * volume.real (Icc (0 : ℝ) 1 ∩ {x | t ≤ profile x}) ≤ 1 / (1 + log t) :=
  ⟨fun _ ↦ profile_mass, fun _ ↦ profile_tail⟩

/-- **Vanishing scaled tail mass does not imply integrability on the unit interval.**
There exists a measurable real function $f$, nonnegative on $[0,1]$, whose Lebesgue integral
there is not finite, although $t\,m(\{x\in[0,1]: f(x)\ge t\})\to0$ as $t\to\infty$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §8.3, Exercise 8.5, p. 75, https://bass.math.uconn.edu/. The hint on p. 431
suggests a logarithmic denominator. The witness used here regularizes it near $1$. -/
theorem exists_not_integrableOn_unitInterval_scaled_tail_tendsto_zero :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧
      ¬IntegrableOn f (Icc 0 1) ∧
      Tendsto (fun t : ℝ ↦ t * volume.real (Icc (0 : ℝ) 1 ∩ {x | t ≤ f x})) atTop (𝓝 0) := by
  have hpos (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) : 0 ≤ profile x :=
    div_nonneg zero_le_one (mul_nonneg h.1 (log_factor_pos h).le)
  refine ⟨profile, by fun_prop, hpos, ?_, ?_⟩
  · intro hi
    let B := ∫ x in Icc (0 : ℝ) 1, profile x
    let a := exp (-exp (B + 1))
    have ha : a ∈ Ioc (0 : ℝ) 1 := ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)⟩
    have hle : (∫ x in Ioc a 1, profile x) ≤ B :=
      setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hpos x hx)
        (Eventually.of_forall fun x hx ↦ ⟨ha.1.le.trans hx.1.le, hx.2⟩)
    rw [← integral_of_le ha.2, reciprocal_log_mass_and_tail.1 a ha] at hle
    dsimp only [a] at hle
    rw [log_exp, sub_neg_eq_add] at hle
    have hel := log_le_log (exp_pos (B + 1)) (show exp (B + 1) ≤ 1 + exp (B + 1) by linarith)
    rw [log_exp] at hel
    linarith
  · have ht : Tendsto (fun t : ℝ ↦ 1 / (1 + log t)) atTop (𝓝 0) := by
      simpa only [one_div, Pi.inv_def] using
        (tendsto_atTop_add_const_left _ 1 tendsto_log_atTop).inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      exact mul_nonneg ht0 measureReal_nonneg
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1 using
        reciprocal_log_mass_and_tail.2 t ht1

end MeasureTheory
