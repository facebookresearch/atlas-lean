/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The radial Gibbs integral in the Shannon lower bound -/

namespace InformationTheory

open MeasureTheory Set Real

private theorem radial_profile_integral {n : ℕ} (hn : 0 < n) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-s * t ^ r)) =
      s ^ (-((n : ℝ) / r)) * (1 / r) * Real.Gamma ((n : ℝ) / r) := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := r)
    (q := ((n - 1 : ℕ) : ℝ)) (b := s) hr
      (by have h := (Nat.cast_nonneg (n-1) : (0:ℝ) ≤ ((n-1:ℕ):ℝ)); linarith) hs
  simp only [Real.rpow_natCast, hcast, neg_div, neg_mul, one_div] at h ⊢
  exact h

-- The gap to the optimum is a positive multiple of u - 1 - log u.
private theorem unique_log_max {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (c : ℝ) {s : ℝ} (hs : 0 < s) :
    a * Real.log s - s * D - c ≤ a * Real.log (a / D) - a - c ∧
      (a * Real.log s - s * D - c = a * Real.log (a / D) - a - c ↔ s = a / D) := by
  let t := a / D
  have ht : 0 < t := div_pos ha hD
  have htD : t * D = a := by
    dsimp only [t]
    field_simp [hD.ne']
  have hratio : a * (s / t) = s * D := by
    dsimp only [t]
    field_simp [ha.ne', hD.ne']
  have gap :
      (a * Real.log t - a - c) - (a * Real.log s - s * D - c) =
        a * (s / t - 1 - Real.log (s / t)) := by
    rw [Real.log_div hs.ne' ht.ne']
    linear_combination -hratio
  have hu := div_pos hs ht
  have hnon := mul_nonneg ha.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hu))
  change _ ≤ a * Real.log t - a - c ∧ (_ = a * Real.log t - a - c ↔ s = t)
  constructor
  · linarith only [gap, hnon]
  · constructor
    · intro he
      by_contra hne
      have hne' : s / t ≠ 1 := by
        intro h
        apply hne
        simpa using (div_eq_iff ht.ne').mp h
      have hpos := mul_pos ha (sub_pos.mpr (Real.log_lt_sub_one_of_pos hu hne'))
      linarith only [he, gap, hpos]
    · intro he
      rw [he, htD]

/-- **The Gibbs partition integral for power distortion and its unique optimal slope.**
For a norm on a positive-dimensional real space of dimension `d`, write `V` for the Haar
measure of the closed unit ball and `a = d/r`. For any `r > 0` and `s > 0`, the kernel
`exp (-s * ‖w‖^r)` is integrable and its integral is `Γ(a+1) V s^(-a)`. At positive
distortion budget `D`, the maximum of `-log (Z s) - s*D` over positive slopes is
`a*log(a/D) - a - log(Γ(a+1) V)`, attained only at `s = a/D`. Logarithms are natural.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.22(a)–(b), p. 550, asks for the unit-ball volume properties
and partition integral; part (d), p. 551, asks to optimize the slope in the Shannon lower
bound. The integral and scalar optimization, including uniqueness, are proved here for
additive Haar measure. The mutual-information inequality in part (c) is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shannon_radial_partition {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    let V := μ.real (Metric.closedBall (0 : E) 1)
    let a := (Module.finrank ℝ E : ℝ) / r
    let K := Real.Gamma (a + 1) * V
    let Z := fun s : ℝ => ∫ w : E, Real.exp (-s * ‖w‖ ^ r) ∂μ
    let Φ := fun s : ℝ => -Real.log (Z s) - s * D
    0 < V ∧ μ (Metric.closedBall (0 : E) 1) < ⊤ ∧
      (∀ s : ℝ, 0 < s →
        Integrable (fun w : E => Real.exp (-s * ‖w‖ ^ r)) μ ∧ Z s = K * s ^ (-a)) ∧
      ∀ s : ℝ, 0 < s →
        Φ s ≤ a * Real.log (a / D) - a - Real.log K ∧
          (Φ s = a * Real.log (a / D) - a - Real.log K ↔ s = a / D) := by
  intro V a K Z Φ
  let n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos (R := ℝ) (M := E)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := div_pos hn' hr
  have hballs : μ (Metric.closedBall (0 : E) 1) = μ (Metric.ball (0 : E) 1) := by
    simpa using Measure.addHaar_closedBall μ (0 : E) (show (0 : ℝ) ≤ 1 by norm_num)
  have hopen : μ.real (Metric.ball (0 : E) 1) = V := by
    simp only [V, measureReal_def, hballs]
  have hV : 0 < V := by
    rw [← hopen]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hK : 0 < K := mul_pos (Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)) hV
  have eval (s : ℝ) (hs : 0 < s) : Z s = K * s ^ (-a) := by
    let f := fun t : ℝ => Real.exp (-s * t ^ r)
    have hpolar :
        Z s = (n : ℝ) * (V * ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * f t) := by
      simpa only [Z, n, f, nsmul_eq_mul, smul_eq_mul, hopen, mul_assoc] using
        (integral_fun_norm_addHaar μ f)
    have hprof :
        (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * f t) =
          s ^ (-a) * (1 / r) * Real.Gamma a := radial_profile_integral hn hr hs
    rw [hpolar, hprof]
    change _ = (Real.Gamma (a + 1) * V) * s ^ (-a)
    rw [Real.Gamma_add_one ha.ne']
    change _ = (((n : ℝ) / r) * Real.Gamma a * V) * s ^ (-a)
    ring
  refine ⟨hV, ?_, ?_, ?_⟩
  · rw [hballs]
    exact measure_ball_lt_top
  · intro s hs
    have hz : 0 < Z s := (eval s hs).symm ▸ mul_pos hK (Real.rpow_pos_of_pos hs _)
    exact ⟨Integrable.of_integral_ne_zero hz.ne', eval s hs⟩
  · intro s hs
    have hscore : Φ s = a * Real.log s - s * D - Real.log K := by
      dsimp only [Φ]
      rw [eval s hs, Real.log_mul hK.ne' (Real.rpow_pos_of_pos hs _).ne',
        Real.log_rpow hs]
      ring
    rw [hscore]
    exact unique_log_max ha hD (Real.log K) hs

end InformationTheory
