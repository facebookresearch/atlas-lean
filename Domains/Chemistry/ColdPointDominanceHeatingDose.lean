/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Kinetics.ThermalInactivation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith


/-!
# Cold-point dominance and Newton heating dose bound

Compare the F-values and decimal reductions of ordered continuous temperature histories.
For Newton heating with a positive heating constant and initial temperature at most the medium
temperature, prove monotonicity and a lower dose bound from the second half of the time interval.

## Main results

* Cold-point dominance for positive
  `z`-value, positive decimal reduction time and positive initial count, together with Newton
  heating monotonicity and the midpoint dose bound for nonnegative elapsed time.

Source: Aparna Kuna, "Thermal Death Time Curves", in _Principles of the Food Processing &
Preservation_, §§6.4, 6.6 and 6.8: decimal reduction time at a fixed temperature,
its temperature dependence and the F-value convention,
https://ebooks.inflibnet.ac.in/ftp1/chapter/thermal-death-time-curves/.
-/

public section

open Set Chemistry.Kinetics.ThermalInactivation

namespace Domains.Chemistry

/-- **Cold-point dominance and Newton heating dose bound.** Under log-linear inactivation
(`Chemistry.Kinetics.ThermalInactivation.log_linear_inactivation`), let `T` and `Tcold` be
temperature histories continuous on `[0, tf]` with `Tcold s ≤ T s` there, so `T` is any
point history dominating the cold-point history. For `z`-value `z > 0`, the F-value
(`fValue`) of `T` dominates that of `Tcold` at every `t ∈ [0, tf]`, and for decimal
reduction time `Dref > 0` and initial count `N₀ > 0`, the decimal reduction
`logb 10 (N₀ / N t)` with `N t = N₀ * exp (-∫₀ᵗ k ds)` (`rate`) under `T` is at least that
under `Tcold`.

For Newton heating `Tnewton s = Tm - (Tm - T0) * exp (-h * s)` with `h > 0` and `T0 ≤ Tm`,
the temperature is nondecreasing (`Monotone`), and for `t ≥ 0` the F-value satisfies
`F(t) ≥ (t / 2) * 10 ^ ((Tnewton (t / 2) - Tref) / z)`.

Continuity on `[0, tf]` is a hypothesis of `log_linear_inactivation` and of the
comparison here.

Source: Aparna Kuna, "Thermal Death Time Curves", in _Principles of the Food Processing &
Preservation_, §§6.4, 6.6 and 6.8: decimal reduction time at a fixed temperature,
its temperature dependence and the F-value convention,
https://ebooks.inflibnet.ac.in/ftp1/chapter/thermal-death-time-curves/. -/
public theorem coldPointDominance_heatingDose
    (Tref z : ℝ) (hz : 0 < z) :
    (∀ (T Tcold : ℝ → ℝ) (tf Dref N₀ : ℝ)
      (hD : 0 < Dref) (hN₀ : 0 < N₀)
      (hT : ContinuousOn T (Icc 0 tf))
      (hTc : ContinuousOn Tcold (Icc 0 tf))
      (hdom : ∀ s ∈ Icc 0 tf, Tcold s ≤ T s),
      ∀ t ∈ Icc 0 tf,
        fValue Tref z Tcold t ≤ fValue Tref z T t ∧
        Real.logb 10 (N₀ / (N₀ * Real.exp (-∫ s in (0 : ℝ)..t,
          rate Dref Tref z (Tcold s)))) ≤
        Real.logb 10 (N₀ / (N₀ * Real.exp (-∫ s in (0 : ℝ)..t,
          rate Dref Tref z (T s))))) ∧
    ∀ (Tm T0 h : ℝ) (hh : 0 < h) (hle : T0 ≤ Tm),
      let Tnewton : ℝ → ℝ := fun s => Tm - (Tm - T0) * Real.exp (-h * s)
      Monotone Tnewton ∧
        ∀ t : ℝ, 0 ≤ t →
          (t / 2) * (10 : ℝ) ^ ((Tnewton (t / 2) - Tref) / z) ≤
            fValue Tref z Tnewton t := by
  constructor
  · intro T Tcold tf Dref N₀ hD hN₀ hT hTc hdom t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 tf := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hc : ContinuousOn (fun s => (10 : ℝ) ^ ((Tcold s - Tref) / z)) (Icc 0 t) :=
      (Real.continuous_const_rpow (by norm_num : (10 : ℝ) ≠ 0)).comp_continuousOn
        (((hTc.mono hsub).sub continuousOn_const).div_const z)
    have hw : ContinuousOn (fun s => (10 : ℝ) ^ ((T s - Tref) / z)) (Icc 0 t) :=
      (Real.continuous_const_rpow (by norm_num : (10 : ℝ) ≠ 0)).comp_continuousOn
        (((hT.mono hsub).sub continuousOn_const).div_const z)
    have hF : fValue Tref z Tcold t ≤ fValue Tref z T t :=
      intervalIntegral.integral_mono_on ht.1
        (hc.intervalIntegrable_of_Icc ht.1) (hw.intervalIntegrable_of_Icc ht.1)
        (fun s hs => Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (sub_le_sub_right (hdom s (hsub hs)) Tref) hz.le))
    refine ⟨hF, ?_⟩
    rw [(log_linear_inactivation Dref Tref z hTc hN₀).2.2.2 t ht,
      (log_linear_inactivation Dref Tref z hT hN₀).2.2.2 t ht]
    exact div_le_div_of_nonneg_right hF hD.le
  · intro Tm T0 h hh hle Tnewton
    have hmono : Monotone Tnewton := by
      intro a b hab
      apply sub_le_sub_left _ Tm
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hh.le))
    refine ⟨hmono, ?_⟩
    intro t ht
    have hm : 0 ≤ t / 2 := by linarith
    have hmt : t / 2 ≤ t := by linarith
    have hf : Continuous (fun s => (10 : ℝ) ^ ((Tnewton s - Tref) / z)) := by
      dsimp [Tnewton]
      fun_prop
    have hfirst : 0 ≤ ∫ s in (0 : ℝ)..t / 2,
        (10 : ℝ) ^ ((Tnewton s - Tref) / z) :=
      intervalIntegral.integral_nonneg hm
        (fun s _ => (Real.rpow_pos_of_pos (by norm_num) _).le)
    have hsecond : (∫ _ in (t / 2)..t,
        (10 : ℝ) ^ ((Tnewton (t / 2) - Tref) / z)) ≤
        ∫ s in (t / 2)..t, (10 : ℝ) ^ ((Tnewton s - Tref) / z) :=
      intervalIntegral.integral_mono_on hmt
        (continuous_const.intervalIntegrable (t / 2) t)
        (hf.intervalIntegrable (t / 2) t)
        (fun s (hs : s ∈ Icc (t / 2) t) =>
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
            (div_le_div_of_nonneg_right (sub_le_sub_right (hmono hs.1) Tref) hz.le))
    rw [intervalIntegral.integral_const, smul_eq_mul,
      (by linarith : t - t / 2 = t / 2)] at hsecond
    unfold fValue
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (t / 2)) (hf.intervalIntegrable (t / 2) t)]
    exact hsecond.trans (le_add_of_nonneg_left hfirst)

end Domains.Chemistry
