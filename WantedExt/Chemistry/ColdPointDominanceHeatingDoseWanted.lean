/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Kinetics.ThermalInactivation
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic

open Set Chemistry.Kinetics.ThermalInactivation

namespace WantedExt.Chemistry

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
public theorem_wanted coldPointDominance_heatingDose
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
            fValue Tref z Tnewton t

end WantedExt.Chemistry
