/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.PeriodicLogisticWanted

open Filter Set
open scoped Topology

/-- A solution of `ρ' = ρ (a - ρ)` on the forward time interval `[0, ∞)`. -/
def IsForwardSolution (a ρ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ρ (ρ t * (a t - ρ t)) (Ici 0) t

/-- For a positive period `T` and continuous `T`-periodic growth rate `a`, a positive
mean growth rate gives a unique positive `T`-periodic logistic solution, with the displayed
integral formula. It attracts every forward solution with positive initial value, and its
time average equals the mean growth rate. For nonpositive mean growth rate, including zero,
every nonnegative forward solution tends to zero.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis (2018), Section 1.3 (Propositions 1–2 and Theorem 4), Section 1.4
and Section 2, https://doi.org/10.1137/18M1175185. -/
public theorem_wanted periodic_logistic (a : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (ha : Continuous a) (hperiod : Function.Periodic a T) :
    let mean := (1 / T) * ∫ s in (0 : ℝ)..T, a s
    (0 < mean →
      ∃ ρPeriodic : ℝ → ℝ,
        (∀ t, 0 < ρPeriodic t) ∧
        Function.Periodic ρPeriodic T ∧
        (∀ t, HasDerivAt ρPeriodic (ρPeriodic t * (a t - ρPeriodic t)) t) ∧
        (∀ t, ρPeriodic t =
          (1 - Real.exp (-(∫ s in (0 : ℝ)..T, a s))) /
            (∫ s in t..(t + T), Real.exp (-(∫ θ in s..(t + T), a θ)))) ∧
        (∀ ρ : ℝ → ℝ,
          (∀ t, 0 < ρ t) →
          Function.Periodic ρ T →
          (∀ t, HasDerivAt ρ (ρ t * (a t - ρ t)) t) →
          ρ = ρPeriodic) ∧
        (∀ ρ : ℝ → ℝ, IsForwardSolution a ρ → 0 < ρ 0 →
          Tendsto (fun t => |ρ t - ρPeriodic t|) atTop (𝓝 (0 : ℝ))) ∧
        (1 / T) * (∫ t in (0 : ℝ)..T, ρPeriodic t) = mean) ∧
    (mean ≤ 0 →
      ∀ ρ : ℝ → ℝ, IsForwardSolution a ρ →
        (∀ t ∈ Ici (0 : ℝ), 0 ≤ ρ t) →
        Tendsto ρ atTop (𝓝 (0 : ℝ)))

end WantedExt.Biology.PeriodicLogisticWanted
