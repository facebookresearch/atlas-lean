/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.BifurcatingMalthusianGrowth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The birth-stationary Cesàro limit

The Tauberian part of the first-moment theorem is stated separately from the exponential
bound. It asserts a limit of time averages, not pointwise convergence of the normalized mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real BifurcatingPopulation
open scoped ENNReal NNReal Topology

namespace BifurcatingPopulation

/-- **Cesàro growth of a birth-stationary binary population.**
On a probability space, let the lifetimes be measurable, almost surely strictly positive,
and birth-stationary. Let `ν > 0` be the greatest lower bound of the nonempty convergence set
of the binary lineage transform, and let the Abel limit in (2.6) exist with finite real value
`C > 0`. The mean is finite at every nonnegative time, and the average on `[0,t]` of the mean
multiplied by `exp(-νs)` tends to `C`. In the integral `s.toNNReal` is just `s` for `s ≥ 0`.
Sources: Louhichi and Ycart, arXiv:1307.0343, Theorem 2.1, equations (2.5)–(2.7). -/
theorem_wanted tendsto_cesaro_mean_population {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (T v))
    (hp : ∀ v, ∀ᵐ ω ∂μ, 0 < T v ω) (hs : BirthStationary T μ) (ν C : ℝ)
    (hν : 0 < ν) (hC : 0 < C) (hne : (convergenceSet T μ).Nonempty)
    (habscissa : IsGLB (convergenceSet T μ) ν)
    (hres : Tendsto (fun g : ℝ => g / (g + ν) * ∑' n : ℕ, (2 : ℝ) ^ n *
      mgf (birthDate T (List.replicate (n + 1) false)) μ (-(g + ν))) (𝓝[>] 0) (𝓝 C)) :
    (∀ t : ℝ≥0, (∫⁻ ω, population T t ω ∂μ) ≠ ⊤) ∧
      Tendsto (fun t : ℝ => (1 / t) * ∫ s in (0 : ℝ)..t,
        exp (-ν * s) * (∫⁻ ω, population T s.toNNReal ω ∂μ).toReal) atTop (𝓝 C)

end BifurcatingPopulation
