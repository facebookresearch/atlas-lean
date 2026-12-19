/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.ThetaLinearFractionalGW
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Distributional identification of the theta-linear-fractional limits -/

@[expose] public section

open MeasureTheory Filter Topology Set MathlibExt.Probability
open MathlibExt.Probability.GaltonWatson

namespace ThetaLinearFractionalGW

/-- For a probability offspring law with PGF `offspring 1 θ a b` on `[0,1]`, `0 < θ ≤ 1`,
`a > 1`, and `b > 0`, the generation laws given survival converge weakly (against all bounded
continuous tests) to a probability law on positive counts. Its PGF is (13) with
`α=(a-1)/(a+b-1)`, `β=b/(a+b-1)` and its mean is `α^(-1/θ)`. When `θ < 1` the tail times
`k^(1+θ)` tends to `-β/(Γ(-θ) θ α^(1+1/θ))`; the finite nonnegative moments have order
strictly below `1+θ`.
Sources: Grosjean and Huillet, arXiv:1607.01915, §4.1, Proposition 2 and Corollary 3. -/
theorem_wanted exists_yaglom_law {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ a b : ℝ}
    (h : HasOffspringPGF ν θ a b) (ht : 0 < θ) (ht' : θ ≤ 1) (ha : 1 < a) (hb : 0 < b) :
    let α := (a - 1) / (a + b - 1)
    let β := b / (a + b - 1)
    ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ Q {0} = 0 ∧
      (∀ f : BoundedContinuousFunction ℕ ℝ, Tendsto
        (fun n => ∫ k, f k ∂ProbabilityTheory.cond (law ν n) ({0} : Set ℕ)ᶜ)
        atTop (𝓝 (∫ k, f k ∂Q))) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, pgf id Q z = 1 - (1 - z) * (α + β * (1 - z) ^ θ) ^ (-θ)⁻¹) ∧
      (∫ k : ℕ, (k : ℝ) ∂Q) = α ^ (-θ)⁻¹ ∧
      (θ < 1 → Tendsto (fun k : ℕ => (k : ℝ) ^ (1 + θ) * Q.real (Ioi k)) atTop
        (𝓝 (-β / (Real.Gamma (-θ) * θ * α ^ (1 + θ⁻¹)))) ∧
        ∀ p : ℝ, 0 ≤ p → (Integrable (fun k : ℕ => (k : ℝ) ^ p) Q ↔ p < 1 + θ))

end ThetaLinearFractionalGW
