/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Domains.Biology.Phylogenetics.FordAlphaModel

/-!
# Joint limit law of cherries and pitchforks under Ford's alpha model

The strong law and central limit theorem for the joint cherry/pitchfork counts
(`ford_alpha_joint_limit_law`), and the ratio, pitchfork-density, variance and
covariance-sign corollaries, each stated on its own, over the model in
`Domains.Biology.Phylogenetics.FordAlphaModel`.
-/

@[expose] public section

namespace WantedExt.Biology.FordAlphaCherryPitchforkWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Phylogenetics.FordAlphaModel

/-- **Joint limit law of cherries and pitchforks under Ford's alpha model.**
For every `α ∈ [0, 1]`, with `(Aₙ, Cₙ)` the pitchfork and cherry counts of the
Ford tree `Tₙ` built from i.i.d. uniform noise: `(Aₙ, Cₙ) / n → (ν, μ)` almost
surely, and `((Aₙ, Cₙ) - n * (ν, μ)) / √n` converges in distribution to the
centred bivariate normal with covariance `S`. The cases `α = 0`, `α = 1 / 2` and
`α = 1` are the Yule, uniform (PDA) and comb models.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2. -/
theorem_wanted ford_alpha_joint_limit_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ • jointCounts α U n ω) atTop
      (𝓝 (fordMean α))) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
        (jointCounts α U n ω - ((n : ℝ) • fordMean α)))
      atTop id (fun _ => P) (multivariateGaussian 0 (fordCov α))

/-- **Ratio of pitchforks to cherries under Ford's alpha model.** For `0 ≤ α < 1`,
with `Aₙ` and `Cₙ` the pitchfork and cherry counts of the Ford tree `Tₙ` built from
i.i.d. uniform noise, `Aₙ / Cₙ → 1 / 2` almost surely.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (i). -/
theorem_wanted ford_alpha_pitchfork_cherry_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (α < 1 →
      ∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => (pitchforkCount (fordTree α U n ω) : ℝ) /
          (cherryCount (fordTree α U n ω) : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)))

/-- **Pitchfork density under Ford's alpha model.** For `α ∈ [0, 1]`, with `Aₙ` the
pitchfork count of the Ford tree `Tₙ` built from i.i.d. uniform noise, `Aₙ / n → ν`
almost surely, where `ν = (1 - α) / (2 * (3 - 2 * α))` decreases strictly on `[0, 1]`
from `1 / 6` (Yule) to `0` (comb).

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (ii). -/
theorem_wanted ford_alpha_pitchfork_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => (pitchforkCount (fordTree α U n ω) : ℝ) / (n : ℝ))
        atTop (𝓝 (fordNu α))) ∧
      StrictAntiOn fordNu (Set.Icc (0 : ℝ) 1) ∧ fordNu 0 = 1 / 6 ∧ fordNu 1 = 0)

/-- **Limiting pitchfork variance under Ford's alpha model.** The limiting variance
`τ²` of `Aₙ / √n` decreases strictly on `[0, 1]` from `23 / 420` to `0`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (iii). -/
theorem_wanted ford_alpha_pitchfork_variance_strictAnti :
    (StrictAntiOn fordTauSq (Set.Icc (0 : ℝ) 1) ∧ fordTauSq 0 = 23 / 420 ∧
      fordTauSq 1 = 0)

/-- **Sign of the limiting cherry–pitchfork covariance under Ford's alpha model.** The
limiting covariance `ρ` of `(Aₙ, Cₙ) / √n` is negative for `0 ≤ α < 1 / 2`, zero at
`α = 1 / 2`, positive for
`1 / 2 < α < 1`, and the limiting covariance matrix `S` is zero at `α = 1`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (v), and Remark 3, item 3, for `S = 0` at `α = 1`. -/
theorem_wanted ford_alpha_cov_sign :
    ((∀ a : ℝ, 0 ≤ a → a < 1 / 2 → fordRho a < 0) ∧ fordRho (1 / 2) = 0 ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 → 0 < fordRho a) ∧ fordCov 1 = 0)

end WantedExt.Biology.FordAlphaCherryPitchforkWanted
