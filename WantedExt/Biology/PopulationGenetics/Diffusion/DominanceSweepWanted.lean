/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance

/-!
# Sweep duration and hitchhiking genealogy under dominance: the limit theorems

The diffusion and coalescent limits of Ewing, Hermisson, Pfaffelhuber and Rudolf (2011) for a
beneficial allele with dominance `h`, stated for solutions of the martingale problems of
`Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep`.

* The sweep diffusion `X` is a solution of `IsWrightFisherDriftSolution (sweepDrift α h)`, and
  the diffusion conditioned to fix, `X*`, a solution of
  `IsWrightFisherDriftSolution (conditionedSweepDrift α h)` started at `0` almost surely. Its
  fixation time `T* = fixationTime X`, the length of the sweep, has mean `E_0[T*]` and variance
  `V_0[T*]`.
* A family indexed by the scaled selection coefficient `α` has, for every `α > 0`, a probability
  measure `μ_α`, a filtration `ℱ_α` and a process `X_α` on a common sample space; `~` is
  `Asymptotics.IsEquivalent` along `α → ∞`.
* `Y*` is a solution of `IsExplodingSolution` started at `0` almost surely, with explosion time
  `T_Y* = explosionTime Y`.

## Main statements

* `measureReal_fixation_sweepDrift` (equation (6.2)): for all real `α`, `h` and `x`, a solution
  of the sweep martingale problem started at `x` is eventually at `1` with probability
  `fixationProb (sweepDrift α h) (fun x => x * (1 - x)) x`.
* `fixationTime_moments` (equation (6.4)): for `α > 0` and `h ∈ [0, 1]`, `T*` of a solution
  started at `0` is square integrable with mean `sweepMeanTime α h` and variance
  `sweepTimeVariance α h`.
* `fixationTime_recessive` (Theorem 1): for `h = 0`,
  `E_0[T*] - 4 c_cat / (√π √α) ~ 3 log α / (2α)`, and `V_0[T*] ~ c / α` for some `c > 0`.
* `fixationTime_mean_incomplete`, `fixationTime_variance_incomplete` (Theorem 3, item 1): for
  `0 < h < 1`,
  `E_0[T*] = (log (2α) + γ + (2 - 3h) log h + (3h - 1) log (1 - h)) / (α h (1 - h)) + o(1 / α)`,
  and there are `c', c'' > 0`, not depending on `h`, with
  `V_0[T*] ~ (c' / h² + c'' / (1 - h)²) / α²`.
* `fixationTime_dominant` (Theorem 3, item 2): for `h = 1`,
  `E_0[T*] - π^{3/2} / (2 √α) ~ 3 log α / (2α)`, and `V_0[T*] ~ c''' / α` for some `c''' > 0`.
* `lineageBeneficialProb_recessive` (Theorem 2, equation (3.6)): for `h = 0` and recombination
  rates with `ρ_α / √α → κ ∈ (0, ∞)`, the probability that a single lineage stays in the
  beneficial background through the sweep is `~ E_0[e^{-κ √α T*}]`.
* `lineageBeneficialProb_incomplete` (Theorem 4, equation (4.5)): for `0 < h < 1` and
  `ρ_α log α / α → κ ∈ (0, ∞)`, the same probability tends to `e^{-κ / h}`.
* `meanExplosionTime_eq`, `explosionTime_mean` (Lemma 6.3, equations (6.8) and (6.10)): the
  Green integral of `Y*` and the mean of `T_Y*` started at `0` both equal `4 c_cat / √π`.
* `tendsto_sqrt_mul_fixationTime` (Lemma 6.3, equation (6.9)): for `h = 0`, `√α T*` converges
  in distribution to `T_Y*`.

Theorem 2's statement (3.7) on `n` lineages and Theorem 4's statement (4.6) on two lineages need
the full structured coalescent along the path of `X*`; they are not stated here.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
doi:10.1007/s00285-010-0382-4; arXiv:1005.5536v2 (numbering of the arXiv version), Sections 2,
3, 4 and 6.
-/

@[expose] public section

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb)

/-- **Fixation probability of the sweep diffusion with dominance** (Kimura). For all real `α`,
`h` and `x`, every sample space `Ω`, filtration `ℱ`, probability measure `μ` and process `X`
solving the martingale problem `IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X` with
`X 0 = x` almost surely, the probability that `X` is eventually at `1` is
`fixationProb (sweepDrift α h) (fun x => x * (1 - x)) x`, which is the scale ratio
`S(x) / S(1)` of `fixationProb_sweepDrift`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.2); M. Kimura, *On the probability of fixation of mutant genes in a population*,
Genetics 47 (1962) 713–719. -/
theorem_wanted measureReal_fixation_sweepDrift (α h x : ℝ) (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = x) :
    μ.real {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X t ω = 1} =
      fixationProb (sweepDrift α h) (fun x => x * (1 - x)) x

/-- **Mean and variance of the sweep duration as Green integrals.** For `α > 0` and
`h ∈ [0, 1]`, every sample space `Ω`, filtration `ℱ`, probability measure `μ` and process `X`
solving the martingale problem `IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X`
of the sweep diffusion conditioned to fix, with `X 0 = 0` almost surely, the fixation time
`T* = fixationTime X` is square integrable, `E[T*] = sweepMeanTime α h` and
`V[T*] = sweepTimeVariance α h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equations (6.3) and (6.4). -/
theorem_wanted fixationTime_moments (α h : ℝ) (hα : 0 < α) (hh : h ∈ Icc (0 : ℝ) 1)
    (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    MemLp (fun ω => (fixationTime X ω : ℝ)) 2 μ ∧
      ∫ ω, (fixationTime X ω : ℝ) ∂μ = sweepMeanTime α h ∧
      variance (fun ω => (fixationTime X ω : ℝ)) μ = sweepTimeVariance α h

/-- **Length of the recessive sweep.** Let `h = 0`. For every sample space `Ω` and every family
of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every
`α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α 0` with
`X_α 0 = 0` almost surely, the fixation times `T*_α = fixationTime X_α` satisfy, as `α → ∞`,

`E[T*_α] - (4 c_cat / √π) (1 / √α) ~ 3 log α / (2α)`,

with `c_cat = Real.catalanConstant`, and there is `c > 0` with `V[T*_α] ~ c / α`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 1, equations (3.3) and (3.4). -/
theorem_wanted fixationTime_recessive (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    ((fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α - 4 * Real.catalanConstant / √π * (1 / √α))
        ~[atTop] fun α => 3 * log α / (2 * α)) ∧
      ∃ c : ℝ, 0 < c ∧
        (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) ~[atTop] fun α => c / α

/-- **Mean length of an incompletely dominant sweep.** Let `0 < h < 1`. For every sample space
`Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such
that, for every `α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α h`
with `X_α 0 = 0` almost surely, the fixation times `T*_α = fixationTime X_α` satisfy

`E[T*_α] = (log (2α) + γ + (2 - 3h) log h + (3h - 1) log (1 - h)) / (α h (1 - h)) + o(1 / α)`

as `α → ∞`, with `γ` the Euler–Mascheroni constant.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 3, item 1, equation (4.2); O. van Herwaarden and N. van der Wal, *Extinction time and age of
an allele in a large finite population*, Theor. Popul. Biol. 61 (2002) 311–318. -/
theorem_wanted fixationTime_mean_incomplete (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) (Ω : Type)
    [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α -
        (log (2 * α) + eulerMascheroniConstant + (2 - 3 * h) * log h +
          (3 * h - 1) * log (1 - h)) / (α * h * (1 - h))) =o[atTop] fun α => 1 / α

/-- **Variance of the length of an incompletely dominant sweep.** There are `c' > 0` and
`c'' > 0` such that for every `h ∈ (0, 1)`, every sample space `Ω` and every family of
filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every `α > 0`,
`X_α` solves the martingale problem for `conditionedSweepDrift α h` with `X_α 0 = 0` almost
surely, the fixation times `T*_α = fixationTime X_α` satisfy

`V[T*_α] ~ (c' / h² + c'' / (1 - h)²) / α²` as `α → ∞`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 3, item 1. -/
theorem_wanted fixationTime_variance_incomplete :
    ∃ c' c'' : ℝ, 0 < c' ∧ 0 < c'' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω),
        (∀ α, IsProbabilityMeasure (μ α)) → ∀ X : ℝ → ℝ≥0 → Ω → ℝ,
        (∀ α, 0 < α →
          IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α)) →
        (∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) →
        (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) ~[atTop]
          fun α => (c' / h ^ 2 + c'' / (1 - h) ^ 2) / α ^ 2

/-- **Length of a dominant sweep.** Let `h = 1`. For every sample space `Ω` and every family of
filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every `α > 0`,
`X_α` solves the martingale problem for `conditionedSweepDrift α 1` with `X_α 0 = 0` almost
surely, the fixation times `T*_α = fixationTime X_α` satisfy, as `α → ∞`,

`E[T*_α] - π^{3/2} / (2 √α) ~ 3 log α / (2α)`,

and there is `c''' > 0` with `V[T*_α] ~ c''' / α`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 3, item 2, equation (4.3). -/
theorem_wanted fixationTime_dominant (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 1) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    ((fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α - π ^ ((3 : ℝ) / 2) / (2 * √α))
        ~[atTop] fun α => 3 * log α / (2 * α)) ∧
      ∃ c : ℝ, 0 < c ∧
        (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) ~[atTop] fun α => c / α

/-- **A single lineage in a recessive sweep.** Let `h = 0`, `κ > 0` and let the recombination
rates `ρ_α` satisfy `ρ_α / √α → κ` as `α → ∞`. For every sample space `Ω` and every family of
filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every `α > 0`,
`X_α` solves the martingale problem for `conditionedSweepDrift α 0` with `X_α 0 = 0` almost
surely, write `T*_α = fixationTime X_α`. The probability that a lineage sampled in the
beneficial background at the end of the sweep is there at its start, the mean over `μ_α` of
`lineageBeneficialProb ρ_α T*_α X_α T*_α`, is asymptotically equivalent to
`E[exp (-κ √α T*_α)]`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 2, equation (3.6). -/
theorem_wanted lineageBeneficialProb_recessive (κ : ℝ) (hκ : 0 < κ) (ρ : ℝ → ℝ)
    (hρ : Tendsto (fun α => ρ α / √α) atTop (𝓝 κ)) (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) ~[atTop]
      fun α => ∫ ω, exp (-(κ * (√α * fixationTime (X α) ω))) ∂μ α

/-- **A single lineage in an incompletely dominant sweep.** Let `0 < h < 1`, `κ > 0` and let
the recombination rates `ρ_α` satisfy `ρ_α log α / α → κ` as `α → ∞`. For every sample space
`Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such
that, for every `α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α h`
with `X_α 0 = 0` almost surely, write `T*_α = fixationTime X_α`. The probability that a lineage
sampled in the beneficial background at the end of the sweep is there at its start, the mean
over `μ_α` of `lineageBeneficialProb ρ_α T*_α X_α T*_α`, tends to `exp (-κ / h)`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 4, equation (4.5). -/
theorem_wanted lineageBeneficialProb_incomplete (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) (κ : ℝ)
    (hκ : 0 < κ) (ρ : ℝ → ℝ) (hρ : Tendsto (fun α => ρ α * log α / α) atTop (𝓝 κ))
    (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    Tendsto (fun α => ∫ ω, lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) atTop
      (𝓝 (exp (-(κ / h))))

/-- **Green integral of the diffusion conditioned to explode.** The integral
`∫₀^∞ G^{Y,*}(0, ξ) dξ` (`meanExplosionTime`) equals `4 c_cat / √π`, with
`c_cat = Real.catalanConstant`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
proof of Lemma 6.3, equation (6.10). -/
theorem_wanted meanExplosionTime_eq : meanExplosionTime = 4 * Real.catalanConstant / √π

/-- **Mean explosion time of the diffusion conditioned to explode.** For every sample space
`Ω`, filtration `ℱ`, probability measure `μ` and process `Y` solving the martingale problem
`IsExplodingSolution ℱ μ Y` with `Y 0 = 0` almost surely, the explosion time
`T_Y* = explosionTime Y` is integrable and `E[T_Y*] = 4 c_cat / √π`, with
`c_cat = Real.catalanConstant`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Lemma 6.3, equation (6.8). -/
theorem_wanted explosionTime_mean (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℝ≥0 → Ω → ℝ≥0∞)
    (hY : IsExplodingSolution ℱ μ Y) (hY0 : ∀ᵐ ω ∂μ, Y 0 ω = 0) :
    Integrable (fun ω => (explosionTime Y ω : ℝ)) μ ∧
      ∫ ω, (explosionTime Y ω : ℝ) ∂μ = 4 * Real.catalanConstant / √π

/-- **The rescaled recessive sweep duration converges to the explosion time.** Let `h = 0`.
For every sample space `Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α`
and processes `X_α` such that, for every `α > 0`, `X_α` solves the martingale problem for
`conditionedSweepDrift α 0` with `X_α 0 = 0` almost surely, and for every sample space `Ω'`,
filtration `𝒢`, probability measure `ν` and process `Y` solving `IsExplodingSolution 𝒢 ν Y`
with `Y 0 = 0` almost surely, `√α T*_α` converges in distribution to `T_Y*` as `α → ∞`, where
`T*_α = fixationTime X_α` and `T_Y* = explosionTime Y`: for every bounded continuous
`g : ℝ → ℝ`, `E[g (√α T*_α)] → E[g (T_Y*)]`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Lemma 6.3, equation (6.9). -/
theorem_wanted tendsto_sqrt_mul_fixationTime (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) (Ω' : Type) [mΩ' : MeasurableSpace Ω']
    (𝒢 : Filtration ℝ≥0 mΩ') (ν : Measure Ω') [IsProbabilityMeasure ν] (Y : ℝ≥0 → Ω' → ℝ≥0∞)
    (hY : IsExplodingSolution 𝒢 ν Y) (hY0 : ∀ᵐ ω ∂ν, Y 0 ω = 0) (g : ℝ → ℝ)
    (hg : Continuous g) (hgb : ∃ C : ℝ, ∀ t, |g t| ≤ C) :
    Tendsto (fun α => ∫ ω, g (√α * fixationTime (X α) ω) ∂μ α) atTop
      (𝓝 (∫ ω, g (explosionTime Y ω) ∂ν))

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
