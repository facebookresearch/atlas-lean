/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Selective sweeps with arbitrary dominance

A beneficial allele `B` in a diploid Wright–Fisher population of `N` individuals has genotype
fitnesses `1 + s`, `1 + s h` and `1` for `BB`, `Bb` and `bb`, so `h` is its dominance
coefficient (`h = 0` recessive, `h = 1 / 2` co-dominant, `h = 1` dominant). This file sets up
the model of Ewing, Hermisson, Pfaffelhuber and Rudolf (2011) and proves its elementary parts.

* The Wright–Fisher chain (Section 2.1 of the source): `selectedFreq` is the post-selection
  frequency `p̃ᵢ` and `wfTransition` the binomial transition probability.
* The diffusion (2.1) `dX = α (h + X (1 - 2h)) X (1 - X) dt + √(X (1 - X)) dW` has drift
  `sweepDrift α h`, which is Kimura's `dominanceDrift (α / 2) h` of `GeneralDiffusion`. Its
  scale density and scale function (6.1) are `sweepScaleDensity` and `sweepScale`.
* The process is specified by a martingale problem, `IsWrightFisherDriftSolution`: a continuous
  adapted `[0, 1]`-valued process for which `f (X t) - f (X 0) - ∫₀ᵗ (L f) (X s) ds` is a
  martingale for every `C²` function `f`, where `L` is `diffusionGenerator b (x ↦ x (1 - x))`.
  The process conditioned to fix, `X*` of Definition 2.1, is the solution for the drift
  `conditionedSweepDrift`, and `T* = fixationTime`.
* Single lineages in the structured coalescent (Definition 2.3): `coalescentRate` lists the
  rates and `lineageBeneficialProb` is the probability, along a given frequency path, that one
  lineage started in the beneficial background is in it at a later backward time.
* The objects of the proofs (Section 6): the Green function `sweepGreen` of `X*` (6.3), the
  integrals `sweepMeanTime` and `sweepTimeVariance` of (6.4), the scale function
  `explosionScale` and Green function `explosionGreen` of the diffusion `Y*` of Definition 6.1
  (6.5), its martingale problem `IsExplodingSolution`, and Catalan's constant.

The deep diffusion and coalescent limits of the source (Theorems 1–4 and Lemma 6.3) are stated
in `WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted`.

## Main results

* `fixationProb_sweepDrift`: for `p ∈ [0, 1]`, the analytic fixation probability of the sweep
  diffusion is `S(p) / S(1)` (the right side of (6.2)).
* `fixationProb_recessive_isEquivalent` (Proposition 3.1, analytic form): for `h = 0`, if
  `ε_α > 0` for all large `α` and `ε_α √α → 0`, then `S(ε_α) / S(1) ~ 2 ε_α √(α / π)`.
* `fixationProb_isEquivalent` (Proposition 4.1, analytic form): for `0 < h ≤ 1`, if
  `ε_α > 0` for all large `α` and `ε_α α → 0`, then `S(ε_α) / S(1) ~ 2 h α ε_α`.
* `sweepScale_zero_eq`: for `h = 0` and `α > 0`, `S(x) = S^Y(√α x) / √α` (the rescaling of
  Lemma 6.3), and `tendsto_explosionScale`: `S^Y(x) → √π / 2` as `x → ∞`.
* `sweepGreen_eq_conditionalGreen`: for `x ∈ (0, 1]` and `ξ ∈ (0, 1)`, `sweepGreen` is the
  conditioned sojourn density `conditionalGreen` of `GeneralDiffusion`; `sweepGreen_nonneg`.
* `tendsto_conditionedSweepDrift_zero`: the conditioned drift tends to `1` as `x → 0⁺`.
* `measureReal_fixation_sweepDrift_half`: for `h = 1 / 2`, a solution started at `x` is
  eventually fixed with probability `S(x) / S(1)`.
* `hasDerivAt_lineageBeneficialProb`: for a continuous path, `lineageBeneficialProb` solves the
  forward equation of the two-state chain with the recombination rates of Definition 2.3.
* `catalanConstant_mem_Icc`: `8 / 9 ≤ c_cat ≤ 1`.

## References

* G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
  alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
  doi:10.1007/s00285-010-0382-4; arXiv:1005.5536v2 (numbering of the arXiv version).
* M. Kimura, *On the probability of fixation of mutant genes in a population*, Genetics 47
  (1962) 713–719.
* S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981),
  Chapter 15.
-/

@[expose] public section

open Real Set Filter MeasureTheory Asymptotics
open scoped Topology NNReal ENNReal

namespace Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep

open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator scaleDensity
  scaleFunction fixationProb greenFunction conditionalGreen dominanceDrift
  isRegularDiffusion_dominance fixationProb_dominance IsRegularDiffusion kimuraFixation
  fixationProb_wrightFisher diffusionGenerator_wrightFisher)
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
  (IsWrightFisherSolution measureReal_fixation)

/-! ### The diploid Wright–Fisher model -/

/-- **Allele frequency after diploid selection.** With `N` diploids, `i` copies of `B` among
the `2N` genes, and genotype fitnesses `1 + s`, `1 + s h`, `1` for `BB`, `Bb`, `bb`, this is

`p̃ᵢ = (i² (1 + s) + i (2N - i) (1 + s h)) / D`, where

`D = i² (1 + s) + 2 i (2N - i) (1 + s h) + (2N - i)²`.

A zero denominator gives the value `0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Section 2.1. -/
noncomputable def selectedFreq (N : ℕ) (s h : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) ^ 2 * (1 + s) + i * (2 * N - i) * (1 + s * h)) /
    ((i : ℝ) ^ 2 * (1 + s) + 2 * i * (2 * N - i) * (1 + s * h) + (2 * N - i) ^ 2)

/-- **Wright–Fisher transition probability with dominance.** The probability of `j` copies of
`B` in the next generation, given `i` copies now:
`C(2N, j) p̃ᵢ ^ j (1 - p̃ᵢ) ^ (2N - j)` with `p̃ᵢ = selectedFreq N s h i`. For `j > 2N` the
binomial coefficient, and hence the value, is `0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Section 2.1. -/
noncomputable def wfTransition (N : ℕ) (s h : ℝ) (i j : ℕ) : ℝ :=
  ((2 * N).choose j : ℝ) * selectedFreq N s h i ^ j * (1 - selectedFreq N s h i) ^ (2 * N - j)

/-- **Wright–Fisher transition probabilities sum to one.** For every `N`, `s`, `h` and `i`,
`∑_{j = 0}^{2N} wfTransition N s h i j = 1` (binomial theorem).

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Section 2.1. -/
theorem sum_wfTransition (N : ℕ) (s h : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (2 * N + 1), wfTransition N s h i j = 1 := by
  have hx : selectedFreq N s h i + (1 - selectedFreq N s h i) = 1 := by ring
  have h1 := add_pow (selectedFreq N s h i) (1 - selectedFreq N s h i) (2 * N)
  rw [hx, one_pow] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wfTransition]
  ring

/-- **A lost allele stays lost.** For every `N`, `s` and `h`, `selectedFreq N s h 0 = 0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Section 2.1. -/
theorem selectedFreq_zero (N : ℕ) (s h : ℝ) : selectedFreq N s h 0 = 0 := by
  simp [selectedFreq]

/-- **A fixed allele stays fixed.** For `N > 0` and `1 + s ≠ 0`, and every `h`,
`selectedFreq N s h (2N) = 1`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Section 2.1. -/
theorem selectedFreq_two_mul {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 1 + s ≠ 0) (h : ℝ) :
    selectedFreq N s h (2 * N) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [selectedFreq, div_eq_one_iff_eq]
  · push_cast
    ring
  · push_cast
    have : ((2 : ℝ) * N) ^ 2 * (1 + s) ≠ 0 := by positivity
    convert this using 1
    ring

/-- **Without selection the post-selection frequency is the current frequency.** For `N > 0`,
every `h` and every `i`, `selectedFreq N 0 h i = i / (2N)`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Section 2.1. -/
theorem selectedFreq_neutral {N : ℕ} (hN : 0 < N) (h : ℝ) (i : ℕ) :
    selectedFreq N 0 h i = i / (2 * N) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hnum : (i : ℝ) ^ 2 * (1 + 0) + i * (2 * N - i) * (1 + 0 * h) = 2 * N * i := by ring
  have hden : (i : ℝ) ^ 2 * (1 + 0) + 2 * i * (2 * N - i) * (1 + 0 * h) + (2 * N - i) ^ 2 =
      (2 * N) ^ 2 := by ring
  rw [selectedFreq, hnum, hden]
  field_simp

/-! ### The sweep diffusion and its scale function -/

/-- **Drift of the sweep diffusion.** `μ(x) = α (h + x (1 - 2h)) x (1 - x)`, the drift of
`dX = μ(X) dt + √(X (1 - X)) dW` with scaled selection coefficient `α` and dominance `h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.1, equation (2.1). -/
noncomputable def sweepDrift (α h x : ℝ) : ℝ :=
  α * (h + x * (1 - 2 * h)) * x * (1 - x)

/-- **The sweep drift is Kimura's dominance drift.** For all `α` and `h`,
`sweepDrift α h = dominanceDrift (α / 2) h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (2.1); M. Kimura, *On the probability of fixation of mutant genes in a population*,
Genetics 47 (1962) 713–719. -/
theorem sweepDrift_eq_dominanceDrift (α h : ℝ) : sweepDrift α h = dominanceDrift (α / 2) h := by
  funext x
  simp only [sweepDrift, dominanceDrift]
  ring

/-- **The sweep diffusion is regular.** For all `α` and `h`, the drift `sweepDrift α h` and
variance `x (1 - x)` satisfy `IsRegularDiffusion`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (2.1). -/
theorem isRegularDiffusion_sweepDrift (α h : ℝ) :
    IsRegularDiffusion (sweepDrift α h) (fun x => x * (1 - x)) := by
  rw [sweepDrift_eq_dominanceDrift]
  exact isRegularDiffusion_dominance _ _

/-- **Scale density of the sweep diffusion.** `S'(y) = exp (-(2 h α y + α (1 - 2h) y²))`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.1). -/
noncomputable def sweepScaleDensity (α h y : ℝ) : ℝ :=
  exp (-(2 * h * α * y + α * (1 - 2 * h) * y ^ 2))

/-- **Scale function of the sweep diffusion.** `S(x) = ∫₀ˣ S'(y) dy` with `S'` the scale
density `sweepScaleDensity α h` (an oriented integral, negative for `x < 0`).

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.1). -/
noncomputable def sweepScale (α h x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, sweepScaleDensity α h y

/-- **The scale density is continuous.** For all `α` and `h`, `sweepScaleDensity α h` is
continuous.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.1). -/
theorem continuous_sweepScaleDensity (α h : ℝ) : Continuous (sweepScaleDensity α h) := by
  unfold sweepScaleDensity
  fun_prop

/-- **The scale function is positive to the right of `0`.** For all `α` and `h` and every
`x > 0`, `0 < sweepScale α h x`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.1). -/
theorem sweepScale_pos (α h : ℝ) {x : ℝ} (hx : 0 < x) : 0 < sweepScale α h x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_sweepScaleDensity α h).intervalIntegrable _ _) (fun _ _ => exp_pos _) hx

/-- **The scale function is monotone.** For all `α` and `h` and `x ≤ y`,
`sweepScale α h x ≤ sweepScale α h y`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.1). -/
theorem sweepScale_mono (α h : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    sweepScale α h x ≤ sweepScale α h y := by
  have hi := fun a b => (continuous_sweepScaleDensity α h).intervalIntegrable (μ := volume) a b
  have hsub := intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x)
  rw [sweepScale, sweepScale, ← sub_nonneg, hsub]
  exact intervalIntegral.integral_nonneg hxy fun _ _ => (exp_pos _).le

private theorem integral_two_mul_sweepDrift_div {α h y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..y, 2 * sweepDrift α h z / (z * (1 - z)) =
      2 * h * α * y + α * (1 - 2 * h) * y ^ 2 := by
  have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 1 := by
    rw [ae_iff]
    simp
  have hcongr : ∫ z in (0 : ℝ)..y, 2 * sweepDrift α h z / (z * (1 - z)) =
      ∫ z in (0 : ℝ)..y, 2 * α * (h + z * (1 - 2 * h)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with z hz hzI
    rw [uIoc_of_le hy.1] at hzI
    have hz0 : z ≠ 0 := hzI.1.ne'
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    simp only [sweepDrift]
    field_simp
  have hd : ∀ z ∈ uIcc (0 : ℝ) y, HasDerivAt
      (fun z : ℝ => 2 * h * α * z + α * (1 - 2 * h) * z ^ 2)
      (2 * α * (h + z * (1 - 2 * h))) z := by
    intro z _
    have h1 := ((hasDerivAt_id' z).const_mul (2 * h * α)).add
      ((hasDerivAt_pow 2 z).const_mul (α * (1 - 2 * h)))
    convert h1 using 1
    push_cast
    ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z : ℝ => 2 * α * (h + z * (1 - 2 * h))).intervalIntegrable _ _)]
  ring

/-- **Closed form of the scale density.** For all `α` and `h` and `y ∈ [0, 1]`, the scale
density `exp (-∫₀^y 2 μ / σ²)` of `GeneralDiffusion` for the drift `sweepDrift α h` and variance
`σ²(x) = x (1 - x)` is `sweepScaleDensity α h y`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.1). -/
theorem scaleDensity_sweepDrift (α h : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    scaleDensity (sweepDrift α h) (fun x => x * (1 - x)) y = sweepScaleDensity α h y := by
  rw [scaleDensity, sweepScaleDensity, integral_two_mul_sweepDrift_div hy]

/-- **Closed form of the scale function.** For all `α` and `h` and `p ∈ [0, 1]`, the scale
function of `GeneralDiffusion` for the drift `sweepDrift α h` and variance `x (1 - x)` is
`sweepScale α h p`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.1). -/
theorem scaleFunction_sweepDrift (α h : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    scaleFunction (sweepDrift α h) (fun x => x * (1 - x)) p = sweepScale α h p := by
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hp.1] at hy
  exact scaleDensity_sweepDrift α h ⟨hy.1, hy.2.trans hp.2⟩

/-- **Fixation probability of the sweep diffusion as a scale ratio.** For all `α` and `h` and
`p ∈ [0, 1]`, the analytic fixation probability `fixationProb` of the drift `sweepDrift α h`
with variance `x (1 - x)` is `S(p) / S(1)` with `S = sweepScale α h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.2). -/
theorem fixationProb_sweepDrift (α h : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    fixationProb (sweepDrift α h) (fun x => x * (1 - x)) p =
      sweepScale α h p / sweepScale α h 1 := by
  rw [fixationProb, scaleFunction_sweepDrift α h hp,
    scaleFunction_sweepDrift α h ⟨zero_le_one, le_rfl⟩]

/-! ### Fixation probabilities for large selection -/

private theorem sweepScale_div_bounds {α h ε c : ℝ} (hε : 0 < ε)
    (hlow : ∀ y ∈ Icc 0 ε, c ≤ sweepScaleDensity α h y)
    (hup : ∀ y ∈ Icc 0 ε, sweepScaleDensity α h y ≤ 1) :
    c ≤ sweepScale α h ε / ε ∧ sweepScale α h ε / ε ≤ 1 := by
  have hi := (continuous_sweepScaleDensity α h).intervalIntegrable (μ := volume) 0 ε
  have h1 : ∫ _ in (0 : ℝ)..ε, c ≤ sweepScale α h ε :=
    intervalIntegral.integral_mono_on hε.le intervalIntegrable_const hi hlow
  have h2 : sweepScale α h ε ≤ ∫ _ in (0 : ℝ)..ε, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hε.le hi intervalIntegrable_const hup
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1 h2
  constructor
  · rw [le_div_iff₀ hε]
    linarith
  · rw [div_le_one hε]
    exact h2

private theorem tendsto_sqrt_atTop' : Tendsto (fun x : ℝ => √x) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun x hx => ?_⟩
  calc b ≤ |b| := le_abs_self b
    _ = √(b ^ 2) := (sqrt_sq_eq_abs b).symm
    _ ≤ √x := sqrt_le_sqrt hx

/-- **Gaussian scale function.** `S^Y(x) = ∫₀ˣ exp (-ξ²) dξ`, written `S^Y` for the diffusion
`dY = Y² dτ + √Y dW` of Definition 6.1.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Remark 6.2. -/
noncomputable def explosionScale (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, exp (-ξ ^ 2)

/-- **Limit of the Gaussian scale function.** `S^Y(x) → √π / 2` as `x → ∞`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Remark 6.2 (the factor `4 / √π = 2 / S^Y(∞)` of (6.5)). -/
theorem tendsto_explosionScale : Tendsto explosionScale atTop (𝓝 (√π / 2)) := by
  have hint : IntegrableOn (fun ξ : ℝ => exp (-ξ ^ 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi 0)
    simpa using this
  have h := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : ∫ ξ in Ioi (0 : ℝ), exp (-ξ ^ 2) = √π / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  rw [hval] at h
  exact h

/-- **Rescaling the recessive scale function.** For `h = 0` and `α > 0`, and every `x`,
`S(x) = S^Y(√α x) / √α`, with `S = sweepScale α 0` and `S^Y = explosionScale`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Lemma 6.3 and Remark 6.2. -/
theorem sweepScale_zero_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    sweepScale α 0 x = explosionScale (√α * x) / √α := by
  have hs : √α ≠ 0 := (sqrt_pos.2 hα).ne'
  have hsq : √α ^ 2 = α := sq_sqrt hα.le
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := x)
    (fun ξ : ℝ => exp (-ξ ^ 2)) hs
  simp only [mul_zero, smul_eq_mul] at hsub
  have hcongr : sweepScale α 0 x = ∫ y in (0 : ℝ)..x, exp (-(√α * y) ^ 2) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [sweepScaleDensity]
    congr 1
    rw [mul_pow, hsq]
    ring
  rw [hcongr, hsub, explosionScale, div_eq_inv_mul]

/-- **Fixation probability of a recessive allele (analytic form).** Let `h = 0` and let
`ε : ℝ → ℝ` satisfy `ε_α > 0` for all large `α` and `ε_α √α → 0` as `α → ∞`. Then the scale
ratio `S(ε_α) / S(1)` of the sweep diffusion, that is `fixationProb` of the drift
`sweepDrift α 0`, is asymptotically equivalent to `2 ε_α √(α / π)`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Proposition 3.1, equation (3.2), with (6.2); M. Kimura, *On the probability of fixation of
mutant genes in a population*, Genetics 47 (1962) 713–719, equation (14). -/
theorem fixationProb_recessive_isEquivalent {ε : ℝ → ℝ} (hpos : ∀ᶠ α in atTop, 0 < ε α)
    (hlim : Tendsto (fun α => ε α * √α) atTop (𝓝 0)) :
    (fun α => fixationProb (sweepDrift α 0) (fun x => x * (1 - x)) (ε α)) ~[atTop]
      fun α => 2 * ε α * √(α / π) := by
  have hsm : ∀ᶠ α in atTop, ε α * √α < 1 := hlim.eventually (gt_mem_nhds one_pos)
  have hgood : ∀ᶠ α in atTop, 1 ≤ α ∧ 0 < ε α ∧ ε α ≤ 1 ∧ ε α * √α < 1 := by
    filter_upwards [eventually_ge_atTop 1, hpos, hsm] with α h1 h2 h3
    refine ⟨h1, h2, ?_, h3⟩
    have : 1 ≤ √α := by rw [one_le_sqrt]; exact h1
    nlinarith
  -- `S(ε) / ε → 1`
  have hA : Tendsto (fun α => sweepScale α 0 (ε α) / ε α) atTop (𝓝 1) := by
    have hlow : Tendsto (fun α => exp (-(ε α * √α) ^ 2)) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp ((hlim.pow 2).neg)
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hgood] with α ⟨h1, h2, _, _⟩
      refine (sweepScale_div_bounds h2 (fun y hy => ?_) (fun y _ => ?_)).1
      · simp only [sweepScaleDensity]
        apply exp_le_exp.2
        have hsq : √α ^ 2 = α := sq_sqrt (by linarith)
        have : α * y ^ 2 ≤ α * ε α ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact pow_le_pow_left₀ hy.1 hy.2 2
        nlinarith [hsq]
      · simp only [sweepScaleDensity]
        rw [exp_le_one_iff]
        have : 0 ≤ α * y ^ 2 := by positivity
        linarith
    · filter_upwards [hgood] with α ⟨h1, h2, _, _⟩
      refine (sweepScale_div_bounds (c := 0) h2 (fun y _ => (exp_pos _).le) (fun y _ => ?_)).2
      simp only [sweepScaleDensity]
      rw [exp_le_one_iff]
      have : 0 ≤ α * y ^ 2 := by positivity
      linarith
  -- `√α S(1) → √π / 2`
  have hB : Tendsto (fun α => √α * sweepScale α 0 1) atTop (𝓝 (√π / 2)) := by
    refine (tendsto_explosionScale.comp tendsto_sqrt_atTop').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    have hs : √α ≠ 0 := (sqrt_pos.2 hα).ne'
    simp only [Function.comp_apply, sweepScale_zero_eq hα, mul_one]
    field_simp
  have hpi : √π / 2 ≠ 0 := by positivity
  refine isEquivalent_of_tendsto_one ?_
  have hlimit := hA.mul ((tendsto_const_nhds (x := √π / 2)).div hB hpi)
  rw [div_self hpi, mul_one] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [hgood] with α ⟨h1, h2, h3, _⟩
  have hα : 0 < α := by linarith
  have hS1 : 0 < sweepScale α 0 1 := sweepScale_pos α 0 one_pos
  have hsa : 0 < √α := sqrt_pos.2 hα
  have hsp : 0 < √π := sqrt_pos.2 pi_pos
  simp only [Pi.div_apply]
  rw [fixationProb_sweepDrift α 0 ⟨h2.le, h3⟩, sqrt_div hα.le]
  field_simp

private theorem tendsto_mul_sweepScale_one {h : ℝ} (hh0 : 0 < h) :
    Tendsto (fun α => α * sweepScale α h 1) atTop (𝓝 (1 / (2 * h))) := by
  set m := min (2 * h) 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  have hm1 : m ≤ 2 * h := min_le_left _ _
  have hm2 : m ≤ 1 := min_le_right _ _
  set g : ℝ → ℝ → ℝ := fun α u => exp (-(2 * h * u + (1 - 2 * h) * u ^ 2 / α)) with hg
  set F : ℝ → ℝ → ℝ := fun α u => (Ioc 0 α).indicator (g α) u with hF
  have hEq : ∀ α, 0 < α → α * sweepScale α h 1 = ∫ u, F α u := by
    intro α hα
    have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (g α) hα.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hcongr : sweepScale α h 1 = ∫ y in (0 : ℝ)..1, g α (α * y) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [sweepScaleDensity, hg]
      congr 1
      field_simp
    rw [hcongr, hsub, hF, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hα.le]
    field_simp
  have hlim : Tendsto (fun α => ∫ u, F α u) atTop
      (𝓝 (∫ u, (Ioi 0).indicator (fun u => exp (-(2 * h * u))) u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Ioi 0).indicator fun u => exp (-(m * u))) ?_ ?_ ?_ ?_
    · filter_upwards with α
      exact ((by fun_prop : Continuous (g α)).aestronglyMeasurable).indicator measurableSet_Ioc
    · filter_upwards [eventually_gt_atTop 0] with α hα
      refine ae_of_all _ fun u => ?_
      by_cases hu : u ∈ Ioc 0 α
      · have hu' : u ∈ Ioi (0 : ℝ) := hu.1
        simp only [hF, indicator_of_mem hu, indicator_of_mem hu', hg, Real.norm_eq_abs,
          abs_of_pos (exp_pos _)]
        apply exp_le_exp.2
        have hy0 : 0 ≤ u / α := div_nonneg hu.1.le hα.le
        have hy1 : u / α ≤ 1 := (div_le_one hα).2 hu.2
        have hrw : 2 * h * u + (1 - 2 * h) * u ^ 2 / α = u * (2 * h * (1 - u / α) + u / α) := by
          field_simp
          ring
        rw [hrw]
        have : m ≤ 2 * h * (1 - u / α) + u / α := by nlinarith
        nlinarith [hu.1]
      · simp only [hF, indicator_of_notMem hu, norm_zero]
        exact indicator_nonneg (fun _ _ => (exp_pos _).le) u
    · exact (integrableOn_exp_mul_Ioi (a := -m) (by linarith) 0).integrable_indicator
        measurableSet_Ioi |>.congr (ae_of_all _ fun u => by simp [neg_mul])
    · refine ae_of_all _ fun u => ?_
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hu]
        have hev : ∀ᶠ α in atTop, g α u = F α u := by
          filter_upwards [eventually_ge_atTop u] with α hα
          simp only [hF]
          rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) α from ⟨hu, hα⟩)]
        refine Tendsto.congr' hev ?_
        have h0 : Tendsto (fun α : ℝ => (1 - 2 * h) * u ^ 2 / α) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have := (Real.continuous_exp.tendsto _).comp
          ((tendsto_const_nhds (x := 2 * h * u)).add h0).neg
        simpa [hg, Function.comp_def] using this
      · rw [indicator_of_notMem hu]
        have hu' : ∀ α, u ∉ Ioc 0 α := fun α hα => hu hα.1
        simp only [hF, indicator_of_notMem (hu' _)]
        exact tendsto_const_nhds
  have hval : ∫ u, (Ioi 0).indicator (fun u => exp (-(2 * h * u))) u = 1 / (2 * h) := by
    rw [integral_indicator measurableSet_Ioi]
    have := integral_exp_mul_Ioi (a := -(2 * h)) (by linarith) 0
    simp only [mul_zero, exp_zero] at this
    have hfun : (fun u : ℝ => exp (-(2 * h * u))) = fun u => exp (-(2 * h) * u) := by
      funext u
      ring_nf
    rw [hfun, this]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  exact (hEq α hα).symm

/-- **Fixation probability of a partly or fully dominant allele (analytic form).** Let
`0 < h ≤ 1` and let `ε : ℝ → ℝ` satisfy `ε_α > 0` for all large `α` and `ε_α α → 0` as
`α → ∞`. Then the scale ratio `S(ε_α) / S(1)` of the sweep diffusion, that is `fixationProb` of
the drift `sweepDrift α h`, is asymptotically equivalent to `2 h α ε_α`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Proposition 4.1, equation (4.1), with (6.2). -/
theorem fixationProb_isEquivalent {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {ε : ℝ → ℝ}
    (hpos : ∀ᶠ α in atTop, 0 < ε α) (hlim : Tendsto (fun α => ε α * α) atTop (𝓝 0)) :
    (fun α => fixationProb (sweepDrift α h) (fun x => x * (1 - x)) (ε α)) ~[atTop]
      fun α => 2 * h * α * ε α := by
  have hsm : ∀ᶠ α in atTop, ε α * α < 1 := hlim.eventually (gt_mem_nhds one_pos)
  have hgood : ∀ᶠ α in atTop, 1 ≤ α ∧ 0 < ε α ∧ ε α ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, hpos, hsm] with α h1 h2 h3
    exact ⟨h1, h2, by nlinarith⟩
  have hdens : ∀ α y, 0 ≤ α → y ∈ Icc (0 : ℝ) 1 →
      0 ≤ 2 * h * α * y + α * (1 - 2 * h) * y ^ 2 ∧
        2 * h * α * y + α * (1 - 2 * h) * y ^ 2 ≤ 2 * α * y := by
    intro α y hα hy
    have hrw : 2 * h * α * y + α * (1 - 2 * h) * y ^ 2 = α * y * (2 * h * (1 - y) + y) := by ring
    have hk0 : 0 ≤ 2 * h * (1 - y) + y := by nlinarith [hy.1, hy.2]
    have hk1 : 2 * h * (1 - y) + y ≤ 2 := by nlinarith [hy.1, hy.2]
    have hay : 0 ≤ α * y := mul_nonneg hα hy.1
    rw [hrw]
    exact ⟨mul_nonneg hay hk0, by nlinarith⟩
  have hA : Tendsto (fun α => sweepScale α h (ε α) / ε α) atTop (𝓝 1) := by
    have hlow : Tendsto (fun α => exp (-(2 * (ε α * α)))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp ((hlim.const_mul 2).neg)
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hgood] with α ⟨h1, h2, h3⟩
      refine (sweepScale_div_bounds h2 (fun y hy => ?_) (fun y hy => ?_)).1
      · simp only [sweepScaleDensity]
        apply exp_le_exp.2
        have := (hdens α y (by linarith) ⟨hy.1, hy.2.trans h3⟩).2
        nlinarith [hy.2]
      · simp only [sweepScaleDensity]
        rw [exp_le_one_iff]
        have := (hdens α y (by linarith) ⟨hy.1, hy.2.trans h3⟩).1
        linarith
    · filter_upwards [hgood] with α ⟨h1, h2, h3⟩
      refine (sweepScale_div_bounds (c := 0) h2 (fun y _ => (exp_pos _).le) (fun y hy => ?_)).2
      simp only [sweepScaleDensity]
      rw [exp_le_one_iff]
      have := (hdens α y (by linarith) ⟨hy.1, hy.2.trans h3⟩).1
      linarith
  have hB := tendsto_mul_sweepScale_one hh0
  have hc : 2 * h * (1 / (2 * h)) ≠ 0 := by field_simp; norm_num
  refine isEquivalent_of_tendsto_one ?_
  have hlimit := hA.div (hB.const_mul (2 * h)) hc
  rw [show (1 : ℝ) / (2 * h * (1 / (2 * h))) = 1 by field_simp] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [hgood] with α ⟨h1, h2, h3⟩
  have hα : 0 < α := by linarith
  have hS1 : 0 < sweepScale α h 1 := sweepScale_pos α h one_pos
  simp only [Pi.div_apply]
  rw [fixationProb_sweepDrift α h ⟨h2.le, h3⟩]
  field_simp

/-! ### The Green function of the conditioned diffusion -/

/-- **Green function of the sweep diffusion conditioned to fix.** With `S = sweepScale α h`,
`S' = sweepScaleDensity α h` and `σ²(ξ) = ξ (1 - ξ)`, for `x ≤ ξ`

`G*(x, ξ) = 2 (S(1) - S(ξ)) S(ξ) / (S(1) σ²(ξ) S'(ξ))`,

and for `x > ξ`

`G*(x, ξ) = 2 (S(1) - S(x)) S(ξ)² / (S(1) σ²(ξ) S'(ξ) S(x))`.

A zero denominator gives the value `0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.3). -/
noncomputable def sweepGreen (α h x ξ : ℝ) : ℝ :=
  if x ≤ ξ then
    2 * (sweepScale α h 1 - sweepScale α h ξ) * sweepScale α h ξ /
      (sweepScale α h 1 * (ξ * (1 - ξ)) * sweepScaleDensity α h ξ)
  else
    2 * (sweepScale α h 1 - sweepScale α h x) * sweepScale α h ξ ^ 2 /
      (sweepScale α h 1 * (ξ * (1 - ξ)) * sweepScaleDensity α h ξ * sweepScale α h x)

/-- **Mean-time Green integral of the conditioned diffusion.** `∫₀¹ G*(0, ξ) dξ` with
`G* = sweepGreen α h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.4). -/
noncomputable def sweepMeanTime (α h : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, sweepGreen α h 0 ξ

/-- **Variance Green integral of the conditioned diffusion.**
`2 ∫₀¹ ∫₀^ξ G*(0, ξ) G*(ξ, η) dη dξ` with `G* = sweepGreen α h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.4). -/
noncomputable def sweepTimeVariance (α h : ℝ) : ℝ :=
  2 * ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..ξ, sweepGreen α h 0 ξ * sweepGreen α h ξ η

/-- **The Green function is Kimura's conditioned sojourn density.** For all `α` and `h`, every
`x ∈ (0, 1]` and every `ξ ∈ (0, 1)`, `sweepGreen α h x ξ` equals the density
`G(x, ξ) u(ξ) / u(x)` (`conditionalGreen`) of the drift `sweepDrift α h` with variance
`x (1 - x)`, where `G` is the Dirichlet Green function and `u` the fixation probability.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.3); W. J. Ewens, *Mathematical Population Genetics I*, 2nd ed., Springer (2004),
Chapter 4. -/
theorem sweepGreen_eq_conditionalGreen (α h : ℝ) {x ξ : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    sweepGreen α h x ξ = conditionalGreen (sweepDrift α h) (fun x => x * (1 - x)) x ξ := by
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hξI : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hSx : 0 < sweepScale α h x := sweepScale_pos α h hx.1
  have hSξ : 0 < sweepScale α h ξ := sweepScale_pos α h hξ.1
  have hS1 : 0 < sweepScale α h 1 := sweepScale_pos α h one_pos
  have hd : 0 < sweepScaleDensity α h ξ := exp_pos _
  have hσ : 0 < ξ * (1 - ξ) := mul_pos hξ.1 (sub_pos.2 hξ.2)
  simp only [conditionalGreen, greenFunction, fixationProb, scaleDensity_sweepDrift α h hξI]
  rcases le_or_gt x ξ with hxξ | hxξ
  · rw [min_eq_left hxξ, max_eq_right hxξ, scaleFunction_sweepDrift α h hxI,
      scaleFunction_sweepDrift α h hξI, scaleFunction_sweepDrift α h h1I]
    simp only [sweepGreen, hxξ, ↓reduceIte]
    field_simp
  · rw [min_eq_right hxξ.le, max_eq_left hxξ.le, scaleFunction_sweepDrift α h hxI,
      scaleFunction_sweepDrift α h hξI, scaleFunction_sweepDrift α h h1I]
    simp only [sweepGreen, not_le.2 hxξ, ↓reduceIte]
    field_simp

/-- **The Green function is nonnegative.** For all `α` and `h` and all `x, ξ ∈ [0, 1]`,
`0 ≤ sweepGreen α h x ξ`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.3). -/
theorem sweepGreen_nonneg (α h : ℝ) {x ξ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) : 0 ≤ sweepGreen α h x ξ := by
  have h0 : sweepScale α h 0 = 0 := intervalIntegral.integral_same
  have hS1ξ : 0 ≤ sweepScale α h 1 - sweepScale α h ξ := sub_nonneg.2 (sweepScale_mono α h hξ.2)
  have hS1x : 0 ≤ sweepScale α h 1 - sweepScale α h x := sub_nonneg.2 (sweepScale_mono α h hx.2)
  have hSξ : 0 ≤ sweepScale α h ξ := h0 ▸ sweepScale_mono α h hξ.1
  have hSx : 0 ≤ sweepScale α h x := h0 ▸ sweepScale_mono α h hx.1
  have hS1 : 0 ≤ sweepScale α h 1 := (sweepScale_pos α h one_pos).le
  have hσ : 0 ≤ ξ * (1 - ξ) := mul_nonneg hξ.1 (sub_nonneg.2 hξ.2)
  have hd : 0 ≤ sweepScaleDensity α h ξ := (exp_pos _).le
  unfold sweepGreen
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hS1ξ) hSξ)
      (mul_nonneg (mul_nonneg hS1 hσ) hd)
  · exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hS1x) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hS1 hσ) hd) hSx)

/-- **The Green-integral mean and variance are nonnegative.** For all `α` and `h`,
`0 ≤ sweepMeanTime α h` and `0 ≤ sweepTimeVariance α h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equations (6.3) and (6.4). -/
theorem sweepMeanTime_nonneg_and_sweepTimeVariance_nonneg (α h : ℝ) :
    0 ≤ sweepMeanTime α h ∧ 0 ≤ sweepTimeVariance α h := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun ξ hξ => sweepGreen_nonneg α h h0 hξ,
    mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun ξ hξ => ?_)⟩
  exact intervalIntegral.integral_nonneg hξ.1 fun η hη =>
    mul_nonneg (sweepGreen_nonneg α h h0 hξ) (sweepGreen_nonneg α h hξ ⟨hη.1, hη.2.trans hξ.2⟩)

/-! ### The conditioned diffusion and the martingale problem -/

/-- **Drift of the sweep diffusion conditioned to fix.** For `x ≠ 0`,
`μ*(x) = μ(x) + x (1 - x) S'(x) / S(x)` with `μ = sweepDrift α h`, `S = sweepScale α h` and
`S' = sweepScaleDensity α h`, the formula `μ + σ² u' / u` of a Doob transform with
`σ²(x) = x (1 - x)` and `u = S`. At `x = 0` the value is `1`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.1 and equation (6.2); S. Karlin and H. M. Taylor, *A Second Course in Stochastic
Processes*, Academic Press (1981), Chapter 15. -/
noncomputable def conditionedSweepDrift (α h x : ℝ) : ℝ :=
  if x = 0 then 1
  else sweepDrift α h x + x * (1 - x) * sweepScaleDensity α h x / sweepScale α h x

/-- **The conditioned drift at the boundaries.** For all `α` and `h`, the conditioned drift
`conditionedSweepDrift α h` tends to `1` as `x → 0⁺`, and its value at `x = 1` is `0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.1 and equation (6.2). -/
theorem tendsto_conditionedSweepDrift_zero (α h : ℝ) :
    Tendsto (conditionedSweepDrift α h) (𝓝[>] 0) (𝓝 1) ∧ conditionedSweepDrift α h 1 = 0 := by
  refine ⟨?_, by simp [conditionedSweepDrift, sweepDrift]⟩
  have hS : HasDerivAt (sweepScale α h) (sweepScaleDensity α h 0) 0 :=
    ((continuous_sweepScaleDensity α h).integral_hasStrictDerivAt 0 0).hasDerivAt
  have hd0 : sweepScaleDensity α h 0 = 1 := by simp [sweepScaleDensity]
  have hS0 : sweepScale α h 0 = 0 := intervalIntegral.integral_same
  have hslope := hasDerivAt_iff_tendsto_slope.1 hS
  rw [hd0] at hslope
  have hq : Tendsto (fun x => sweepScale α h x / x) (𝓝[>] 0) (𝓝 1) := by
    refine (hslope.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).congr' ?_
    filter_upwards with x
    simp [slope_def_field, hS0]
  have hb : Tendsto (sweepDrift α h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (sweepDrift α h) := by unfold sweepDrift; fun_prop
    simpa [sweepDrift] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun x => (1 - x) * sweepScaleDensity α h x) (𝓝[>] 0) (𝓝 1) := by
    have hc' := continuous_sweepScaleDensity α h
    have hc'' : Continuous (fun x => (1 - x) * sweepScaleDensity α h x) := by fun_prop
    simpa [hd0] using (hc''.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := hb.add (hc.div hq one_ne_zero)
  rw [zero_add, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hSx : sweepScale α h x ≠ 0 := (sweepScale_pos α h hx).ne'
  simp only [conditionedSweepDrift, hx0, ↓reduceIte, Pi.div_apply]
  field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Martingale problem for a Wright–Fisher diffusion with drift `b`.** `X` takes values in
`[0, 1]`, has continuous paths and is adapted to `ℱ`, and for every `C²` function `f` the
process `f (X t) - f (X 0) - ∫₀ᵗ (L f) (X s) ds` is an `ℱ`-martingale under `μ`, where
`L f = x (1 - x) / 2 · f'' + b · f'` is `diffusionGenerator b (fun x => x * (1 - x)) f`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.1; S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and
Convergence*, Wiley (1986), Chapters 4 and 10. -/
def IsWrightFisherDriftSolution (b : ℝ → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ω, X t ω ∈ Icc (0 : ℝ) 1) ∧ (∀ ω, Continuous fun t => X t ω) ∧ StronglyAdapted ℱ X ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
      Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          diffusionGenerator b (fun x => x * (1 - x)) f (X (Real.toNNReal s) ω)) ℱ μ

/-- **Fixation time.** `T(ω) = inf {t | X t ω = 1}`, the first time the path is at `1`; the
infimum of the empty set is `0` in `ℝ≥0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equations (2.2) and (2.3). -/
noncomputable def fixationTime (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0 :=
  sInf {t | X t ω = 1}

private theorem sweepDrift_half (α : ℝ) :
    sweepDrift α (1 / 2) = fun x => α / 2 * x * (1 - x) := by
  funext x
  simp only [sweepDrift]
  ring

/-- **The co-dominant sweep is the genic Wright–Fisher diffusion.** For every `α`, a process
solves the martingale problem for the drift `sweepDrift α (1 / 2)` if and only if it solves the
Wright–Fisher martingale problem `IsWrightFisherSolution` with genic selection `α / 2`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (2.1); S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and
Convergence*, Wiley (1986), Chapter 10. -/
theorem isWrightFisherDriftSolution_half_iff {α : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} :
    IsWrightFisherDriftSolution (sweepDrift α (1 / 2)) ℱ μ X ↔
      IsWrightFisherSolution (α / 2) ℱ μ X := by
  simp only [IsWrightFisherDriftSolution, IsWrightFisherSolution, sweepDrift_half,
    diffusionGenerator_wrightFisher]

/-- **Fixation probability of a co-dominant sweep.** For every `α` and `x`, every probability
measure `μ`, filtration `ℱ` and process `X` solving the martingale problem for the drift
`sweepDrift α (1 / 2)` with `X 0 = x` almost surely, the probability that `X` is eventually
at `1` is the scale ratio `fixationProb (sweepDrift α (1 / 2)) (fun x => x * (1 - x)) x`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.2) at `h = 1 / 2`; M. Kimura, *On the probability of fixation of mutant genes in a
population*, Genetics 47 (1962) 713–719. -/
theorem measureReal_fixation_sweepDrift_half {α x : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsWrightFisherDriftSolution (sweepDrift α (1 / 2)) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = x) :
    μ.real {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X t ω = 1} =
      fixationProb (sweepDrift α (1 / 2)) (fun x => x * (1 - x)) x := by
  have hx : x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ω, hω⟩ := hX0.exists
    exact hω ▸ hX.1 0 ω
  rw [measureReal_fixation (isWrightFisherDriftSolution_half_iff.1 hX) hX0, sweepDrift_half,
    fixationProb_wrightFisher _ hx]

/-! ### A single lineage in the structured coalescent -/

/-- **Rates of the structured coalescent.** From `k = (k^b, k^w)` lineages in the beneficial
and the wild-type background, at beneficial-allele frequency `x` and recombination rate `ρ`,
the rate to `k'` is

* `C(k^b, 2) / x` for `k' = (k^b - 1, k^w)`;
* `C(k^w, 2) / (1 - x)` for `k' = (k^b, k^w - 1)`;
* `k^b ρ (1 - x)` for `k' = (k^b - 1, k^w + 1)`;
* `k^w ρ x` for `k' = (k^b + 1, k^w - 1)`;

and `0` for every other `k'`. A zero denominator gives the value `0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.3. -/
noncomputable def coalescentRate (ρ x : ℝ) (k k' : ℕ × ℕ) : ℝ :=
  if k'.1 + 1 = k.1 ∧ k'.2 = k.2 then (k.1.choose 2 : ℝ) / x
  else if k'.1 = k.1 ∧ k'.2 + 1 = k.2 then (k.2.choose 2 : ℝ) / (1 - x)
  else if k'.1 + 1 = k.1 ∧ k'.2 = k.2 + 1 then k.1 * ρ * (1 - x)
  else if k'.1 = k.1 + 1 ∧ k'.2 + 1 = k.2 then k.2 * ρ * x
  else 0

/-- **Recombination rates of a single lineage.** For all `ρ` and `x`, a single lineage leaves
the beneficial background at rate `ρ (1 - x)` and returns to it at rate `ρ x`:
`coalescentRate ρ x (1, 0) (0, 1) = ρ (1 - x)` and `coalescentRate ρ x (0, 1) (1, 0) = ρ x`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.3, transitions 3 and 4. -/
theorem coalescentRate_single (ρ x : ℝ) :
    coalescentRate ρ x (1, 0) (0, 1) = ρ * (1 - x) ∧
      coalescentRate ρ x (0, 1) (1, 0) = ρ * x := by
  constructor <;> simp [coalescentRate]

/-- **Single-lineage beneficial-background function.** For a frequency path `x`, a time `T`
and a recombination rate `ρ`, at backward time `β`

`p(β) = e^{-ρβ} (1 + ρ ∫₀^β e^{ρr} x(T - r) dr)`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.3 and Theorem 2, equation (3.6). -/
noncomputable def lineageBeneficialProb (ρ T : ℝ) (x : ℝ → ℝ) (β : ℝ) : ℝ :=
  exp (-(ρ * β)) * (1 + ρ * ∫ r in (0 : ℝ)..β, exp (ρ * r) * x (T - r))

/-- **The single-lineage probability solves the forward equation.** For all `ρ` and `T` and
every continuous path `x`, `p = lineageBeneficialProb ρ T x` has `p(0) = 1` and, at every `β`,
`p'(β) = -q₃ p(β) + q₄ (1 - p(β))`, where `q₃ = coalescentRate ρ (x (T - β)) (1, 0) (0, 1)` and
`q₄ = coalescentRate ρ (x (T - β)) (0, 1) (1, 0)` are the rates of transitions 3 and 4 at
frequency `x(T - β)`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 2.3. -/
theorem hasDerivAt_lineageBeneficialProb (ρ T : ℝ) {x : ℝ → ℝ} (hx : Continuous x) :
    lineageBeneficialProb ρ T x 0 = 1 ∧ ∀ β : ℝ, HasDerivAt (lineageBeneficialProb ρ T x)
      (-coalescentRate ρ (x (T - β)) (1, 0) (0, 1) * lineageBeneficialProb ρ T x β +
        coalescentRate ρ (x (T - β)) (0, 1) (1, 0) * (1 - lineageBeneficialProb ρ T x β)) β := by
  refine ⟨by simp [lineageBeneficialProb], fun β => ?_⟩
  have hc : Continuous fun r => exp (ρ * r) * x (T - r) := by fun_prop
  have hI := (hc.integral_hasStrictDerivAt 0 β).hasDerivAt
  have hE : HasDerivAt (fun β => exp (-(ρ * β))) (exp (-(ρ * β)) * -(ρ * 1)) β :=
    ((hasDerivAt_id' β).const_mul ρ).neg.exp
  have hP := hE.mul ((hI.const_mul ρ).const_add 1)
  rw [(coalescentRate_single ρ _).1, (coalescentRate_single ρ _).2]
  refine HasDerivAt.congr_deriv (f := lineageBeneficialProb ρ T x) hP ?_
  have hk : exp (-(ρ * β)) * exp (ρ * β) = 1 := by rw [← exp_add]; simp
  simp only [lineageBeneficialProb]
  linear_combination (ρ * x (T - β)) * hk

/-! ### The diffusion conditioned to explode and Catalan's constant -/

/-- **Green function of the diffusion conditioned to explode.** With `S^Y = explosionScale`,
for `x ≤ ξ`

`G^{Y,*}(x, ξ) = (4 / √π) (∫_ξ^∞ e^{-η²} dη) S^Y(ξ) / (ξ e^{-ξ²})`,

and for `x > ξ`

`G^{Y,*}(x, ξ) = (4 / √π) (∫_x^∞ e^{-η²} dη) S^Y(ξ)² / (ξ e^{-ξ²} S^Y(x))`.

A zero denominator gives the value `0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Remark 6.2, equation (6.5). -/
noncomputable def explosionGreen (x ξ : ℝ) : ℝ :=
  if x ≤ ξ then
    4 / √π * ((∫ η in Ioi ξ, exp (-η ^ 2)) * explosionScale ξ) / (ξ * exp (-ξ ^ 2))
  else
    4 / √π * ((∫ η in Ioi x, exp (-η ^ 2)) * explosionScale ξ ^ 2) /
      (ξ * exp (-ξ ^ 2) * explosionScale x)

/-- **Explosion-time Green integral.** `∫₀^∞ G^{Y,*}(0, ξ) dξ` with
`G^{Y,*} = explosionGreen` (the Bochner integral over `(0, ∞)`, `0` if not integrable).

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
proof of Lemma 6.3, equation (6.10). -/
noncomputable def meanExplosionTime : ℝ :=
  ∫ ξ in Ioi 0, explosionGreen 0 ξ

/-- **Drift of the diffusion conditioned to explode.** For `y ≠ 0`,
`y² + y e^{-y²} / S^Y(y)` with `S^Y = explosionScale`, the formula `y² + σ² u' / u` of a
Doob transform with `σ²(y) = y` and `u = S^Y`. At `y = 0` the value is `1`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 6.1 and Remark 6.2. -/
noncomputable def explosionDrift (y : ℝ) : ℝ :=
  if y = 0 then 1 else y ^ 2 + y * exp (-y ^ 2) / explosionScale y

/-- **Test functions on `[0, ∞]`.** `f̃(y) = f(y)` for finite `y` and `f̃(∞) = 0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 6.1 (the trap `Y = ∞`). -/
noncomputable def extendTest (f : ℝ → ℝ) (y : ℝ≥0∞) : ℝ :=
  if y = ⊤ then 0 else f y.toReal

/-- **Martingale problem for the diffusion conditioned to explode.** `Y` takes values in
`[0, ∞]`, has continuous paths, is adapted to `ℱ`, stays at `∞` once there, and for every
compactly supported `C²` function `f` the process `f̃ (Y t) - f̃ (Y 0) - ∫₀ᵗ (L f)~ (Y s) ds`
is an `ℱ`-martingale under `μ`, where `L f = y / 2 · f'' + explosionDrift · f'` is
`diffusionGenerator explosionDrift (fun y => y) f` and `~` is `extendTest`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 6.1 and Remark 6.2; S. N. Ethier and T. G. Kurtz, *Markov Processes:
Characterization and Convergence*, Wiley (1986), Chapter 4. -/
def IsExplodingSolution (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (Y : ℝ≥0 → Ω → ℝ≥0∞) :
    Prop :=
  (∀ ω, Continuous fun t => Y t ω) ∧ StronglyAdapted ℱ Y ∧
    (∀ ω s t, s ≤ t → Y s ω = ⊤ → Y t ω = ⊤) ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t ω => extendTest f (Y t ω) - extendTest f (Y 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          extendTest (diffusionGenerator explosionDrift (fun y => y) f)
            (Y (Real.toNNReal s) ω)) ℱ μ

/-- **Explosion time.** `T_Y(ω) = inf {t | Y t ω = ∞}`; the infimum of the empty set is `0`
in `ℝ≥0`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Definition 6.1. -/
noncomputable def explosionTime (Y : ℝ≥0 → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0 :=
  sInf {t | Y t ω = ⊤}

/-- **Catalan's constant.** `c_cat = ∑_{k ≥ 0} (-1)^k / (2k + 1)²` (`tsum`, `0` if the series
were not summable).

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 1 and Lemma 6.3. -/
noncomputable def catalanConstant : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2

/-- **The Catalan series converges absolutely.** The series
`∑_{k ≥ 0} (-1)^k / (2k + 1)²` is summable.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 1. -/
theorem summable_catalan : Summable fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1) ^ 2 := by
  have hs : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine Summable.of_norm_bounded hs fun k => ?_
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * k + 1)]
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **Bounds on Catalan's constant.** `8 / 9 ≤ c_cat ≤ 1`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 1 (`c_cat ≈ 0.916`). -/
theorem catalanConstant_mem_Icc : catalanConstant ∈ Icc (8 / 9 : ℝ) 1 := by
  set f : ℕ → ℝ := fun k => 1 / (2 * (k : ℝ) + 1) ^ 2 with hf
  have hfa : Antitone f := by
    intro a b hab
    simp only [hf]
    apply one_div_le_one_div_of_le (by positivity)
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  have hl : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1) ^ i * f i) atTop
      (𝓝 catalanConstant) := by
    refine summable_catalan.hasSum.tendsto_sum_nat.congr fun n => Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    ring
  have h1 := hfa.alternating_series_le_tendsto hl 1
  have h2 := hfa.tendsto_le_alternating_series hl 0
  simp only [hf, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
