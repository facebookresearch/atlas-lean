/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisher
public import MathlibExt.Probability.Causality.MissingData.GaussianSelection
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Selection limits and phenotypic drift

Formal target statements for two theorems of quantitative genetics:

1. **Robertson's selection limit theorem (1960):** for an additive trait under truncation
   selection of intensity $i$ in a population of effective size $N_e$, the expected total
   response until fixation, computed from Kimura's fixation probabilities, is
   $R_\infty = 2 N_e R_1 + o(i)$ as $i \to 0$, where $R_1 = i h^2 \sigma_P$ is the response in the
   first generation; and when $N_e$ is proportional to the selected fraction, $2 N_e R_1$ is
   largest when half of the population is selected.
2. **Lande's phenotypic drift and peak-shift theorem (1976, 1985):** for the mean phenotype
   diffusion $d\bar z = G (\ln \bar W)'(\bar z)\,dt + \sqrt{G / N_e}\,dB$, the stationary density
   is proportional to $\bar W^{2 N_e}$, and the expected time to drift from an adaptive peak
   across a fitness valley grows at Lande's exponential rate
   $(\bar W_{\mathrm{peak}} / \bar W_{\mathrm{valley}})^{2 N_e}$ as $N_e \to \infty$, with
   exact Laplace-method prefactor
   $\frac{2\pi}{G \sqrt{|(\ln \bar W)''_{\mathrm{peak}}|\,(\ln \bar W)''_{\mathrm{valley}}}}$.

As in `Domains.Biology.PopulationGenetics.Diffusion.WrightFisher`, the diffusion of the second
statement enters through its Kolmogorov equations: the stationary density through the stationary
Fokker–Planck equation, and the expected passage time through the backward boundary-value
problem `L T = -1` that characterizes it. The stochastic differential equation itself is not
formalized here.

Sources:
- A. Robertson, *A theory of limits in artificial selection*, Proc. R. Soc. Lond. B 153 (1960),
  234–249.
- D. S. Falconer and T. F. C. Mackay, *Introduction to Quantitative Genetics*, 4th ed., Longman,
  Harlow, 1996, Chapter 12.
- R. Lande, *Natural selection and random genetic drift in phenotypic evolution*, Evolution 30
  (1976), 314–334.
- R. Lande, *Expected time for random genetic drift of a population between stable phenotypic
  states*, Proc. Natl. Acad. Sci. USA 82 (1985), 7641–7645.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open MathlibExt.Biology.PopulationGenetics.Diffusion (kimuraFixation)
open MathlibExt.Probability.Causality.MissingData (inverseMillsRatio)

namespace WantedExt.Biology.SelectionLimitsPhenotypicDriftWanted

/-! ## Robertson's selection limit theorem -/

/-- Robertson's expected total response to selection until fixation at every locus,
`R_∞ = ∑_k 2 a_k (u_k - p_k)`, for unlinked additive biallelic loci `k` where the favoured allele
has initial frequency `p_k` and effect `a_k` (half the difference between the two homozygotes).
Under truncation selection of intensity `i` on a trait with phenotypic standard deviation `σP`,
the allele has selective advantage `s_k = i a_k / σP`, and `u_k` is Kimura's fixation probability
`kimuraFixation (2 N s_k) p_k` (which equals `(1 - e^{-4 N s_k p_k}) / (1 - e^{-4 N s_k})` for
`s_k ≠ 0` and `p_k` at `s_k = 0`) in a population of effective size `N` (Robertson 1960). -/
noncomputable def selectionLimit {ι : Type*} [Fintype ι] (N σP i : ℝ) (a p : ι → ℝ) : ℝ :=
  ∑ k, 2 * a k * (kimuraFixation (2 * N * (i * a k / σP)) (p k) - p k)

/-- The expected response in the first generation, by the breeder's equation `R₁ = i h² σP`,
with heritability `h² = V_A / σP²` and additive genetic variance
`V_A = ∑_k 2 p_k (1 - p_k) a_k²` (Falconer and Mackay 1996). -/
noncomputable def firstGenerationResponse {ι : Type*} [Fintype ι] (σP i : ℝ) (a p : ι → ℝ) :
    ℝ :=
  i * ((∑ k, 2 * p k * (1 - p k) * a k ^ 2) / σP ^ 2) * σP

/-- **Robertson's selection limit theorem** (Robertson 1960, Proc. R. Soc. Lond. B 153, 234–249;
Falconer and Mackay 1996, Chapter 12). Consider finitely many unlinked additive loci `k` with
effects `a k`, not all zero, initial frequencies `p k ∈ (0, 1)`, phenotypic standard deviation
`σP > 0` and effective population size `N > 0` (`_hN` is retained from Robertson's biological
setting; the first-order asymptotic itself holds algebraically for all real `N`). Then:

1. (Limit is `2 N` times the first response) As the selection intensity `i` tends to `0`, the
   total response `selectionLimit N σP i a p` equals `2 * N * firstGenerationResponse σP i a p`
   up to `o(i)`.
2. (Optimal selected proportion) Truncation at the mean selects the standard normal upper-tail
   proportion `cdf (gaussianReal 0 1) (-0) = 1 / 2`. If the effective size is proportional to the
   selected proportion, `N = M * cdf (gaussianReal 0 1) (-x)` with `M > 0`, then at truncation
   selection intensity `inverseMillsRatio (-x)` (from
   `MathlibExt.Probability.Causality.MissingData.GaussianSelection`), the limit `2 N R₁` of part 1
   is strictly larger for truncation at `0` than for truncation at any `x ≠ 0`. -/
theorem_wanted robertson_selection_limit {ι : Type*} [Fintype ι] (a p : ι → ℝ)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (ha : ∃ k, a k ≠ 0) (σP N M : ℝ) (hσP : 0 < σP)
    (_hN : 0 < N) (hM : 0 < M) :
    (fun i : ℝ => selectionLimit N σP i a p - 2 * N * firstGenerationResponse σP i a p)
        =o[𝓝 0] (fun i : ℝ => i) ∧
    cdf (gaussianReal 0 1) (-0) = 1 / 2 ∧
    ∀ x : ℝ, x ≠ 0 →
      2 * (M * cdf (gaussianReal 0 1) (-x)) *
          firstGenerationResponse σP (inverseMillsRatio (-x)) a p <
        2 * (M * cdf (gaussianReal 0 1) (-0)) *
          firstGenerationResponse σP (inverseMillsRatio (-0)) a p

/-! ## Lande's phenotypic peak-shift and genetic drift diffusion theorem -/

/-- Lande's drift `G (ln W̄)'(z)` of the mean phenotype `z` on the adaptive landscape `W̄`, with
additive genetic variance `G` (Lande 1976). -/
noncomputable def landeDrift (G : ℝ) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  G * deriv (fun y => Real.log (W y)) z

/-- The stationary Fokker–Planck operator of Lande's diffusion, with drift `landeDrift G W` and
infinitesimal variance `G / Ne`, applied to a density `φ`:
`(G / (2 Ne)) φ'' - (landeDrift G W · φ)'`. -/
noncomputable def landeFokkerPlanck (G Ne : ℝ) (W φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  G / (2 * Ne) * deriv (deriv φ) z - deriv (fun y => landeDrift G W y * φ y) z

/-- The backward generator of Lande's diffusion applied to `u`:
`(G / (2 Ne)) u'' + landeDrift G W · u'`. -/
noncomputable def landeGenerator (G Ne : ℝ) (W u : ℝ → ℝ) (z : ℝ) : ℝ :=
  G / (2 * Ne) * deriv (deriv u) z + landeDrift G W z * deriv u z

/-- The expected passage time of Lande's diffusion from `x` to `β ≥ x`, with natural boundary at
`-∞`: `T(x) = (2 Ne / G) ∫_x^β W̄(y)^{-2 Ne} ∫_{-∞}^y W̄(w)^{2 Ne} dw dy`, the scale density
`W̄^{-2 Ne}` integrated against the speed measure `(2 Ne / G) W̄^{2 Ne}` (Lande 1985). -/
noncomputable def landePassageTime (G Ne : ℝ) (W : ℝ → ℝ) (β x : ℝ) : ℝ :=
  2 * Ne / G * ∫ y in x..β, W y ^ (-(2 * Ne)) * ∫ w in Set.Iic y, W w ^ (2 * Ne)

/-- The curvature `(ln W̄)''(z)` of the log mean fitness landscape. -/
noncomputable def logFitnessCurvature (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv fun y => Real.log (W y)) z

/-- **Lande's phenotypic drift and peak-shift theorem** (Lande 1976, Evolution 30, 314–334;
Lande 1985, Proc. Natl. Acad. Sci. USA 82, 7641–7645). Let `G > 0` be the additive genetic
variance and `W`, positive and twice continuously differentiable, the mean fitness landscape of
the mean phenotype diffusion `dz = G (ln W)'(z) dt + √(G / Ne) dB`. Then:

1. (Stationary density, Lande 1976) For `Ne > 0` with `W ^ (2 Ne)` integrable on `ℝ`, the density
   `ψ z = W z ^ (2 Ne) / ∫ y, W y ^ (2 Ne)` is positive, twice continuously differentiable,
   integrates to `1` and solves the stationary Fokker–Planck equation
   `landeFokkerPlanck G Ne W ψ = 0` on `ℝ`; and it is the only nonnegative, twice continuously
   differentiable solution with integral `1`.
2. (Expected passage time) For `Ne > 0` and `β` with `W ^ (2 Ne)` integrable on `(-∞, β]`, the
   function `T = landePassageTime G Ne W β` satisfies `landeGenerator G Ne W T x = -1` for
   `x < β`, `T β = 0`, and the zero-flux condition `W x ^ (2 Ne) * deriv T x → 0` as
   `x → -∞`; and every `u` continuous on `(-∞, β]` and twice differentiable on `(-∞, β)` with
   the same three properties agrees with `T` on `(-∞, β]`.
3. (Peak-shift waiting time: the exponential rate `2 Ne ln (W z₀ / W z₁)` is Lande's 1985
   result; the prefactor is the Laplace evaluation of the passage-time integral, to a point `β`
   beyond the valley) Let `z₀ < z₁ < β` with negative curvature
   `logFitnessCurvature W z₀` at the peak `z₀` and positive curvature
   `logFitnessCurvature W z₁` at the valley `z₁`, such that `W w / W y < W z₀ / W z₁` for every
   `w ≤ y` with `z₀ ≤ y ≤ β` and `(w, y) ≠ (z₀, z₁)`, `W` is integrable on `(-∞, β]`, and `W`
   stays below some `c < W z₀` on some half-line `(-∞, R]`. Then, as `Ne → ∞`,
   `landePassageTime G Ne W β z₀` is asymptotic to
   `2 π / (G √(-logFitnessCurvature W z₀ * logFitnessCurvature W z₁)) * (W z₀ / W z₁) ^ (2 Ne)`:
   their ratio tends to `1`. -/
theorem_wanted lande_peak_shift_diffusion (G : ℝ) (hG : 0 < G) (W : ℝ → ℝ)
    (hW : ∀ z, 0 < W z) (hWc : ContDiff ℝ 2 W) :
    (∀ Ne : ℝ, 0 < Ne → Integrable (fun z => W z ^ (2 * Ne)) →
      let ψ : ℝ → ℝ := fun z => W z ^ (2 * Ne) / ∫ y, W y ^ (2 * Ne)
      (∀ z, 0 < ψ z) ∧ ContDiff ℝ 2 ψ ∧ (∫ z, ψ z) = 1 ∧
      (∀ z, landeFokkerPlanck G Ne W ψ z = 0) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → (∀ z, 0 ≤ φ z) → (∫ z, φ z) = 1 →
        (∀ z, landeFokkerPlanck G Ne W φ z = 0) → φ = ψ) ∧
    (∀ Ne β : ℝ, 0 < Ne → IntegrableOn (fun w => W w ^ (2 * Ne)) (Set.Iic β) →
      let T : ℝ → ℝ := landePassageTime G Ne W β
      (∀ x < β, landeGenerator G Ne W T x = -1) ∧ T β = 0 ∧
      Tendsto (fun x => W x ^ (2 * Ne) * deriv T x) atBot (𝓝 0) ∧
      ∀ u : ℝ → ℝ, ContinuousOn u (Set.Iic β) →
        (∀ x < β, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          landeGenerator G Ne W u x = -1) →
        u β = 0 → Tendsto (fun x => W x ^ (2 * Ne) * deriv u x) atBot (𝓝 0) →
        ∀ x ≤ β, u x = T x) ∧
    ∀ z₀ z₁ β : ℝ, z₀ < z₁ → z₁ < β →
      logFitnessCurvature W z₀ < 0 → 0 < logFitnessCurvature W z₁ →
      (∀ w y : ℝ, w ≤ y → z₀ ≤ y → y ≤ β → (w, y) ≠ (z₀, z₁) →
        W w * W z₁ < W z₀ * W y) →
      IntegrableOn W (Set.Iic β) →
      (∃ R c : ℝ, c < W z₀ ∧ ∀ w ≤ R, W w ≤ c) →
      Tendsto (fun Ne : ℝ => landePassageTime G Ne W β z₀ /
          (2 * Real.pi /
              (G * Real.sqrt (-logFitnessCurvature W z₀ * logFitnessCurvature W z₁)) *
            (W z₀ / W z₁) ^ (2 * Ne)))
        atTop (𝓝 1)

end WantedExt.Biology.SelectionLimitsPhenotypicDriftWanted
