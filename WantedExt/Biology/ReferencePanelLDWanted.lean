/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Distributions.GaussianDensity

@[expose] public section

namespace WantedExt.Biology.ReferencePanelLDWanted

open Filter MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open scoped Topology NNReal

def ldMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, r; r, 1]

noncomputable def referenceCorrelation (ρ ε d : ℝ) : ℝ :=
  ρ + ε / Real.sqrt d

noncomputable def singleBayesFactor (s2 : ℝ≥0) (n z : ℝ) : ℝ :=
  gaussianPDFReal 0 (1 + n.toNNReal * s2) z / gaussianPDFReal 0 1 z

noncomputable def bothBayesFactor (s2 : ℝ≥0) (n r : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  multivariateGaussianPDFReal 0 (ldMatrix r + (n * (s2 : ℝ)) • (ldMatrix r * ldMatrix r)) z /
    multivariateGaussianPDFReal 0 (ldMatrix r) z

noncomputable def configurationPosterior (s2 : ℝ≥0) (n r : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) : ℝ :=
  let bf : Fin 3 → ℝ :=
    ![singleBayesFactor s2 n (z 0), singleBayesFactor s2 n (z 1), bothBayesFactor s2 n r z]
  ((1 / 3 : ℝ) * bf i) / ∑ j, (1 / 3 : ℝ) * bf j

noncomputable def posteriorOdds (s2 : ℝ≥0) (n r : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  configurationPosterior s2 n r z 0 / configurationPosterior s2 n r z 2

noncomputable def signal (ρ lambdaC n : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Real.sqrt n • (ldMatrix ρ *ᵥ ![lambdaC, 0]))

noncomputable def logOddsSurrogate (ρ lambdaC n d ε : ℝ) : ℝ :=
  Real.log n - (n / d) * (lambdaC ^ 2 * ε ^ 2 / (1 - ρ ^ 2))

noncomputable def expectedSurrogate (ρ lambdaC n d : ℝ) : ℝ :=
  ∫ ε, logOddsSurrogate ρ lambdaC n d ε ∂gaussianReal 0 (1 - ρ ^ 2).toNNReal

/-- **Reference-panel LD error in summary-statistic fine-mapping.** With equal prior
probabilities `1/3` on only C, only N, and both causal (indices `0`, `1`, `2`), the posterior
odds equal the ratio of the univariate and bivariate Gaussian Bayes factors. Here `s2` is
the prior effect variance, `|ρ| < 1`, sample sizes are positive, and finite-panel odds are
asserted only when `|ρ + ε / √d| < 1`. The bivariate alternative covariance is
`R̃ + n s2 (R̃ * R̃)`.

For the deterministic signal surrogate `z = √n R (λ, 0)`, along positive real sample-size
sequences `n,d → ∞` with `n = O(d^(3/2))`, each fixed `ε` eventually gives a valid reference
correlation, and `2 log odds - (log n - (n/d) λ² ε²/(1-ρ²)) = O(1)`. Bounded terms need not
converge to zero. The expectation of the displayed surrogate under `N(0, 1-ρ²)` is exactly
`log n - (n/d) λ²`; no expectation of the exact log odds is asserted. For fixed `λ ≠ 0`,
if `(n/d)/log n → ∞`, this mean tends to `-∞`. If `d/n → c > 0`, its ratio to `log n`
tends to `1` and it tends to `+∞`; fixed-error exact twice log odds also have ratio `1`.

Source: C. Benner et al., "Prospects of Fine-Mapping Trait-Associated Genomic Regions by
Using Summary Statistics from Genome-wide Association Studies", American Journal of Human
Genetics (2017), https://doi.org/10.1016/j.ajhg.2017.08.012, Appendix A, Equations A1–A5.
At zero reference error, exact log odds divided by `log n` tend to `1/2`, and
`log n - log odds` tends to `+∞`. The factor `2` follows A1–A3 and corrects the
omission in the printed A4–A5. -/
theorem_wanted reference_panel_ld_error (ρ lambdaC : ℝ) (s2 : ℝ≥0)
    (hρ : |ρ| < 1) (hs2 : 0 < s2) (n d : ℕ → ℝ)
    (hn : ∀ k, 0 < n k) (hd : ∀ k, 0 < d k)
    (hnInf : Tendsto n atTop atTop) (hdInf : Tendsto d atTop atTop)
    (hGrowth : Asymptotics.IsBigO atTop n (fun k => Real.rpow (d k) (3 / 2 : ℝ))) :
    (∀ (N D ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      0 < N → 0 < D → |referenceCorrelation ρ ε D| < 1 →
      posteriorOdds s2 N (referenceCorrelation ρ ε D) z =
        (gaussianPDFReal 0 (1 + N.toNNReal * s2) (z 0) / gaussianPDFReal 0 1 (z 0)) /
          (multivariateGaussianPDFReal 0
              (ldMatrix (referenceCorrelation ρ ε D) + (N * (s2 : ℝ)) •
                (ldMatrix (referenceCorrelation ρ ε D) * ldMatrix (referenceCorrelation ρ ε D))) z /
            multivariateGaussianPDFReal 0 (ldMatrix (referenceCorrelation ρ ε D)) z)) ∧
    (∀ ε : ℝ,
      (∀ᶠ k in atTop, |referenceCorrelation ρ ε (d k)| < 1) ∧
      Asymptotics.IsBigO atTop
        (fun k => 2 * Real.log
          (posteriorOdds s2 (n k) (referenceCorrelation ρ ε (d k)) (signal ρ lambdaC (n k))) -
            logOddsSurrogate ρ lambdaC (n k) (d k) ε)
        (fun _ : ℕ => (1 : ℝ))) ∧
    (∀ N D : ℝ, 0 < N → 0 < D →
      Integrable (logOddsSurrogate ρ lambdaC N D) (gaussianReal 0 (1 - ρ ^ 2).toNNReal) ∧
      expectedSurrogate ρ lambdaC N D = Real.log N - (N / D) * lambdaC ^ 2) ∧
    (lambdaC ≠ 0 →
      Tendsto (fun k => (n k / d k) / Real.log (n k)) atTop atTop →
      Tendsto (fun k => expectedSurrogate ρ lambdaC (n k) (d k)) atTop atBot) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun k => d k / n k) atTop (𝓝 c) →
      Tendsto (fun k => expectedSurrogate ρ lambdaC (n k) (d k) / Real.log (n k)) atTop (𝓝 1) ∧
      Tendsto (fun k => expectedSurrogate ρ lambdaC (n k) (d k)) atTop atTop ∧
      ∀ ε : ℝ, Tendsto
        (fun k => 2 * Real.log
          (posteriorOdds s2 (n k) (referenceCorrelation ρ ε (d k)) (signal ρ lambdaC (n k))) /
            Real.log (n k)) atTop (𝓝 1)) ∧
    (Tendsto (fun k =>
      Real.log (posteriorOdds s2 (n k) ρ (signal ρ lambdaC (n k))) / Real.log (n k))
      atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun k => Real.log (n k) -
        Real.log (posteriorOdds s2 (n k) ρ (signal ρ lambdaC (n k)))) atTop atTop)

end WantedExt.Biology.ReferencePanelLDWanted
