/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.LinearModel.FittedResidualIndependence
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Residual variation intolerance score

Studentized OLS residuals and their orthogonality to total coding-variant burden.
-/

@[expose] public section

namespace WantedExt.Biology.ResidualVariationIntoleranceScoreWanted

open Matrix
open MathlibExt.Probability.Statistics.LinearModel

/-- Common missense, nonsense, or splice single-nucleotide variants among the supplied
protein-coding variants, using the strict minor-allele-frequency cutoff `ρ`. -/
noncomputable def commonFunctionalVariants (V : Type*) (variants : Finset V)
    (singleNucleotide missense nonsense splice : V → Bool) (maf : V → ℝ) (ρ : ℝ) :
    Finset V := by
  classical
  exact variants.filter fun v => singleNucleotide v = true ∧
    (missense v || nonsense v || splice v) = true ∧ ρ < maf v

/-- Pearson's sample correlation of `x` and `y` over `G` observations,
$r(x, y) = \sum_g (x_g - \bar x)(y_g - \bar y) \big/ \big(\sqrt{\sum_g (x_g - \bar x)^2}\,\sqrt{\sum_g (y_g - \bar y)^2}\big)$,
where $\bar x = G^{-1} \sum_g x_g$ and $\bar y = G^{-1} \sum_g y_g$. The value is $0$ when either
centered sum of squares is zero; the ordinary correlation interpretation requires both to be positive. -/
noncomputable def sampleCorrelation (G : ℕ) (x y : Fin G → ℝ) : ℝ :=
  let x₀ := fun g => x g - (∑ i, x i) / (G : ℝ)
  let y₀ := fun g => y g - (∑ i, y i) / (G : ℝ)
  (∑ g, x₀ g * y₀ g) /
    (Real.sqrt (∑ g, x₀ g ^ 2) * Real.sqrt (∑ g, y₀ g ^ 2))

/-- Residual variation intolerance scoring for a finite population sequencing sample.
`codingVariants g` contains all observed protein-coding variants of gene `g`, including
synonymous variants at every frequency; the Boolean annotations identify single-nucleotide,
missense, nonsense, and splice variants. `X` counts all coding variants, while `Y` counts
common functional single-nucleotide variants at MAF strictly greater than `ρ`.

The fitted intercept and slope `β 0` and `β 1` minimize the residual sum of squares (`hfit`).
The raw residuals sum to zero and are orthogonal to total variant burden, including for a
rank-deficient fit. Their sample correlation with burden is zero whenever both sample
variances are nonzero. For the full-rank design with rows `[1, X g]`, the coefficients agree
with `olsEstimator`; leverage is the diagonal of the same design's `hatMatrix`, and the
residual standard deviation is `sqrt (RSS / (G - 2))`. The score is uniquely specified by
studentization. At a positive standardizing denominator, zero, negative, and positive scores
mean respectively the fitted genome-wide average, less, and more common functional variation
at the gene's total burden. Negative scores are interpreted biologically as intolerance,
typically reflecting purifying selection; this interpretation is not a causal implication.

Full rank is required only for the inverse-based estimator and leverage representation.
The studentized formula uses totalized real division outside its ordinary domain; its sign
interpretation requires a positive denominator. Neither Gaussian errors nor independence
are assumed.

Source: S. Petrovski, Q. Wang, E. L. Heinzen, A. S. Allen, and D. B. Goldstein,
"Genic Intolerance to Functional Variation and the Interpretation of Personal Genomes",
PLoS Genetics 9 (2013), e1003709, https://doi.org/10.1371/journal.pgen.1003709. -/
public theorem_wanted residual_variation_intolerance_score (G : ℕ) (V : Type*)
    (codingVariants : Fin G → Finset V)
    (singleNucleotide missense nonsense splice : V → Bool) (maf : V → ℝ) (ρ : ℝ)
    (β : Fin 2 → ℝ)
    (hfit :
      let X := fun g => ((codingVariants g).card : ℝ)
      let Y := fun g => ((commonFunctionalVariants V (codingVariants g)
        singleNucleotide missense nonsense splice maf ρ).card : ℝ)
      ∀ γ : Fin 2 → ℝ,
        (∑ g, (Y g - β 0 - β 1 * X g) ^ 2) ≤
          ∑ g, (Y g - γ 0 - γ 1 * X g) ^ 2) :
    let X := fun g => ((codingVariants g).card : ℝ)
    let Y := fun g => ((commonFunctionalVariants V (codingVariants g)
      singleNucleotide missense nonsense splice maf ρ).card : ℝ)
    let A : Matrix (Fin G) (Fin 2) ℝ := fun g => ![1, X g]
    let fitted := fun g => β 0 + β 1 * X g
    let r := fun g => Y g - β 0 - β 1 * X g
    let X₀ := fun g => X g - (∑ i, X i) / (G : ℝ)
    let r₀ := fun g => r g - (∑ i, r i) / (G : ℝ)
    (∑ g, r g) = 0 ∧
    (∑ g, X g * r g) = 0 ∧
    (0 < (∑ g, X₀ g ^ 2) → 0 < (∑ g, r₀ g ^ 2) →
      sampleCorrelation G r X = 0) ∧
    (IsUnit (Aᵀ * A) →
      β = olsEstimator A Y ∧
      fitted = hatMatrix A *ᵥ Y ∧
      let σ := Real.sqrt ((∑ g, r g ^ 2) / ((G : ℝ) - 2))
      let d := fun g => σ * Real.sqrt (1 - hatMatrix A g g)
      ∃! S : Fin G → ℝ,
        (∀ g, S g = r g / d g) ∧
        (∀ g, 0 < d g →
          (S g = 0 ↔ Y g = fitted g) ∧
          (S g < 0 ↔ Y g < fitted g) ∧
          (0 < S g ↔ fitted g < Y g)))

end WantedExt.Biology.ResidualVariationIntoleranceScoreWanted
