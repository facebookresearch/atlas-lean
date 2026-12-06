/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.CDF

/-! # Purity-adjusted heterogeneity for multiregion sequencing -/

@[expose] public section

namespace WantedExt.Biology.PurityAdjustedHeterogeneityWanted

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-- The purity-adjusted heterogeneity construction for `g` mutated genes in `b ≥ 2`
samples of one tumour. The binomial maximum-likelihood estimates are observed variant
reads divided by coverage. The upper 95% limits use the inclusive lower-tail CDF;
sample purity is estimated by mean VAF. The distance is the minimum of the three
specified absolute differences, and HET averages over genes and unordered sample pairs.
Zero-read mutations are absent precisely below the 5% confidence-limit threshold and
indeterminate at or above it.

Here concordance means that, for every gene and unordered sample pair, at least one of
the three compared purity-adjusted frequencies agrees. This is an operational
interpretation of concordance for this distance; the source gives no separate formal
predicate. `hcounts` expresses that variant reads are among the covered reads.
The formulas use Lean's total division, including division by zero. Their statistical
interpretation requires a nonempty gene collection, positive coverage, and nonzero
estimated sample purities; these conditions are not added as source hypotheses.

Source: L. R. Yates et al., "Subclonal diversification of primary breast cancer revealed
by multiregion sequencing", Nature Medicine 21 (2015), 751–759, Online Methods,
"Measuring heterogeneity in targeted capture data", parts (i)–(iii),
https://doi.org/10.1038/nm.3886 (PMC4500826). -/
public theorem_wanted purity_adjusted_heterogeneity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g b : ℕ) (hb : 2 ≤ b) (x n : Fin g → Fin b → ℕ)
    (hcounts : ∀ i j, x i j ≤ n i j)
    (X : Fin g → Fin b → Ω → ℕ) (VAF : Fin g → Fin b → unitInterval)
    (hmodel : ∀ i j, HasLaw (X i j) (binomial (n i j) (VAF i j)) P) :
    ∃ (vafHat : Fin g → Fin b → unitInterval)
      (CI : Fin g → Fin b → ℝ) (T : Fin b → ℝ)
      (D : Fin g → Fin b → Fin b → ℝ) (HET : ℝ)
      (absent indeterminate : Fin g → Fin b → Prop),
      (∀ i j, (vafHat i j : ℝ) = (x i j : ℝ) / (n i j : ℝ) ∧
        ∀ v : unitInterval,
          (binomial (n i j) v).real {x i j} ≤
            (binomial (n i j) (vafHat i j)).real {x i j}) ∧
      (∀ i j, CI i j = sSup {v : ℝ | ∃ p : unitInterval,
        (p : ℝ) = v ∧ (1 / 20 : ℝ) ≤
          cdf ((binomial (n i j) p).map (Nat.cast : ℕ → ℝ)) (x i j : ℝ)}) ∧
      (∀ j, T j = (∑ i, (vafHat i j : ℝ)) / (g : ℝ)) ∧
      (∀ i j k, D i j k =
        min (|(vafHat i j : ℝ) / T j - (vafHat i k : ℝ) / T k|)
          (min (|CI i j / T j - (vafHat i k : ℝ) / T k|)
            (|(vafHat i j : ℝ) / T j - CI i k / T k|))) ∧
      (HET = (∑ i, ∑ j, ∑ k ∈ Finset.univ.filter (fun k => k < j), D i j k) /
        ((g : ℝ) * (b : ℝ) * ((b : ℝ) - 1) / 2)) ∧
      ((∀ i j k, k < j →
        (vafHat i j : ℝ) / T j = (vafHat i k : ℝ) / T k ∨
        CI i j / T j = (vafHat i k : ℝ) / T k ∨
        (vafHat i j : ℝ) / T j = CI i k / T k) → HET = 0) ∧
      (∀ i j, x i j = 0 →
        (absent i j ↔ CI i j < (1 / 20 : ℝ)) ∧
        (indeterminate i j ↔ (1 / 20 : ℝ) ≤ CI i j))

end WantedExt.Biology.PurityAdjustedHeterogeneityWanted
