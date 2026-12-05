/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Order.Filter.Extr

/-! # Cross-phenotype meta-analysis statistic -/

@[expose] public section

namespace WantedExt.Biology.CPMAWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators

/-- The sum `S = ∑ k, x_k`, where `x_k = -log (p_k)` for the phenotypes of one SNP. -/
noncomputable def negLogSum {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ k, -Real.log (p k)

/-- Exponential log-likelihood `ℓ(λ) = n log λ - λ S` for `λ > 0` and valid p-values.
The formula uses the totalized real logarithm outside the statistical domain. -/
noncomputable def logLikelihood {n : ℕ} (p : Fin n → ℝ) (rate : ℝ) : ℝ :=
  (n : ℝ) * Real.log rate - rate * negLogSum p

/-- The estimated exponential rate `λ̂ = n / S`, meaningful for `n > 0` and `S > 0`.
Division by zero is totalized; the all-one sample has no finite maximizing rate. -/
noncomputable def estimatedRate {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (n : ℝ) / negLogSum p

/-- The CPMA statistic `2 [n log (n / S) - n + S]` for testing rate `λ = 1`.
At `n = 0` or `S = 0`, this retains the totalized formula, without an LR interpretation. -/
noncomputable def statistic {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  2 * ((n : ℝ) * Real.log (estimatedRate p) - (n : ℝ) + negLogSum p)

/-- **CPMA null limit and likelihood-ratio construction.** For one SNP, independent
uniform p-values on `(0, 1]` have independent negative logarithms of exponential rate one.
For any nonempty finite sample with `S > 0`, the positive rate `n / S` maximizes the
exponential log-likelihood, and CPMA is twice its improvement over rate one. Under this null,
CPMA converges in distribution to the chi-square law with one degree of freedom as the
number of phenotypes tends to infinity.

The finite-sample conditions `n > 0` and `S > 0` make the MLE finite; the all-one sample
is excluded from that calculation and has probability zero under the null. The formulas
remain totalized there for the sequence of random variables. The refinement `λ̂ < 1 ↔ S > n`
expresses slower decay and an excess of small p-values on the negative-log scale. The source
interprets this direction as evidence of association with several, though not necessarily
all, phenotypes; it is a statistical interpretation rather than a deterministic implication
about which phenotypes are associated.

Source: C. Cotsapas et al., "Pervasive sharing of genetic effects in autoimmune disease",
PLoS Genetics 7 (2011), e1002254, Results and Materials and Methods,
"Cross-phenotype meta-analysis", https://doi.org/10.1371/journal.pgen.1002254. -/
theorem_wanted cpma_null_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ → Ω → ℝ)
    (hind : iIndepFun p P)
    (hnull : ∀ k, pdf.IsUniform (p k) (Ioc (0 : ℝ) 1) P) :
    (iIndepFun (fun k ω => -Real.log (p k ω)) P ∧
      ∀ k, HasLaw (fun ω => -Real.log (p k ω)) (expMeasure 1) P) ∧
    (∀ (n : ℕ) (q : Fin n → ℝ), 0 < n → (∀ k, q k ∈ Ioc (0 : ℝ) 1) →
      0 < negLogSum q →
      0 < estimatedRate q ∧
      IsMaxOn (logLikelihood q) (Ioi 0) (estimatedRate q) ∧
      statistic q = 2 * (logLikelihood q (estimatedRate q) - logLikelihood q 1) ∧
      (estimatedRate q < 1 ↔ (n : ℝ) < negLogSum q)) ∧
    (letI : IsProbabilityMeasure (chiSquareMeasure 1) :=
      isProbabilityMeasure_chiSquareMeasure (by decide)
     TendstoInDistribution
       (fun n ω => statistic (fun k : Fin n => p k.val ω)) atTop
       (fun x : ℝ => x) (fun _ => P) (chiSquareMeasure 1))

end WantedExt.Biology.CPMAWanted
