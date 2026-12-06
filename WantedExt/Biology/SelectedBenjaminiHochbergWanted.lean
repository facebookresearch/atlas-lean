/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.AssociationTests.Calibration
public import Mathlib.Data.Fintype.EquivFin

/-!
# Benjamini–Hochberg control for selected hypotheses
-/

@[expose] public section

namespace WantedExt.Biology.SelectedBenjaminiHochbergWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Biology.StatisticalGenetics.AssociationTests.Calibration

/-- Apply BH to the selected family at level `q * S.card / M` and return the original
hypothesis indices. The empty selected family has no rejections. For nonempty `S`, the
step-up thresholds are `q * k / M`. -/
noncomputable def selectedBHRejections (M : ℕ) (q : ℝ) (S : Finset (Fin M))
    (p : Fin M → ℝ) : Finset (Fin M) := by
  classical
  let e := S.equivFin.symm
  exact (bhRejections (q * S.card / M) (fun k => p (e k).val)).image
    (fun k => (e k).val)

/-- **Selected Benjamini–Hochberg FDR control.** For a nonempty finite family of `M`
hypotheses with measurable p-values in `[0, 1]`, uniform true-null p-values, and PRDS on
`H0`, apply BH to the data-dependent selected family `S` at level `q * |S| / M`, where
`0 ≤ q ≤ 1`. If the number of rejections is nonincreasing in each original p-value,
then the expected selective false discovery proportion is at most `q * |H0| / M ≤ q`.

Selection may depend on the full data: `hcount` requires only its rejection count to
factor, almost surely, through the p-value vector. `hmonotone` imposes coordinatewise
monotonicity on the p-value cube. Measurability of that count function and of rejection
events makes the source's probability statements explicit. Empty selections are allowed.

Source: D. Brzyski, C. B. Peterson, P. Sobczyk, E. J. Candès, M. Bogdan and C. Sabatti,
"Controlling the rate of GWAS false discoveries", Genetics 205 (2017), 61–75,
Eq. (1), Theorem 1 and its Appendix proof, https://doi.org/10.1534/genetics.116.193987;
Y. Benjamini and D. Yekutieli, "The control of the false discovery rate in multiple testing
under dependency", Annals of Statistics 29 (2001), 1165–1188,
https://doi.org/10.1214/aos/1013699998. -/
public theorem_wanted integral_falseDiscoveryProportion_selectedBHRejections_le
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ) (hM : 0 < M) (p : Fin M → Ω → ℝ)
    (hp : ∀ i, Measurable (p i))
    (hp_unit : ∀ i, ∀ᵐ ω ∂μ, p i ω ∈ Set.Icc (0 : ℝ) 1)
    (H0 : Finset (Fin M))
    (hnull : ∀ i ∈ H0, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (hprds : DependenceRegime.Holds .prds μ p H0)
    (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (S : Ω → Finset (Fin M))
    (hR : ∀ i, MeasurableSet {ω | i ∈ selectedBHRejections M q (S ω) (fun j => p j ω)})
    (rejectionCount : (Fin M → ℝ) → ℕ) (hcount_measurable : Measurable rejectionCount)
    (hcount : ∀ᵐ ω ∂μ,
      (selectedBHRejections M q (S ω) (fun j => p j ω)).card =
        rejectionCount (fun j => p j ω))
    (hmonotone : AntitoneOn rejectionCount (Set.Icc (0 : Fin M → ℝ) 1)) :
    (∫ ω, falseDiscoveryProportion H0
      (selectedBHRejections M q (S ω) (fun j => p j ω)) ∂μ) ≤ q * H0.card / M ∧
    q * H0.card / M ≤ q

end WantedExt.Biology.SelectedBenjaminiHochbergWanted
