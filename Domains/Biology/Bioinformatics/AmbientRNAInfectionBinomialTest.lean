/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.AmbientInfectionCalling

/-!
# The ambient RNA binomial test from a fitted single cell

`Domains.Biology.Omics.AmbientInfectionCalling` defines the empty-barcode profile, its viral
share, normalized program rows, nonnegative least-squares objective, strict infection call,
and convolution sensitivity. Here `CellFit` ties those stages to the same batch and count vector.
The read depth is the sum of that vector; the null probability is computed from the batch and the
fit, not supplied separately. Different minimizing fits need not give the same fraction.

The component library also characterizes when every ambient gene proportion is strictly between
zero and one: the gene and its complement must both have positive pooled counts. No such support
hypothesis is needed for the test. Calibration is conditional on the stated binomial count law;
it is not a claim that estimating parameters from data preserves that law.

Source: D. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020), STAR Methods, sections on
infected-cell detection and estimation of the infection receiver operating characteristic.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.AmbientRNAInfectionBinomialTest

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.Omics.AmbientInfectionCalling
open MathlibExt.Biology.CancerGenomics.DetectionPower (binomPmf)
open scoped NNReal unitInterval

variable {B J K : Type*} [Fintype J] [Fintype K]

/-- For batch counts `X` on barcodes `S`, nonnegative programs `G` and single-cell counts `x`,
these are the nonnegative usages minimizing the sum of squared gene-count residuals. The fitted
rows are the programs and the ambient profile pooled from barcodes in `S` with fewer than 50
transcripts. Each row is divided by its sum (a zero row stays zero); `none` indexes the ambient
row. Source: Kotliar et al., Cell (2020), STAR Methods, infected-cell detection (fit definition).
-/
abbrev CellFit (X : B → J → ℕ) (S : Finset B) (G : K → J → ℝ≥0) (x : J → ℕ) :=
  {u : Option K → ℝ // IsUsageFit
    (augmentedPrograms (fun k j => (G k j : ℝ)) (ambientProfile X S 50)) (fun j => (x j : ℝ)) u}

/-- For any batch counts `X`, barcode set `S`, nonnegative programs `G` and single-cell counts
`x` over finite gene and program types, an ambient RNA usage fit exists; it need not be unique.
Derived here from nonnegative least-squares attainment for the fit defined in Kotliar et al.,
Cell (2020), STAR Methods, infected-cell detection. -/
theorem nonempty_cellFit (X : B → J → ℕ) (S : Finset B) (G : K → J → ℝ≥0) (x : J → ℕ) :
    Nonempty (CellFit X S G x) := by
  obtain ⟨u, hu⟩ := exists_isUsageFit (augmentedPrograms (fun k j => (G k j : ℝ))
    (ambientProfile X S 50)) (fun j => (x j : ℝ))
  exact ⟨⟨u, hu⟩⟩

variable {X : B → J → ℕ} {S : Finset B} {G : K → J → ℝ≥0} {x : J → ℕ}

/-- For any single-cell fit and viral gene set `V`, the null viral probability is `E * A`:
`E` sums the batch ambient profile over `V`, and `A` divides the fitted ambient usage by total
usage. A zero pooled total or zero total usage gives zero. Source: Kotliar et al., Cell (2020),
STAR Methods, infected-cell detection (product model); its unit-interval bound is derived here. -/
noncomputable def CellFit.nullProbability (fit : CellFit X S G x) (V : Finset J) : I :=
  ⟨viralShare X S 50 V * ambientFraction fit.val,
    mul_nonneg (viralShare_nonneg ..) (ambientFraction_nonneg fit.property.1),
    (mul_le_mul_of_nonneg_right (viralShare_le_one X S 50 V)
      (ambientFraction_nonneg fit.property.1)).trans
        (by simpa using ambientFraction_le_one fit.property.1)⟩

/-- Fix a fitted single cell, viral genes `V`, and a level `f ≥ 0`. Let `N` be its total count,
`E` its batch's viral share and `A` its fitted ambient fraction. If the observed viral count `Y`
has law `Bin(N, E * A)` under `μ`, the threshold is the least natural `t` with binomial mass
above `t` at most `f`, and the probability under `μ` of a strict infection call is at most `f`.
Source: Kotliar et al., Cell (2020), STAR Methods, infected-cell detection (null model and call);
the joint calibration statement for the fitted inputs is derived here. -/
theorem CellFit.nullCalibration (fit : CellFit X S G x) (V : Finset J) {f : ℝ} (hf : 0 ≤ f)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℕ}
    (hY : HasLaw Y (binomial (∑ j, x j) (fit.nullProbability V)) μ) :
    let N := ∑ j, x j
    let p := fit.nullProbability V
    IsLeast {t : ℕ | binomTail N (t + 1) p ≤ f} (infectionThreshold N p f) ∧
      μ.real {ω | IsInfectedCall N (viralShare X S 50 V) (ambientFraction fit.val) f (Y ω)} ≤ f :=
  ⟨isLeast_infectionThreshold (fit.nullProbability V).2.1 (fit.nullProbability V).2.2 hf,
    measureReal_isInfectedCall_le rfl hY hf⟩

/-- For a fitted single cell and viral genes `V`, write `N` for the cell's total count, `A` for
its fitted ambient fraction, `p = E * A` for its fitted null probability, and `a = ⌈N * A⌉` for
its ambient transcript count. Suppose the own and ambient viral counts are independent under `μ`
with laws `Bin(N - a, pCell)` and `Bin(a, p)`, respectively. For any real level `f`, the probability
that their sum is called infected equals the sum of products of their binomial masses over pairs
whose sum strictly exceeds the fitted threshold. Source: Kotliar et al., Cell (2020), STAR
Methods, estimation of the infection receiver operating characteristic (independent count model);
the explicit strict-tail sum for fitted inputs is derived here. -/
theorem CellFit.infectedCall_eq_sum (fit : CellFit X S G x) (V : Finset J) (pCell : I) (f : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {own ambient : Ω → ℕ}
    (h₁ : HasLaw own (binomial ((∑ j, x j) - ambientReads (∑ j, x j) (ambientFraction fit.val))
      pCell) μ)
    (h₂ : HasLaw ambient (binomial (ambientReads (∑ j, x j) (ambientFraction fit.val))
      (fit.nullProbability V)) μ) (hind : IndepFun own ambient μ) :
    let N := ∑ j, x j
    let A := ambientFraction fit.val
    let p := fit.nullProbability V
    let a := ambientReads N A
    μ.real {ω | IsInfectedCall N (viralShare X S 50 V) A f (own ω + ambient ω)} =
      ∑ i ∈ range (N - a + 1), ∑ j ∈ range (a + 1),
        if infectionThreshold N p f < i + j then
          binomPmf (N - a) pCell i * binomPmf a p j else 0 :=
  (measureReal_isInfectedCall_add_eq_sensitivity (f := f) rfl h₁ h₂ hind).trans
    (sensitivity_eq_sum _ _ _ _ _)

end Domains.Biology.Bioinformatics.AmbientRNAInfectionBinomialTest
