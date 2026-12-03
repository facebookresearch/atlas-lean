/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Pareto–Beta mixture for an allele-fraction spectrum

For one tumor sample, the observed allele fractions in copy-number-neutral regions lie in
`[0,1]`, but the Type-I Pareto component is a law on the whole half-line starting at its
positive scale. Evaluating its density at observed fractions
is not conditioning it to be at most one. The tail includes its lower endpoint, as in the
Results section; this choice of density representative matters for a likelihood evaluated at
an observed sample minimum. The Beta density uses its one-sided values at zero and one;
a component of weight zero contributes zero even at a singular endpoint.

Source: G. Caravagna, T. Heide, M. J. Williams et al., “Subclonal reconstruction of tumors
by using machine learning and population genetics”, *Nature Genetics* 52 (2020), 898–907,
Results, “Model-based clustering of variant allelic frequencies”, and Online Methods,
“Distributions and likelihood”, “Fitting MOBSTER”, and “Clustering assignments and model
selection”. <https://doi.org/10.1038/s41588-020-0675-5>
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace Domains.Biology.CancerGenomics.ParetoBetaSpectrum

/-- The Beta density on its closed support, using one-sided endpoint values. At zero the
factor `0 ^ (a - 1)` is infinite, one or zero according as `a < 1`, `a = 1` or `a > 1`;
at one the analogous rule uses `b`. For positive shapes these changes on two points leave
the Beta law unchanged. -/
def closedBetaPDF (a b x : ℝ) : ℝ≥0∞ :=
  if x = 0 then ENNReal.ofReal (1 / beta a b) * (0 : ℝ≥0∞) ^ (a - 1)
  else if x = 1 then ENNReal.ofReal (1 / beta a b) * (0 : ℝ≥0∞) ^ (b - 1)
  else betaPDF a b x

private theorem closedBetaPDF_ae (a b : ℝ) : closedBetaPDF a b =ᵐ[volume] betaPDF a b := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0, Measure.ae_ne (volume : Measure ℝ) 1]
    with x h0 h1
  simp [closedBetaPDF, h0, h1]

private theorem measurable_closedBetaPDF (a b : ℝ) : Measurable (closedBetaPDF a b) := by
  unfold closedBetaPDF
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (measurableSet_singleton 1) measurable_const
      (measurable_betaPDFReal a b).ennreal_ofReal)

/-- Parameters of the model with `k ≥ 1` Beta components. The mixing proportions are a
probability vector indexed by `none` (Pareto) and `some j` (Beta number `j`); zero weights,
including a vanishing Pareto weight, are allowed. -/
structure Model (k : ℕ) [NeZero k] where
  /-- Positive lower cutoff of the Type-I Pareto law. -/
  scale : {s : ℝ // 0 < s}
  /-- Positive Pareto exponent; the density decays as `x ^ (-(shape + 1))`. -/
  shape : {r : ℝ // 0 < r}
  /-- First positive Beta shape for each cluster. -/
  a : Fin k → {a : ℝ // 0 < a}
  /-- Second positive Beta shape for each cluster. -/
  b : Fin k → {b : ℝ // 0 < b}
  /-- Nonnegative component weights summing to one. -/
  weight : PMF (Option (Fin k))

namespace Model

variable {k : ℕ} [NeZero k] (M : Model k)

/-- The density of each component before weighting. -/
def componentPDF : Option (Fin k) → ℝ → ℝ≥0∞
  | none => paretoPDF M.scale M.shape
  | some j => closedBetaPDF (M.a j) (M.b j)

/-- Marginal density: mix one Pareto and all `k` Beta densities at the observation. -/
def density (x : ℝ) : ℝ≥0∞ := ∑ j, M.weight j * M.componentPDF j x

/-- Likelihood conditional on the parameters, for independent observations from the mixture.
Each observation has its own component label, and repeated observations count with multiplicity. -/
def likelihood {n : ℕ} (x : Fin n → I) : ℝ≥0∞ := ∏ i, M.density (x i)

/-- Written with a distinguished tail and `k` separate cluster terms, the one-observation
likelihood includes the last Beta even when `k = 1`. -/
theorem density_eq (x : ℝ) : M.density x =
    M.weight none * paretoPDF M.scale M.shape x +
      ∑ j, M.weight (some j) * closedBetaPDF (M.a j) (M.b j) x :=
  Fintype.sum_option _

/-- At observations with positive finite density, the log of the joint likelihood is the sum
of log densities used in the information criteria. -/
theorem log_likelihood {n : ℕ} (x : Fin n → I) (h : ∀ i, M.density (x i) ∈ Set.Ioo 0 ∞) :
    Real.log (M.likelihood x).toReal = ∑ i, Real.log (M.density (x i)).toReal := by
  rw [likelihood, ENNReal.toReal_prod]
  exact Real.log_prod fun i _ => (ENNReal.toReal_pos_iff.mpr (h i)).ne'

/-- On the zero-tail face the likelihood is the product of the Beta-mixture densities. -/
theorem likelihood_without_tail {n : ℕ} (x : Fin n → I) (h : M.weight none = 0) :
    M.likelihood x = ∏ i, ∑ j, M.weight (some j) * closedBetaPDF (M.a j) (M.b j) (x i) := by
  simp only [likelihood, M.density_eq, h, zero_mul, zero_add]

private theorem measurable_componentPDF (j) : Measurable (M.componentPDF j) := by
  cases j with
  | none => exact (measurable_paretoPDFReal _ _).ennreal_ofReal
  | some j => exact measurable_closedBetaPDF _ _

private theorem lintegral_componentPDF (j) : ∫⁻ x, M.componentPDF j x = 1 := by
  cases j with
  | none => exact lintegral_paretoPDF_eq_one M.scale.2 M.shape.2
  | some j =>
    exact (lintegral_congr_ae (closedBetaPDF_ae _ _)).trans
      (lintegral_betaPDF_eq_one (M.a j).2 (M.b j).2)

/-- The mixture integrates to one on the real line, without truncating at one or removing
any part of the Beta densities below the Pareto cutoff. -/
theorem lintegral_density : ∫⁻ x, M.density x = 1 := by
  unfold density
  rw [lintegral_finsetSum (f := fun j x => M.weight j * M.componentPDF j x) Finset.univ
    (fun j _ => measurable_const.mul (M.measurable_componentPDF j))]
  simp only [lintegral_const_mul _ (M.measurable_componentPDF _), M.lintegral_componentPDF, mul_one]
  simpa only [tsum_fintype] using M.weight.tsum_coe

/-- Component probabilities conditional on an observation of positive finite mixture density.
Zero density, or a singular endpoint with infinite density, does not define this ratio. -/
def responsibilities (x : I) (h : M.density x ∈ Set.Ioo 0 ∞) : PMF (Option (Fin k)) :=
  PMF.normalize (fun j => M.weight j * M.componentPDF j x)
    (by simpa only [tsum_fintype, density] using h.1.ne')
    (by simpa only [tsum_fintype, density] using h.2.ne)

/-- Each responsibility is its weighted component density divided by the mixture density. -/
theorem responsibilities_apply (x : I) (h : M.density x ∈ Set.Ioo 0 ∞) (j) :
    M.responsibilities x h j = M.weight j * M.componentPDF j x / M.density x := by
  simp only [responsibilities, PMF.normalize_apply, tsum_fintype, density, div_eq_mul_inv]

end Model

/-- Fixed Pareto cutoff for fitting: the smallest observed frequency of a nonempty sample.
This can serve as a positive Pareto scale only if it is positive. It is not a joint mixture MLE. -/
def sampleCutoff {n : ℕ} (x : Fin (n + 1) → I) : I :=
  (Finset.univ.image x).min' (Finset.univ_nonempty.image x)

/-- The product of Type-I Pareto densities of positive shape at a nonempty sample is
maximized in the positive scale by the sample minimum, when that minimum is positive.
This statement is for the pure Pareto likelihood, not the mixture likelihood. -/
theorem purePareto_scale_max {n : ℕ} (x : Fin (n + 1) → I) {r : ℝ} (hr : 0 < r)
    (hmin : 0 < (sampleCutoff x : ℝ)) :
    IsGreatest ((fun s : ℝ => ∏ i, paretoPDF s r (x i)) '' Set.Ioi 0)
      (∏ i, paretoPDF (sampleCutoff x) r (x i)) := by
  refine ⟨⟨_, hmin, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  change (∏ i, paretoPDF s r (x i)) ≤ ∏ i, paretoPDF (sampleCutoff x) r (x i)
  have lower (i) : (sampleCutoff x : ℝ) ≤ x i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  by_cases h : s ≤ sampleCutoff x
  · apply Finset.prod_le_prod (fun i _ => ?_)
    rw [paretoPDF_of_le (h.trans (lower i)), paretoPDF_of_le (lower i)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hs) h hr.le) hr.le)
      (Real.rpow_nonneg (x i).2.1 _))
  · have hm : sampleCutoff x ∈ Finset.univ.image x := Finset.min'_mem _ _
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
    have hz := paretoPDF_of_lt (r := r) (show (x i : ℝ) < s by rw [hi]; exact lt_of_not_ge h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    exact bot_le

/-- The weighted Pareto shape update at the sample cutoff. It is undefined for a zero cutoff,
zero tail mass, or a vanishing weighted log-ratio (in particular if all frequencies coincide). -/
def paretoShapeUpdate {n k : ℕ} (x : Fin (n + 1) → I) (z : Fin (n + 1) → PMF (Option (Fin k))) :
    Option ℝ :=
  let s := (sampleCutoff x : ℝ)
  let mass := ∑ i, (z i none).toReal
  let denom := ∑ i, (z i none).toReal * Real.log ((x i : ℝ) / s)
  if 0 < s ∧ 0 < mass ∧ 0 < denom then some (mass / denom) else none

/-- Method-of-moments update for Beta cluster `j` using the model's posterior responsibilities.
Both empirical moments divide by the cluster's expected count, namely `n` times its *updated*
mixing proportion for nonempty data. The incoming weight is used only to compute the posterior.
Responsibilities require positive finite observation densities. A zero expected count, zero
variance, or variance at least `μ * (1 - μ)` yields no finite positive shape pair. -/
def Model.betaMomentUpdate {n k : ℕ} [NeZero k] (M : Model k) (x : Fin n → I)
    (h : ∀ i, M.density (x i) ∈ Set.Ioo 0 ∞) (j : Fin k) : Option (ℝ × ℝ) :=
  let w i := (M.responsibilities (x i) (h i) (some j)).toReal
  let d := ∑ i, w i
  let μ := (∑ i, w i * (x i : ℝ)) / d
  let v := (∑ i, w i * ((x i : ℝ) - μ) ^ 2) / d
  let c := μ * (1 - μ) / v - 1
  if 0 < d ∧ 0 < v ∧ v < μ * (1 - μ) then some (μ * c, (1 - μ) * c) else none

/-- Contribution of one observation to the reduced classification entropy (natural logs).
Keep the observation exactly when some Beta responsibility is greater than the tail's,
choosing the tail in a tie for maximum. On a retained row the Beta mass is positive;
renormalize over all Betas before taking the entropy. -/
def reducedRowEntropy {k : ℕ} (p : PMF (Option (Fin k))) : ℝ :=
  if ∃ j, p none < p (some j) then
    let mass := ∑ j : Fin k, (p (some j)).toReal
    ∑ j : Fin k, Real.negMulLog ((p (some j)).toReal / mass)
  else 0

/-- The model-selection scores compared across numbers of Beta components and tail choices. -/
inductive Criterion where
  | bic | icl | reducedICL

/-- Score of a fitted model for nonempty data with positive finite densities. BIC uses the
paper's parameter counts (`3k + 2` or `3k - 1`); ICL adds full assignment entropy, and reICL
adds `reducedRowEntropy` instead. The tail-free *family* requires zero tail weight. The
penalty is determined by the fitted family, not by an estimate landing on a simplex face. -/
def Model.score {n k : ℕ} [NeZero k] (M : Model k) (x : Fin (n + 1) → I)
    (h : ∀ i, M.density (x i) ∈ Set.Ioo 0 ∞) (includeTail : Bool)
    (_hFit : includeTail = false → M.weight none = 0) (criterion : Criterion) : ℝ :=
  let count : ℕ := if includeTail then 3 * k + 2 else 3 * k - 1
  let nll := -(∑ i, Real.log (M.density (x i)).toReal)
  let bic := 2 * nll + count * Real.log (n + 1 : ℕ)
  let z i := M.responsibilities (x i) (h i)
  match criterion with
  | .bic => bic
  | .icl => bic + ∑ i, ∑ j, Real.negMulLog ((z i) j).toReal
  | .reducedICL => bic + ∑ i, reducedRowEntropy (z i)

end Domains.Biology.CancerGenomics.ParetoBetaSpectrum
