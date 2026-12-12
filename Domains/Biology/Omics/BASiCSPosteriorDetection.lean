/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import MathlibExt.Probability.Statistics.MidpointMedian
public import MathlibExt.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Posterior detection of highly and lowly variable genes in BASiCS

The observed count matrix enters through its fitted posterior law. This module describes the
resulting decision rule. It neither fits that law nor assumes that a cutoff equalizes the rates.
-/

@[expose] public section

namespace Domains.Biology.Omics.BASiCSPosteriorDetection

open MeasureTheory
open scoped BigOperators

/-- Reference-cell normalization for `n+1` cells: the median of the paired products
`φ j * s j`. For an even number of cells take the mean of the two middle values. This is
not the product of the separate medians.

Source: C. A. Vallejos, J. C. Marioni and S. Richardson, *BASiCS: Bayesian Analysis of
Single-Cell Sequencing Data*, PLOS Comput Biol 11 (2015), e1004333, p. 5, equation (6),
https://doi.org/10.1371/journal.pcbi.1004333. The midpoint convention makes the median explicit. -/
noncomputable def referenceScale {n : ℕ} (φ s : Fin (n + 1) → ℝ) : ℝ :=
  Multiset.midpointMedian (↑(List.ofFn fun j => φ j * s j) : Multiset ℝ)

/-- Biological fraction of count variance for a reference mean `m`, technical dispersion
`θ` and biological dispersion `δ`: $\delta(1+\theta)/(m^{-1}+\theta+\delta(1+\theta))$.
The statistical interpretation uses `m > 0` and nonnegative dispersions.

Source: Vallejos, Marioni and Richardson (2015), equations (5)–(6), p. 5,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def varianceShare (m θ δ : ℝ) : ℝ :=
  δ * (1 + θ) / (m⁻¹ + θ + δ * (1 + θ))

/-- For `m > 0` and nonnegative technical and biological dispersions, the biological
variance fraction belongs to $[0,1)$.

Source: The bound is derived here for the fraction in Vallejos, Marioni and Richardson (2015),
equations (5)–(6), p. 5, https://doi.org/10.1371/journal.pcbi.1004333. -/
theorem varianceShare_mem_Ico {m θ δ : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) :
    varianceShare m θ δ ∈ Set.Ico (0 : ℝ) 1 := by
  have hpos : 0 < m⁻¹ + θ := add_pos_of_pos_of_nonneg (inv_pos.mpr hm) hθ
  have hnum : 0 ≤ δ * (1 + θ) := by positivity
  have hden := add_pos_of_pos_of_nonneg hpos hnum
  exact ⟨div_nonneg hnum hden.le, (div_lt_one hden).2 (lt_add_of_pos_left _ hpos)⟩

/-- Biological dispersion cutoff for variance share `γ`: $\gamma/(1-\gamma)$ times
$(m^{-1}+\theta)/(1+\theta)$. The contour is used for $0\le\gamma<1$.

Source: Vallejos, Marioni and Richardson (2015), equation (7), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def dispersionContour (m θ γ : ℝ) : ℝ :=
  γ / (1 - γ) * ((m⁻¹ + θ) / (1 + θ))

/-- For `m > 0`, nonnegative dispersions and `γ < 1`, the biological variance fraction
exceeds `γ` exactly when biological dispersion exceeds the contour
$\gamma(m^{-1}+\theta)/((1-\gamma)(1+\theta))$. The algebraic equivalence also holds
for negative `γ`, though variance thresholds in the decision rule are nonnegative.

Source: Vallejos, Marioni and Richardson (2015), equation (7), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
theorem lt_varianceShare_iff {m θ δ γ : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (hγ : γ < 1) : γ < varianceShare m θ δ ↔ dispersionContour m θ γ < δ := by
  have hb : 0 < 1 + θ := by linarith
  have hg : 0 < 1 - γ := sub_pos.mpr hγ
  have hpos : 0 < m⁻¹ + θ := add_pos_of_pos_of_nonneg (inv_pos.mpr hm) hθ
  have hden : 0 < m⁻¹ + θ + δ * (1 + θ) :=
    add_pos_of_pos_of_nonneg hpos (mul_nonneg hδ hb.le)
  rw [varianceShare, lt_div_iff₀ hden, dispersionContour, div_mul_div_comm,
    div_lt_iff₀ (mul_pos hg hb)]
  constructor <;> intro h <;> linarith only [show
    γ * (m⁻¹ + θ + δ * (1 + θ)) - δ * (1 + θ) =
      γ * (m⁻¹ + θ) - δ * ((1 - γ) * (1 + θ)) by ring, h]

/-- At a fixed positive reference mean and nonnegative technical dispersion, the dispersion
contour is strictly increasing in the variance threshold below `1`.

Source: Vallejos, Marioni and Richardson (2015), text after equation (7), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
theorem dispersionContour_strictMonoOn {m θ : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ) :
    StrictMonoOn (dispersionContour m θ) (Set.Iio 1) := by
  intro a ha b hb hab
  have hpa : 0 < 1 - a := sub_pos.mpr ha
  have hpb : 0 < 1 - b := sub_pos.mpr hb
  have hfac : 0 < (m⁻¹ + θ) / (1 + θ) := by positivity
  unfold dispersionContour
  apply mul_lt_mul_of_pos_right _ hfac
  rw [div_lt_div_iff₀ hpa hpb]
  nlinarith only [hab]

/-- At fixed positive reference-cell scale `r`, nonnegative technical dispersion, and
variance threshold `0 < γ < 1`, the dispersion contour is strictly decreasing in the positive
expression rate `μ` (the reference mean is `r * μ`).

Source: Vallejos, Marioni and Richardson (2015), text after equation (7), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
theorem dispersionContour_strictAntiOn_mean {r θ γ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictAntiOn (fun μ => dispersionContour (r * μ) θ γ) (Set.Ioi 0) := by
  intro a ha b _ hab
  have hpa : 0 < r * a := mul_pos hr ha
  have hpab : r * a < r * b := mul_lt_mul_of_pos_left hab hr
  have hi : (r * b)⁻¹ < (r * a)⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt hpa hpab
  have hg : 0 < γ / (1 - γ) := div_pos hγ0 (sub_pos.mpr hγ1)
  have hb : 0 < 1 + θ := by linarith
  unfold dispersionContour
  exact mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hb).2 (add_lt_add_left hi θ)) hg

/-- The model parameters needed at a posterior draw, for `q` biological genes and `n+1` cells.
The input law is the fitted posterior given the whole observed count matrix. For the statistical
interpretation the normalizing factors and expression rates are positive and dispersions are
nonnegative.

Source: Vallejos, Marioni and Richardson (2015), Fig. 2 and equation (5), p. 5,
https://doi.org/10.1371/journal.pcbi.1004333. -/
structure Draw (q n : ℕ) where
  /-- Cell-specific mRNA content normalizer. -/
  phi : Fin (n + 1) → ℝ
  /-- Cell-specific capture normalizer. -/
  capture : Fin (n + 1) → ℝ
  /-- Normalized expression rate of each biological gene. -/
  mean : Fin q → ℝ
  /-- Shared technical dispersion. -/
  technical : ℝ
  /-- Gene-specific biological dispersion. -/
  biological : Fin q → ℝ

/-- The draw-level variance fraction for gene `i` in the reference cell: use the median
of paired normalization factors times the gene's expression rate as the reference mean.

Source: Vallejos, Marioni and Richardson (2015), equation (6), p. 5,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def drawShare {q n : ℕ} (d : Draw q n) (i : Fin q) : ℝ :=
  varianceShare (referenceScale d.phi d.capture * d.mean i) d.technical (d.biological i)

/-- Upper-tail posterior probability $\pi_i^H(\gamma)=\Pr(\sigma_i>\gamma\mid\text{data})$.
`posterior` is a supplied probability law after conditioning on the entire count matrix, and
`draw` extracts its model parameters. The share `ω ↦ drawShare (draw ω) i` is assumed measurable.

Source: Vallejos, Marioni and Richardson (2015), equation (8), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def upperTail {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    (posterior : ProbabilityMeasure Ω) (draw : Ω → Draw q n) (γ : ℝ) (i : Fin q) : ℝ :=
  (posterior : Measure Ω).real {ω | γ < drawShare (draw ω) i}

/-- Lower-tail posterior probability $\pi_i^L(\gamma)=\Pr(\sigma_i<\gamma\mid\text{data})$
under a supplied probability law given the entire count matrix, with a measurable event.
This is a strict lower tail, not the complement of the strict upper tail at an atom.

Source: Vallejos, Marioni and Richardson (2015), equation (9), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def lowerTail {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ}
    (posterior : ProbabilityMeasure Ω) (draw : Ω → Draw q n) (γ : ℝ) (i : Fin q) : ℝ :=
  (posterior : Measure Ω).real {ω | drawShare (draw ω) i < γ}

/-- Fraction of a nonempty sample of `k+1` posterior draws satisfying an event.
Use the strict event of either posterior tail to estimate its probability; this definition
assumes no sampling accuracy or convergence guarantee.

Source: Vallejos, Marioni and Richardson (2015), text after equations (8)–(9), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def sampleTailFraction {Ω : Type*} {k : ℕ} (samples : Fin (k + 1) → Ω)
    (event : Set Ω) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i => samples i ∈ event).card : ℝ) / (k + 1 : ℝ)

/-- Select biological genes whose tail probability strictly exceeds the evidence cutoff `α`.
With upper tails these are highly variable calls; with lower tails they are lowly variable calls.
Ties at the cutoff are not selected.

Source: Vallejos, Marioni and Richardson (2015), equations (8)–(10), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def selectedGenes {q : ℕ} (p : Fin q → ℝ) (α : ℝ) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun i => α < p i

/-- A gene is selected exactly when its tail probability is strictly above the evidence cutoff.

Source: Vallejos, Marioni and Richardson (2015), equations (8)–(9), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
@[simp] theorem mem_selectedGenes {q : ℕ} (p : Fin q → ℝ) (α : ℝ) (i : Fin q) :
    i ∈ selectedGenes p α ↔ α < p i := by
  classical
  simp [selectedGenes]

/-- Raising the evidence cutoff can only remove calls, for either tail rule.

Source: Derived here from the strict rules of Vallejos, Marioni and Richardson (2015),
equations (8)–(9), p. 6, https://doi.org/10.1371/journal.pcbi.1004333. -/
theorem selectedGenes_antitone {q : ℕ} (p : Fin q → ℝ) : Antitone (selectedGenes p) := by
  intro a b hab i hi
  exact (mem_selectedGenes p a i).2 (hab.trans_lt ((mem_selectedGenes p b i).1 hi))

/-- Expected false discovery rate: the mean of `1 - p i` among selected biological genes.
The result is `none` for an empty selected group, for which this source's quotient has
zero denominator. Use `p` from the upper or lower tail.

Source: Vallejos, Marioni and Richardson (2015), equation (10), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def expectedFalseDiscoveryRate {q : ℕ} (p : Fin q → ℝ) (α : ℝ) : Option ℝ := by
  classical
  exact if (selectedGenes p α).Nonempty then
    some (MathlibExt.Probability.Statistics.MultipleTesting.posteriorExpectedFDR p
      (selectedGenes p α))
  else none

/-- Expected false negative rate: the mean of `p i` among nonselected biological genes,
including ties at the evidence cutoff. Return `none` if this group is empty. Use `p` from
the upper or lower tail.

Source: Vallejos, Marioni and Richardson (2015), equation (10), p. 6,
https://doi.org/10.1371/journal.pcbi.1004333. -/
noncomputable def expectedFalseNegativeRate {q : ℕ} (p : Fin q → ℝ) (α : ℝ) : Option ℝ := by
  classical
  let R := Finset.univ \ selectedGenes p α
  exact if R.Nonempty then some ((∑ i ∈ R, p i) / R.card) else none

/-- An evidence cutoff equalizes the posterior error rates if both rates are defined and
have the same value. This criterion does not assert that such a cutoff exists.

Source: Vallejos, Marioni and Richardson (2015), discussion of threshold choice around
equation (10), p. 6, https://doi.org/10.1371/journal.pcbi.1004333. -/
def EqualizesErrorRates {q : ℕ} (p : Fin q → ℝ) (α : ℝ) : Prop :=
  ∃ r, expectedFalseDiscoveryRate p α = some r ∧ expectedFalseNegativeRate p α = some r

end Domains.Biology.Omics.BASiCSPosteriorDetection
