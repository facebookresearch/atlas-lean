/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.NegativeGREML.Repulsion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Positivity

/-! # Normalized spectral arrays and the independent spectral sampling law -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.NegativeGREML

/-- The sequence of nonnegative GRM eigenvalues, normalized to have empirical mean
one. Row `n` has size `n+1`, so there is no empty row or division by sample size zero.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
structure Spectrum where
  /-- Each entry is `sᵢ²`, the GRM eigenvalue. -/
  eigen : ∀ n : ℕ, Fin (n + 1) → ℝ
  /-- GRMs are positive semidefinite. -/
  nonneg : ∀ n i, 0 ≤ eigen n i
  /-- Trace normalization in each row. -/
  normalized : ∀ n, mean (eigen n) = 1

/-- Average negative sixth power of the eigenvalues, i.e. negative twelfth power of
the singular values. Its divergence is preserved by extended-real inversion.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (9)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def inverseMoment (S : Spectrum) (n : ℕ) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, (ENNReal.ofReal (S.eigen n i) ^ 6)⁻¹

/-- A zero eigenvalue makes the negative moment infinite, rather than contributing
zero under the totalized real inverse.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (9) and Appendix A](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

A single infinite term in the finite sum suffices. -/
theorem inverseMoment_top_of_zero (S : Spectrum) (n : ℕ) (i : Fin (n + 1))
    (hi : S.eigen n i = 0) : inverseMoment S n = ⊤ := by
  have h : (∑ j, (ENNReal.ofReal (S.eigen n j) ^ 6)⁻¹) = ⊤ := by
    apply top_unique
    calc
      ⊤ = (ENNReal.ofReal (S.eigen n i) ^ 6)⁻¹ := by simp [hi]
      _ ≤ ∑ j, (ENNReal.ofReal (S.eigen n j) ^ 6)⁻¹ :=
        Finset.single_le_sum (f := fun j : Fin (n + 1) => (ENNReal.ofReal (S.eigen n j) ^ 6)⁻¹)
          (fun _ _ => bot_le) (Finset.mem_univ i)
  simp [inverseMoment, h, ENNReal.mul_top]

/-- The limsup of the row maxima in the extended reals, not a totalized real limsup
that would assign a default value to an unbounded spectrum.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (8)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def maxLimit (S : Spectrum) : ℝ≥0∞ :=
  Filter.limsup (fun n => ⨆ i : Fin (n + 1), ENNReal.ofReal (S.eigen n i)) atTop

/-- The empirical fourth singular-value moment, i.e. the average squared eigenvalue.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def squareMoment (S : Spectrum) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (mean (fun i => S.eigen n i ^ 2))

/-- The three spectral hypotheses of Proposition 1: a finite maximal limsup, a
uniform bound on the inverse moment, and a liminf of squared eigenvalues above one.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Proposition 1, equations (8)–(10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
structure Eligible (S : Spectrum) : Prop where
  /-- The spectral edge stays bounded asymptotically. -/
  edge : maxLimit S < ⊤
  /-- Negative moments are uniformly finite, forcing positive eigenvalues. -/
  inverse : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n, inverseMoment S n ≤ M
  /-- There is limiting spectral variation; trace one alone would not suffice. -/
  spread : 1 < Filter.liminf (squareMoment S) atTop

/-- The theorem's negative-moment assumption rules out every zero eigenvalue. This
restriction is in the asymptotic result, not the finite Gaussian likelihood itself.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (9)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The implication follows from the explicit infinite contribution at zero. -/
theorem Eligible.eigen_pos {S : Spectrum} (h : Eligible S) (n : ℕ) (i : Fin (n + 1)) :
    0 < S.eigen n i := by
  apply lt_of_le_of_ne (S.nonneg n i)
  intro hz
  obtain ⟨M, hM, hn⟩ := h.inverse
  have htop := inverseMoment_top_of_zero S n i hz.symm
  exact (not_le_of_gt hM) (htop ▸ hn n)

/-- `C₂+1` is the liminf of the squared-eigenvalue averages.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def lowerSpread (S : Spectrum) : ℝ :=
  (Filter.liminf (squareMoment S) atTop).toReal - 1

/-- `C₃` is the limsup of the squared-eigenvalue averages, not an asserted limit.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, below equation (10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def upperMoment (S : Spectrum) : ℝ := (Filter.limsup (squareMoment S) atTop).toReal

/-- `C₁` measures the smallest negative derivative on the limiting spectral interval.
The derivative at zero uses the nonnegative domain, as in the source.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (11)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def decline (S : Spectrum) (f : ℝ → ℝ) : ℝ :=
  sInf ((fun t => -derivWithin f (Ici 0) t) '' Icc 0 (maxLimit S).toReal)

/-- The data-generating spectral variances are positive, strictly decreasing and C¹
on the nonnegative domain, with strictly positive derivative lower bound in (11).

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
def VarianceLaw (S : Spectrum) (f : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 < f t) ∧ StrictAntiOn f (Ici 0) ∧ ContDiffOn ℝ 1 f (Ici 0) ∧
    0 < decline S f

/-- Joint data law after rotation. Each coordinate is centered normal with variance
`f(dᵢ)`, not with standard deviation `f(dᵢ)`. Rows need not be coupled across sizes.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Proposition 1 and Appendix B](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def sampleLaw (S : Spectrum) (f : ℝ → ℝ) (n : ℕ) :
    Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (f (S.eigen n i)).toNNReal

end Domains.Biology.StatisticalGenetics.NegativeGREML
