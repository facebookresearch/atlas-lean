/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
public import MathlibExt.Probability.Statistics.CovarianceMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatial covariance and admissible semivariograms

Second-order stationarity requires a constant mean and a covariance depending only on the lag
vector; isotropy is the separate requirement that the covariance depend only on lag length.
A semivariogram uses half the increment variance and is tested on zero-sum contrasts, not
on all coefficient vectors. An empirical lag bin averages squared differences over its
unordered observation pairs and has no value when it is empty.

Sources:
* Rasmussen and Williams, *Gaussian Processes for Machine Learning* (2006), §4.1, pp. 79–80,
  https://gaussianprocess.org/gpml/chapters/RW4.pdf.
* Dörr and Schlather, *Characterization Theorems for Pseudo-Variograms*, arXiv:2112.02595v1,
  §§1–2, https://arxiv.org/abs/2112.02595v1.
* Duke STA 444, Lecture 13, “Empirical Semivariogram”; *Experimental Variogram Tolerance
  Parameters*, “Choice of Directions,” “Choice of Lag Spacing” and “Lag Tolerance.”
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel (IsPosDefKernel)
open MathlibExt.Probability.Finance.PortfolioVariance
  (covMatrix portfolio_variance_eq_dotProduct_mulVec)

namespace Domains.EarthScience.SpatialSemivariogram

variable {Ω S : Type*} [MeasurableSpace Ω]

/-- The covariance kernel of a real field `Z`: the entry at two sites `s,t` is
`Cov(Z(s), Z(t))`.

Source: Rasmussen and Williams (2006),
<https://gaussianprocess.org/gpml/chapters/RW4.pdf>, §4.1. -/
noncomputable def covarianceKernel (μ : Measure Ω) (Z : S → Ω → ℝ) (s t : S) : ℝ :=
  covariance (Z s) (Z t) μ

/-- The covariance matrix on a finite list `s` of sites is the Gram matrix of the
covariance kernel, entry-for-entry.

Source: Rasmussen and Williams (2006),
<https://gaussianprocess.org/gpml/chapters/RW4.pdf>, §4.1. -/
theorem covarianceKernel_gram_eq_covMatrix (μ : Measure Ω) (Z : S → Ω → ℝ) {n : ℕ}
    (s : Fin n → S) : Matrix.of (fun i j => covarianceKernel μ Z (s i) (s j)) =
      covMatrix μ (Z ∘ s) := rfl

/-- The real covariance kernel is symmetric.

Source: Rasmussen and Williams (2006),
<https://gaussianprocess.org/gpml/chapters/RW4.pdf>, §4.1. -/
theorem covarianceKernel_comm (μ : Measure Ω) (Z : S → Ω → ℝ) (s t : S) :
    covarianceKernel μ Z s t = covarianceKernel μ Z t s := covariance_comm _ _

/-- For a real field of square-integrable random variables on a finite measure space,
every finite Gram matrix of the covariance kernel is positive semidefinite.

Source: Rasmussen and Williams (2006),
<https://gaussianprocess.org/gpml/chapters/RW4.pdf>, §4.1; Gaussianity is not needed. -/
theorem isPosDefKernel_covarianceKernel {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : S → Ω → ℝ} (hZ : ∀ s, MemLp (Z s) 2 μ) : IsPosDefKernel (covarianceKernel μ Z) := by
  intro n s
  rw [covarianceKernel_gram_eq_covMatrix]
  exact posSemidef_covariance_matrix (X := Z ∘ s) (fun i => hZ (s i))

/-- Second-order stationarity on a finite measure space: each level is square-integrable,
its integral is constant across sites, and `Cov(Z(s), Z(t))` depends only on the lag `t - s`,
through `Cov(Z(0), Z(t-s))`. The integrals are expectations on a probability space.

Source: Rasmussen and Williams (2006),
<https://gaussianprocess.org/gpml/chapters/RW4.pdf>, §4.1, footnote 2; Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §1. -/
structure IsSecondOrderStationary [AddCommGroup S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : S → Ω → ℝ) : Prop where
  memLp : ∀ s, MemLp (Z s) 2 μ
  mean_eq : ∀ s, (∫ ω, Z s ω ∂μ) = ∫ ω, Z 0 ω ∂μ
  covariance_eq : ∀ s t, covarianceKernel μ Z s t = covarianceKernel μ Z 0 (t - s)

/-- A lag covariance `C` is isotropic when equal-length lags have equal covariance.
For Euclidean locations the length is the Euclidean norm.

Source: Rasmussen and Williams (2006),
<https://gaussianprocess.org/gpml/chapters/RW4.pdf>, §4.1. -/
def IsIsotropic [SeminormedAddCommGroup S] (C : S → ℝ) : Prop :=
  ∀ h k, ‖h‖ = ‖k‖ → C h = C k

/-- The semivariogram evaluated at base site `s` and lag `h` is half the variance of
`Z(s+h) - Z(s)`. The full variogram in this convention is twice this value.

Source: Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §1, scalar case. -/
noncomputable def semivariogramAt [Add S] (μ : Measure Ω) (Z : S → Ω → ℝ) (s h : S) : ℝ :=
  variance (fun ω => Z (s + h) ω - Z s ω) μ / 2

/-- The semivariogram function at base site zero. It also gives the value at every
base site when the variance of increments depends only on the lag.

Source: Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §1, scalar case. -/
noncomputable def semivariogram [AddMonoid S] (μ : Measure Ω) (Z : S → Ω → ℝ) (h : S) : ℝ :=
  semivariogramAt μ Z 0 h

/-- On a finite measure space, the increments are square-integrable, have zero integral,
and have variance depending only on lag. No square integrability of the levels is required.
The zero integrals are zero means on a probability space.

Derived here: the centered convention is used for the semivariogram characterization.

Source: Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §1, scalar increment-variance convention. -/
structure HasCenteredLagIncrements [AddCommGroup S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : S → Ω → ℝ) : Prop where
  memLp : ∀ s h, MemLp (fun ω => Z (s + h) ω - Z s ω) 2 μ
  mean_zero : ∀ s h, (∫ ω, (Z (s + h) ω - Z s ω) ∂μ) = 0
  semivariogram_eq : ∀ s h, semivariogramAt μ Z s h = semivariogram μ Z h

/-- The quadratic form of a lag function on a finite list of sites and real coefficients.
For zero-sum coefficients this is the contrast used to test semivariograms.

Source: Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §2, scalar criterion. -/
noncomputable def contrastSum [Sub S] (γ : S → ℝ) {n : ℕ} (s : Fin n → S)
    (a : Fin n → ℝ) : ℝ := ∑ i, ∑ j, a i * a j * γ (s i - s j)

/-- Admissibility of a scalar semivariogram: zero at zero, even, and nonpositive quadratic
form for every finite zero-sum contrast. Lists of size zero or one impose no additional
constraint.

Source: Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §2, opening paragraph, scalar criterion. -/
def IsAdmissible [AddCommGroup S] (γ : S → ℝ) : Prop :=
  γ 0 = 0 ∧ (∀ h, γ (-h) = γ h) ∧
    ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → ℝ), ∑ i, a i = 0 → contrastSum γ s a ≤ 0

variable [AddCommGroup S]

/-- For a second-order stationary field of square-integrable random variables on a finite
measure space, the semivariogram at every base site is `C(0) - C(h)`, with
`C(h) = Cov(Z(0), Z(h))`.

Derived here by expanding the variance of the increment.

Source: Rasmussen and Williams (2006),
<https://gaussianprocess.org/gpml/chapters/RW4.pdf>, §4.1, stationarity; Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §1,
the scalar half-variance convention. -/
theorem semivariogramAt_eq_covariance_sub {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : S → Ω → ℝ} (hZ : IsSecondOrderStationary μ Z) (s h : S) :
    semivariogramAt μ Z s h = covarianceKernel μ Z 0 0 - covarianceKernel μ Z 0 h := by
  have hd (t : S) : variance (Z t) μ = covarianceKernel μ Z 0 0 := by
    rw [← covariance_self (hZ.memLp t).aemeasurable]
    change covarianceKernel μ Z t t = _
    simpa only [sub_self] using hZ.covariance_eq t t
  have hc : covariance (Z (s + h)) (Z s) μ = covarianceKernel μ Z 0 h := by
    change covarianceKernel μ Z (s + h) s = _
    rw [covarianceKernel_comm μ Z (s + h) s, hZ.covariance_eq]
    simp
  unfold semivariogramAt
  rw [variance_fun_sub (hZ.memLp (s + h)) (hZ.memLp s), hd, hd, hc]
  ring

/-- For a second-order stationary field on a finite measure space, the contrast of its
semivariogram with any real zero-sum coefficient list is minus the variance of the
same linear combination of site values.

Derived here from the stationary covariance identity and the existing covariance matrix
variance theorem.

Source: Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §2, the scalar contrast sign condition. -/
theorem contrastSum_semivariogram_eq_neg_variance {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : S → Ω → ℝ} (hZ : IsSecondOrderStationary μ Z) {n : ℕ} (s : Fin n → S)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) : contrastSum (semivariogram μ Z) s a =
      -variance (fun ω => ∑ i, a i * Z (s i) ω) μ := by
  have hg (i j : Fin n) : semivariogram μ Z (s i - s j) =
      covarianceKernel μ Z 0 0 - covarianceKernel μ Z (s i) (s j) := by
    rw [semivariogram, semivariogramAt_eq_covariance_sub hZ,
      ← hZ.covariance_eq (s j) (s i), covarianceKernel_comm μ Z (s j) (s i)]
  have hconst : ∑ i, ∑ j, a i * a j * covarianceKernel μ Z 0 0 = 0 := by
    have hz (i : Fin n) : ∑ j, a i * a j * covarianceKernel μ Z 0 0 = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ha, zero_mul, mul_zero]
    simp [hz]
  have hvar : variance (fun ω => ∑ i, a i * Z (s i) ω) μ =
      ∑ i, ∑ j, a i * a j * covarianceKernel μ Z (s i) (s j) := by
    have hv := portfolio_variance_eq_dotProduct_mulVec (R := Z ∘ s) (w := a)
      (fun i => hZ.memLp (s i))
    simp only [Function.comp_apply] at hv
    rw [hv]
    simp only [covMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply,
      covarianceKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold contrastSum
  simp_rw [hg, mul_sub, Finset.sum_sub_distrib, hconst, zero_sub, ← hvar]

/-- The nonnegative lag function `h ↦ |h|⁴` on the real line is not admissible.

Derived here: the sites `0,1,2` and zero-sum coefficients `1,-2,1` give contrast `24`.

Source: Dörr and Schlather,
<https://arxiv.org/abs/2112.02595v1>, §2, for the scalar contrast criterion only. -/
theorem abs_fourth_not_admissible : ¬ IsAdmissible (fun h : ℝ => |h| ^ 4) := by
  intro h
  have hsum : ∑ i, (![1, -2, 1] : Fin 3 → ℝ) i = 0 := by
    norm_num [Fin.sum_univ_succ]
  have he : contrastSum (fun h : ℝ => |h| ^ 4) ![0, 1, 2] ![1, -2, 1] = 24 := by
    norm_num [contrastSum, Fin.sum_univ_succ]
  have hc := h.2.2 3 ![0, 1, 2] ![1, -2, 1] hsum
  rw [he] at hc
  norm_num at hc

/-- An unordered pair of distinct observation indices.

Derived here: store the pair once, in increasing index order. -/
abbrev SitePair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- For a nonempty set of unordered pairs in a lag bin, compute half the average squared
observation difference. An empty bin has no estimate (`none`), not an estimate of zero.

Source: Duke STA 444, Lecture 13, “Empirical Semivariogram”; *Experimental Variogram
Tolerance Parameters*, “Choice of Directions,” “Choice of Lag Spacing” and “Lag Tolerance.” -/
noncomputable def binEstimate {n : ℕ} (z : Fin n → ℝ) (pairs : Finset (SitePair n)) : Option ℝ :=
  if pairs.Nonempty then
    some ((∑ p ∈ pairs, (z p.val.1 - z p.val.2) ^ 2) / (2 * (pairs.card : ℝ)))
  else none

/-- For locations `(0,0)`, `(1,0)`, `(0,1)` with values `2,4,8`, the horizontal and
vertical unit-lag pairs give estimates `2` and `18`; pooling the pairs gives `10`.

Derived here by evaluating the three bins; the other pair has displacement `(-1,1)`.

Source: Duke STA 444, Lecture 13, “Empirical Semivariogram,” for the estimator only. -/
theorem binEstimate_workedExample :
    let s : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]
    let z : Fin 3 → ℝ := ![2, 4, 8]
    let h : SitePair 3 := ⟨(0, 1), by decide⟩
    let v : SitePair 3 := ⟨(0, 2), by decide⟩
    s h.val.2 - s h.val.1 = (1, 0) ∧ s v.val.2 - s v.val.1 = (0, 1) ∧
      s 2 - s 1 = (-1, 1) ∧ binEstimate z {h} = some 2 ∧
      binEstimate z {v} = some 18 ∧ binEstimate z {h, v} = some 10 := by
  dsimp only
  have hne : (⟨(0, 1), by decide⟩ : SitePair 3) ≠ ⟨(0, 2), by decide⟩ := by decide
  norm_num [binEstimate, hne, Prod.sub_def, Finset.sum_insert, Finset.card_insert_of_notMem]

end Domains.EarthScience.SpatialSemivariogram
