/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Bayesian.SpikeSlab
public import CSLibExt.MachineLearning.Bayesian.NormalNormal
import MathlibExt.Probability.Moments.CovarianceMatrix
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr

/-!
# LDpred2-auto: architecture updates and predictive performance

A single-site update uses a residualized marginal summary, not a marginal estimate treated as an
independent observation. The extended model distinguishes allele-scale from standardized effects:
zero selection exponent removes frequency dependence on the allele scale; exponent minus one
recovers LDpred's original constant variance on standardized genotypes. The cross-chain statistic
estimates predictive performance; an individual draw need not be a squared correlation.
-/

@[expose] public section

namespace StatisticalGenetics.LDpred2Auto

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bayesian
open scoped ENNReal NNReal BigOperators Matrix

/-- For genotype standard deviation `S` and nonnegative variance parameter `σ2`, the variance
of a nonzero *standardized* effect is `σ2 (S²)^(α+1)`. The model assumes `S > 0` and `σ2 > 0`.
Sources: Privé, Albiñana, Arbel, Pasaniuc and Vilhjálmsson (2023), Methods, eq. (2),
doi:10.1016/j.ajhg.2023.10.010. -/
noncomputable def slabVariance (σ2 S : ℝ≥0) (α : ℝ) : ℝ≥0 := σ2 * (S ^ 2) ^ (α + 1)

/-- For `S > 0`, scaling a centered Gaussian allele effect of variance `σ2 (S²)^α` by `S`
gives the centered Gaussian with the standardized slab variance in eq. (2), for real `α`
and nonnegative `σ2` (including the point mass at zero when `σ2 = 0`).
Sources: Privé et al. (2023), Methods, eq. (2), doi:10.1016/j.ajhg.2023.10.010. -/
theorem scaled_slab_law (σ2 S : ℝ≥0) (hS : S ≠ 0) (α : ℝ) :
    (gaussianReal 0 (σ2 * (S ^ 2) ^ α)).map (fun γ => (S : ℝ) * γ) =
      gaussianReal 0 (slabVariance σ2 S α) := by
  rw [gaussianReal_map_const_mul, mul_zero, slabVariance, NNReal.rpow_add_one (pow_ne_zero 2 hS)]
  congr 1
  change S ^ 2 * (σ2 * (S ^ 2) ^ α) = σ2 * ((S ^ 2) ^ α * S ^ 2)
  ring

/-- At `α = 0` the allele-scale slab variance is `σ2` and the standardized slab variance is
`σ2 S²`, for any nonnegative `S, σ2`. Thus frequency independence here is on the allele scale.
Sources: derived from Privé et al. (2023), Methods, eq. (2), doi:10.1016/j.ajhg.2023.10.010. -/
theorem neutral_variances (σ2 S : ℝ≥0) :
    σ2 * (S ^ 2) ^ (0 : ℝ) = σ2 ∧ slabVariance σ2 S 0 = σ2 * S ^ 2 := by
  simp [slabVariance]

/-- For `M` markers, causal fraction `p` and heritability `h2`, setting `α = -1` and
`σ2 = h2/(M p)` makes the standardized slab variance `h2/(M p)` for every genotype SD `S`.
The formula is total on nonnegative inputs; the original model uses `M > 0`, `0 < p ≤ 1`.
Sources: Privé et al. (2023), Methods, eqs. (1)–(2), doi:10.1016/j.ajhg.2023.10.010. -/
theorem original_slabVariance (M : ℕ) (p h2 S : ℝ≥0) :
    slabVariance (h2 / (M * p)) S (-1) = h2 / (M * p) := by simp [slabVariance]

/-- For `M` markers, marginal summaries `b`, current standardized effects `β`, and the LD
correlation matrix `R`, the single-marker residual is `bⱼ - ∑_{k ≠ j} βₖ Rₖⱼ`.
The expression also makes sense for arbitrary real matrices.
Sources: Privé, Arbel and Vilhjálmsson (2020), §3.5, eq. (5),
doi:10.1093/bioinformatics/btaa1029. -/
noncomputable def residual {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (b β : Fin M → ℝ)
    (j : Fin M) : ℝ := b j - ∑ k ∈ Finset.univ.erase j, β k * R k j

/-- For coordinate residual `z`, prior inclusion weight `p`, standardized slab variance `a` and
noise variance `v`, the unrestricted Gibbs proposal is zero with probability `1-q` and otherwise
Gaussian with mean `az/(a+v)` and variance `av/(a+v)`. Here `q` is the inclusion weight at `z`.
The model uses `0 < p ≤ 1`, `a,v > 0`, `a = slabVariance σ2 S α`, `v = 1/n`, and `z = residual`.
Sources: Privé et al. (2020), §3.5, eqs. (5)–(7), doi:10.1093/bioinformatics/btaa1029;
Privé et al. (2023), Methods, eq. (2), doi:10.1016/j.ajhg.2023.10.010. -/
noncomputable def coordinateLaw (p : ℝ) (a v : ℝ≥0) (z : ℝ) : Measure ℝ :=
  SpikeSlab.mixture (SpikeSlab.inclusion p a v z) 0
    (gaussianReal (normalPostMean 0 a v z) (normalPostVar a v))

/-- For `0 ≤ p ≤ 1`, any nonnegative variances `a,v`, and real residual `z`, the coordinate
update has total mass one; this assertion also covers zero variances under totalized division.
Sources: derived from Privé et al. (2020), §3.5, eq. (7), doi:10.1093/bioinformatics/btaa1029. -/
theorem coordinateLaw_probability {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a v : ℝ≥0) (z : ℝ) :
    IsProbabilityMeasure (coordinateLaw p a v z) :=
  let h := SpikeSlab.inclusion_mem_Icc hp hp' a v z
  SpikeSlab.isProbabilityMeasure_mixture _ _ h.1 h.2

private theorem weightedGaussian (a v : ℝ≥0) (ha : a ≠ 0) (hv : v ≠ 0) (z : ℝ) :
    (gaussianReal 0 a).withDensity (fun θ => gaussianPDF θ v z) =
      gaussianPDF 0 (a + v) z • gaussianReal (normalPostMean 0 a v z) (normalPostVar a v) := by
  let L := fun θ => gaussianPDF θ v z
  let m := normalPostMean 0 a v z
  let w := normalPostVar a v
  have hmeas : Measurable L := by
    change Measurable ((fun t : ℝ × ℝ≥0 × ℝ => gaussianPDF t.1 t.2.1 t.2.2) ∘
      (fun θ : ℝ => (θ, v, z)))
    exact measurable_uncurry_gaussianPDF.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  calc
    (gaussianReal 0 a).withDensity L = (volume.withDensity (gaussianPDF 0 a)).withDensity L :=
      congrArg (fun μ : Measure ℝ => μ.withDensity L) (gaussianReal_of_var_ne_zero 0 ha)
    _ = volume.withDensity (gaussianPDF 0 a * L) :=
      (withDensity_mul volume (measurable_gaussianPDF 0 a) hmeas).symm
    _ = volume.withDensity (gaussianPDF 0 (a + v) z • gaussianPDF m w) :=
      withDensity_congr_ae (Filter.Eventually.of_forall fun θ =>
        gaussianPDF_mul_gaussianPDF 0 ha hv θ z)
    _ = gaussianPDF 0 (a + v) z • volume.withDensity (gaussianPDF m w) :=
      withDensity_smul _ (measurable_gaussianPDF m w)
    _ = gaussianPDF 0 (a + v) z • gaussianReal m w :=
      congrArg (fun μ : Measure ℝ => gaussianPDF 0 (a + v) z • μ)
        (gaussianReal_of_var_ne_zero m (normalPostVar_ne_zero ha hv)).symm

/-- For `0 < p ≤ 1`, positive prior slab and noise variances `a,v` and real residual `z`,
weighting the prior by the likelihood `φ(z; θ,v)` gives the marginal density at `z` times the
coordinate update as measures. Thus the update normalizes Bayes' rule on *all* measurable sets,
including the atom at zero, rather than just completing the square on the slab.
Sources: derived from Privé et al. (2020), §3.5, eqs. (6)–(7),
doi:10.1093/bioinformatics/btaa1029. -/
theorem coordinateLaw_bayes {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {a v : ℝ≥0}
    (ha : a ≠ 0) (hv : v ≠ 0) (z : ℝ) :
    (SpikeSlab.mixture p 0 (gaussianReal 0 a)).withDensity (fun θ => gaussianPDF θ v z) =
      ENNReal.ofReal (p * gaussianPDFReal 0 (a + v) z + (1 - p) * gaussianPDFReal 0 v z) •
        coordinateLaw p a v z := by
  have hpos := gaussianPDFReal_pos 0 (a + v) z (by positivity)
  unfold coordinateLaw SpikeSlab.inclusion
  exact SpikeSlab.withDensity_mixture (s := (0 : ℝ)) (ν := gaussianReal 0 a)
    (ν' := gaussianReal (normalPostMean 0 a v z) (normalPostVar a v))
    (L := fun θ => gaussianPDF θ v z) (a := gaussianPDFReal 0 (a + v) z)
    (b := gaussianPDFReal 0 v z) hp.le hp'
    (add_pos_of_pos_of_nonneg (mul_pos hp hpos)
      (mul_nonneg (sub_nonneg.mpr hp') (gaussianPDFReal_nonneg 0 v z)))
    (weightedGaussian a v ha hv z) rfl

/-- At marker `j` among `M`, use its effective sample size `n > 0`, genotype SD `S`, selection
exponent `α`, variance scale `σ2`, prior inclusion probability `p`, LD matrix `R`, current
standardized effects `β`, and marginal summaries `b`. The next effect has the single-site mixture
law with residual `bⱼ - ∑_{k ≠ j} βₖ Rₖⱼ`, slab variance `σ2 (S²)^(α+1)` and noise variance
`1/n`. This is the unrestricted Gibbs transition (`allow_jump_sign = TRUE`). In no-sign-jump mode
an opposite-sign proposal is instead set to zero, not resampled. In the statistical model
`0 < p ≤ 1`, `S,σ2 > 0`, and `R` is the effective correlation matrix used for the residual.
Sources: Privé et al. (2020), §3.5, eqs. (5)–(7), doi:10.1093/bioinformatics/btaa1029;
Privé et al. (2023), Methods, eq. (2) and sign-jump option, doi:10.1016/j.ajhg.2023.10.010. -/
noncomputable def siteUpdate {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (b β : Fin M → ℝ)
    (j : Fin M) (p : ℝ) (σ2 S : ℝ≥0) (α : ℝ) (n : {s : ℝ≥0 // 0 < s}) : Measure ℝ :=
  coordinateLaw p (slabVariance σ2 S α) n.val⁻¹ (residual R b β j)

/-- If `0 ≤ p ≤ 1`, the prior slab variance `a` and noise variance `v` are positive, and `z` is
real, the probability of a nonzero effect under the *unrestricted* Gibbs transition equals the
Gaussian inclusion weight. The continuous posterior slab contributes no atom at zero. This is not
the probability after no-sign-jump filtering, which moves sign-flipping mass to zero.
Sources: derived from Privé et al. (2020), §3.5, eqs. (6)–(7),
doi:10.1093/bioinformatics/btaa1029. -/
theorem coordinateLaw_nonzero {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {a v : ℝ≥0}
    (ha : a ≠ 0) (hv : v ≠ 0) (z : ℝ) :
    (coordinateLaw p a v z).real ({0}ᶜ : Set ℝ) = SpikeSlab.inclusion p a v z := by
  let _ : NullSingletonClass (gaussianReal (normalPostMean 0 a v z) (normalPostVar a v)) :=
    nullSingletonClass_gaussianReal (normalPostVar_ne_zero ha hv)
  simp [Measure.real, coordinateLaw, SpikeSlab.mixture, smul_apply,
    measure_compl (measurableSet_singleton (0 : ℝ)), ENNReal.toReal_ofReal
      (SpikeSlab.inclusion_mem_Icc hp hp' a v z).1]

/-- For standardized effect vectors `u,w` and LD matrix `R`, the two-chain predictive statistic
is `uᵀ R w`; using the same draw twice gives the per-iteration heritability estimate. Restricting
both vectors and the matrix to the same block gives its local estimate. The expression is defined
for every finite real square matrix; its predictive interpretation uses separate posterior draws
and a target population of the same ancestry, not a pointwise identity with a squared correlation.
Sources: Privé et al. (2023), Methods, “Inference of predictive performance r²” and “Optional
extended model and inference with LDpred2-auto”, doi:10.1016/j.ajhg.2023.10.010. -/
noncomputable def ldProduct {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (u w : ι → ℝ) : ℝ :=
  u ⬝ᵥ (R *ᵥ w)

private theorem ldProduct_sum {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (u w : ι → ℝ) :
    ldProduct R u w = ∑ i, ∑ j, R i j * (u i * w j) := by
  simp only [ldProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For finitely many square-integrable genotypes `Xᵢ` on a probability space, if `Rᵢⱼ`
is their covariance, the variance of the genetic predictor `∑ βᵢ Xᵢ` is `βᵀ R β`. In the
paper the genotypes are standardized, so their covariance is LD correlation. The identity also
holds for nonstandardized genotypes when `R` denotes covariance.
Sources: Privé et al. (2023), Methods, “Optional extended model and inference with LDpred2-auto”,
doi:10.1016/j.ajhg.2023.10.010; covariance calculation derived here. -/
theorem predictor_variance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (R : Matrix ι ι ℝ) (hR : ∀ i j, covariance (X i) (X j) μ = R i j) (β : ι → ℝ) :
    variance (fun ω => ∑ i, β i * X i ω) μ = ldProduct R β β := by
  have hcov : CDIS.covMatrix X μ = R := Matrix.ext fun i j => hR i j
  simpa only [ldProduct, hcov] using (CDIS.dotProduct_covMatrix_mulVec hX β).symm

/-- For two finite vectors of square-integrable coordinates under a measure `μ`, suppose each
coordinate of one is independent of each coordinate of the other, and both coordinate integrals
equal `m`. The integral of their cross-chain statistic is `mᵀ R m` for any fixed real matrix `R`.
For a posterior probability law this is an expectation, not exact out-of-sample performance.
Sources: Privé et al. (2023), Methods, “Inference of predictive performance r²”,
doi:10.1016/j.ajhg.2023.10.010. -/
theorem expected_cross_chain {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (R : Matrix ι ι ℝ) (U W : ι → Ω → ℝ) (m : ι → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (hW : ∀ j, MemLp (W j) 2 μ)
    (hind : ∀ i j, IndepFun (U i) (W j) μ) (hmU : ∀ i, ∫ ω, U i ω ∂μ = m i)
    (hmW : ∀ j, ∫ ω, W j ω ∂μ = m j) :
    ∫ ω, ldProduct R (fun i => U i ω) (fun j => W j ω) ∂μ = ldProduct R m m := by
  simp only [ldProduct_sum]
  have hint (i j : ι) : Integrable (fun ω => R i j * (U i ω * W j ω)) μ :=
    ((hU i).integrable_mul (hW j)).const_mul (R i j)
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hint i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (hind i j).integral_fun_mul_eq_mul_integral
    (hU i).aestronglyMeasurable (hW j).aestronglyMeasurable, hmU, hmW]

/-- The equal-tailed empirical 95% predictive interval from `K+1` retained pairs `Uₜ,Wₜ` of
standardized effect draws on a finite marker set and the effective LD matrix `R`. The inputs
index the chosen cross-chain pairs (including repetitions), not just a single pair of chains.
Sort their products `Uₜᵀ R Wₜ`. For `q = 1/40, 39/40`, linearly interpolate at zero-based rank
`K q` between consecutive order statistics (R type 7). A single pair gives a point interval;
negative products are retained. This is a posterior summary, not an exact coverage guarantee.
Sources: Privé et al. (2023), “Inference of predictive performance r²” and Figure 5,
doi:10.1016/j.ajhg.2023.10.010; accompanying `paper-infer` analysis, `code/run-ldpred2-ukbb.R`,
lines 121–130 and 185–186 (default `stats::quantile`). -/
noncomputable def predictiveInterval {ι : Type*} [Fintype ι] {K : ℕ} (R : Matrix ι ι ℝ)
    (U W : Fin (K + 1) → ι → ℝ) : ℝ × ℝ :=
  let x := fun t => ldProduct R (U t) (W t)
  let sorted := x ∘ Tuple.sort x
  let atRank := fun i : ℕ => sorted ⟨min i K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let endpoint := fun k : ℕ =>
    let h := k * K
    let i := h / 40
    let w := ((h % 40 : ℕ) : ℝ) / 40
    (1 - w) * atRank i + w * atRank (i + 1)
  (endpoint 1, endpoint 39)

/-- For a vector `β` of `M` standardized effects, put `c = #{j : βⱼ ≠ 0}`. With positive
average LD score `ℓ`, the next polygenicity draw has the law `Beta(1+c/ℓ, 1+(M-c)/ℓ)`.
Sources: Privé et al. (2023), Methods, paragraph after eq. (1), doi:10.1016/j.ajhg.2023.10.010. -/
noncomputable def polygenicityLaw {M : ℕ} (β : Fin M → ℝ) (ℓ : ℝ) : Measure ℝ :=
  let c := (Finset.univ.filter (fun j => β j ≠ 0)).card
  betaMeasure (1 + c / ℓ) (1 + ((M - c : ℕ) : ℝ) / ℓ)

/-- For `M` effects of any real values and positive average LD score, the adjusted beta draw for
polygenicity is a probability law, including iterations with no nonzero effects or with all nonzero.
Sources: derived from Privé et al. (2023), Methods, paragraph after eq. (1),
doi:10.1016/j.ajhg.2023.10.010. -/
theorem polygenicityLaw_probability {M : ℕ} (β : Fin M → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (polygenicityLaw β ℓ) := by
  unfold polygenicityLaw
  apply isProbabilityMeasureBeta <;> positivity

/-- Mean LD score of the selected `M × M` correlation submatrix `R`: sum every squared entry,
including the diagonal, and divide by `M` (not `M²`). For `M = 0` this totalized formula is zero.
Sources: Privé et al. (2023), Methods, after eq. (1), doi:10.1016/j.ajhg.2023.10.010;
`bigsnpr`, `R/LDpred2.R` and `src/ld-scores-sfbm.cpp` (selected columns and rows). -/
noncomputable def meanLDScore {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  (∑ j, ∑ k, R k j ^ 2) / M

/-- For a nonempty square real matrix with unit diagonal, its mean LD score is at least one.
No symmetry or definiteness is necessary for this bound.
Sources: derived here from the LD-score sum of squares used by Privé et al. (2023), Methods,
doi:10.1016/j.ajhg.2023.10.010. -/
theorem one_le_meanLDScore {M : ℕ} (hM : 0 < M) (R : Matrix (Fin M) (Fin M) ℝ)
    (hR : ∀ j, R j j = 1) : 1 ≤ meanLDScore R := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)).2
  rw [one_mul]
  calc
    (M : ℝ) = ∑ _ : Fin M, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      calc
        (1 : ℝ) = R j j ^ 2 := by rw [hR]; norm_num
        _ ≤ ∑ k, R k j ^ 2 := Finset.single_le_sum (fun k _ => sq_nonneg (R k j))
          (Finset.mem_univ j)

/-- For a nonempty selected correlation submatrix `R`, the unclamped polygenicity draw is
`Beta(1+c/ℓ, 1+(M-c)/ℓ)`, where `c` counts nonzero effects in `β` and `ℓ` is the mean LD score
of `R`. This takes the input LD matrix, before any separate shrinkage used in effect updating;
it specifies the beta draw *before* optional clamping to probability bounds. The expression is
total for arbitrary real matrices; a nonempty unit diagonal ensures `ℓ ≥ 1`.
Sources: Privé et al. (2023), Methods, paragraph after eq. (1), doi:10.1016/j.ajhg.2023.10.010;
`bigsnpr`, `R/LDpred2.R` and `src/ldpred2-auto.cpp` (beta draw and clamping). -/
noncomputable def polygenicityUpdate {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ)
    (β : Fin M → ℝ) : Measure ℝ := polygenicityLaw β (meanLDScore R)

/-- With `C = {j : βⱼ ≠ 0}` among `M` current markers, choose a function `C → C` uniformly
from all such functions. Its values are the bootstrap resample: one independent uniform choice
per index, with replacement. For `C` empty this is the point mass on the empty resample.
Sources: Privé et al. (2023), Methods, resampling paragraph after eq. (2),
doi:10.1016/j.ajhg.2023.10.010. -/
noncomputable def resampleLaw {M : ℕ} (β : Fin M → ℝ) :
    Measure ({j // β j ≠ 0} → {j // β j ≠ 0}) := Measure.uniformOfFinset Finset.univ

/-- Given current effects `β` at `M` markers, positive genotype SDs `S`, and positive preceding
variance `old`, a bootstrap resample is a function from the nonzero indices to themselves, one
uniform draw with replacement for each such index. For the supplied resample `draw`, the pair
`(α,σ2)` is a fit if it belongs to the default box `[-1.5,0.5] × [old/2,2 old]` and maximizes
the product of the centered Gaussian densities of the drawn allele effects `βⱼ/Sⱼ`, with
variances `σ2 (Sⱼ²)^α`. Repetitions contribute separate factors. This defines the conditional
optimization problem, not a claim that a fit is unique. Positive `S` and `old` are encoded in the
inputs; with no active index the empty product equals one.
Sources: Privé et al. (2023), Methods, paragraph following eq. (2),
doi:10.1016/j.ajhg.2023.10.010. -/
noncomputable def IsArchitectureFit {M : ℕ} (β : Fin M → ℝ) (S : Fin M → {s : ℝ≥0 // 0 < s})
    (old : {s : ℝ≥0 // 0 < s}) (draw : {j // β j ≠ 0} → {j // β j ≠ 0})
    (fit : ℝ × ℝ≥0) : Prop :=
  let box := Set.Icc (-(3 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (old.val / 2) (2 * old.val)
  fit ∈ box ∧ IsMaxOn (fun q : ℝ × ℝ≥0 => ∏ i : {j // β j ≠ 0},
    let j := (draw i).val
    gaussianPDFReal 0 (q.2 * ((S j).val ^ 2) ^ q.1) (β j / ((S j).val : ℝ))) box fit

/-- For `K > 0` retained draws of `M` effects, the empirical inclusion frequency at `j` is the
number of draws with `βⱼ ≠ 0` divided by `K`. It estimates a posterior probability; it need not
equal the single-site conditional inclusion weight for any fixed residual.
The empty-draw value is zero by totalized division.
Sources: Privé et al. (2023), Methods and Results on per-variant posterior inclusion probabilities,
doi:10.1016/j.ajhg.2023.10.010; the empirical indicator average is specified here. -/
noncomputable def inclusionFrequency {K M : ℕ} (β : Fin K → Fin M → ℝ) (j : Fin M) : ℝ :=
  ((Finset.univ.filter (fun t => β t j ≠ 0)).card : ℝ) / K

/-- The reported PIP for one marker across `K+1` post-burn-in iterations: average the Gaussian
conditional inclusion weights computed from each iteration's prior `pₜ`, standardized slab
variance `aₜ` and residual `zₜ`, with the marker's noise variance `v`. The model has `pₜ ∈ (0,1]`
and positive variances. The implementation accumulates every post-burn-in weight *before* the
optional no-sign-jump rejection, independently of the thinning used to store effect draws.
This Rao–Blackwellized summary is distinct from the realized nonzero frequency.
Sources: Privé et al. (2023), doi:10.1016/j.ajhg.2023.10.010; `bigsnpr`, `src/ldpred2-auto.cpp`,
revision `3585b48e1be4d868a06e093ae22aac5be8a6e291`, lines 121–148 and 194–197 (`postp_est`). -/
noncomputable def reportedPIP {K : ℕ} (p : Fin (K + 1) → ℝ) (a : Fin (K + 1) → ℝ≥0)
    (v : ℝ≥0) (z : Fin (K + 1) → ℝ) : ℝ :=
  (∑ t, SpikeSlab.inclusion (p t) (a t) v (z t)) / ((K + 1 : ℕ) : ℝ)

/-- For any nonempty retained sample and prior weights in `[0,1]`, the reported PIP lies in
`[0,1]`, for nonnegative variances and arbitrary residuals, even under totalized division.
Sources: derived here from the per-iteration Gaussian inclusion weights of Privé et al. (2020),
§3.5, eq. (6), doi:10.1093/bioinformatics/btaa1029, and the `postp_est` average in `bigsnpr`. -/
theorem reportedPIP_mem_Icc {K : ℕ} (p : Fin (K + 1) → ℝ) (hp : ∀ t, p t ∈ Set.Icc 0 1)
    (a : Fin (K + 1) → ℝ≥0) (v : ℝ≥0) (z : Fin (K + 1) → ℝ) :
    reportedPIP p a v z ∈ Set.Icc (0 : ℝ) 1 := by
  have h t := SpikeSlab.inclusion_mem_Icc (hp t).1 (hp t).2 (a t) v (z t)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun t _ => (h t).1) (by positivity)
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))).2
    rw [one_mul]
    calc
      _ ≤ ∑ _ : Fin (K + 1), (1 : ℝ) := Finset.sum_le_sum fun t _ => (h t).2
      _ = _ := by simp

end StatisticalGenetics.LDpred2Auto
