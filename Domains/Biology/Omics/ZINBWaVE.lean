/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# ZINB-WaVE count law and intercepts

For real inverse dispersion `θ > 0`, negative-binomial mean `μ ≥ 0`, and dropout probability
`p ∈ [0,1]`, an independent Bernoulli gate replaces a count by zero. At `0 < p < 1`, both dropout
and a retained negative-binomial zero contribute to the observed zero probability. Conditional on
the finite real design and parameters, entries of the count array are independent. The regressions
share a factor matrix, not their loadings. With nonnegative weights and at least two genes, the
penalty omits coefficient rows marked as intercepts of constant-one design columns and uses the
sample variance of gene log inverse dispersions (denominator `J − 1`). When both intercepts are
marked, opposite shifts between them preserve the objective; this does not identify the factors.

Source: Risso et al., *A general and flexible method for signal extraction from single-cell
RNA-seq data* (2018), https://doi.org/10.1038/s41467-017-02554-5, Methods, equations (1)–(5)
and the following penalty display.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ZINBWaVE

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval Matrix

/-- For positive real size and nonnegative mean, the canonical negative-binomial atom at a natural
count is the gamma-ratio formula of Risso et al., equation (1), including count zero. -/
theorem nb_atom_gamma {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (k : ℕ) :
    (negBinomialMeasure θ μ).real {k} =
      Real.Gamma (θ + k) / (Real.Gamma (k + 1) * Real.Gamma θ) *
        (θ / (θ + μ)) ^ θ * (μ / (θ + μ)) ^ k := by
  rw [negBinomialMeasure_real_singleton hθ hμ, negBinomialReal,
    ProbabilityTheory.Gamma_add_nat_eq hθ, Real.Gamma_nat_eq_factorial]
  field_simp [(Real.Gamma_pos_of_pos hθ).ne']

/-- Push the product of a Bernoulli dropout gate `p ∈ [0,1]` and the canonical count measure
through the observation map. This is a probability law for real size `θ > 0` and mean `μ ≥ 0`. -/
def observedLaw (p : I) (θ μ : ℝ) : Measure ℕ :=
  ((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map
    (fun z : Bool × ℕ => if z.1 then 0 else z.2)

/-- At positive real size and nonnegative mean, the independent Bernoulli gate with probability
`p ∈ [0,1]` mixes a point mass at zero with the entire negative-binomial law. -/
theorem observedLaw_eq_mixture (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    observedLaw p θ μ = unitInterval.toNNReal p • Measure.dirac 0 +
      unitInterval.toNNReal (σ p) • negBinomialMeasure θ μ := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  let f := fun z : Bool × ℕ => if z.1 then 0 else z.2
  have hf : Measurable f := measurable_of_countable _
  change (((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map f) = _
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.dirac_prod,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left,
    Measure.map_map hf measurable_prodMk_left]
  change _ • (negBinomialMeasure θ μ).map (fun _ => 0) +
    _ • (negBinomialMeasure θ μ).map id = _
  simp

/-- The observed count is a probability law for every gate in `[0,1]`, positive real size,
and nonnegative negative-binomial mean. -/
theorem observedLaw_probability (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    IsProbabilityMeasure (observedLaw p θ μ) := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  unfold observedLaw
  infer_instance

/-- For positive real size, nonnegative NB mean and `p ∈ [0,1]`, the observed singleton mass is
the structural-zero contribution plus the untruncated negative-binomial contribution. -/
theorem observedLaw_atom (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (k : ℕ) :
    (observedLaw p θ μ).real {k} = (if k = 0 then (p : ℝ) else 0) +
      (1 - (p : ℝ)) * negBinomialReal θ μ k := by
  have := isProbabilityMeasure_negBinomialMeasure hθ hμ
  rw [observedLaw_eq_mixture p hθ hμ, measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, negBinomialMeasure_real_singleton hθ hμ]
  cases k <;> simp [measureReal_def, unitInterval.coe_symm_eq]

/-- For positive real size, nonnegative NB mean and `p ∈ [0,1]`, the observed zero mass is the
sum of the dropout and retained NB zero masses. Both are positive when `0 < p < 1`; the former
vanishes at `p = 0` and the latter at `p = 1`. -/
theorem observedLaw_zero_atom (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (observedLaw p θ μ).real {0} = (p : ℝ) + (1 - (p : ℝ)) * (θ / (θ + μ)) ^ θ := by
  simp [observedLaw_atom p hθ hμ, negBinomialReal_zero]

/-- At positive real size, nonnegative NB mean and dropout probability `p < 1` in `[0,1]`,
the observed zero is strictly more probable than dropout because the retained NB can be zero. -/
theorem dropout_lt_zero_atom (p : I) (hp : (p : ℝ) < 1) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (p : ℝ) < (observedLaw p θ μ).real {0} := by
  rw [observedLaw_zero_atom p hθ hμ]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp)
    (Real.rpow_pos_of_pos (div_pos hθ (add_pos_of_pos_of_nonneg hθ hμ)) _))

/-- With positive real size and nonnegative NB mean, no dropout leaves the NB law unchanged. -/
theorem observedLaw_no_dropout {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    observedLaw 0 θ μ = negBinomialMeasure θ μ := by simp [observedLaw_eq_mixture _ hθ hμ]

/-- With positive real size and nonnegative NB mean, certain dropout always returns zero. -/
theorem observedLaw_certain_dropout {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    observedLaw 1 θ μ = Measure.dirac 0 := by simp [observedLaw_eq_mixture _ hθ hμ]

/-- At zero NB mean and positive real size, any dropout probability in `[0,1]` gives only zeros. -/
theorem observedLaw_zero_mean (p : I) {θ : ℝ} (hθ : 0 < θ) :
    observedLaw p θ 0 = Measure.dirac 0 := by
  have h : negBinomialMeasure θ 0 = Measure.dirac 0 := by
    apply Measure.ext_of_singleton
    intro k
    rw [negBinomialMeasure_singleton, negBinomialReal_mean_zero hθ]
    cases k <;> simp
  simp [observedLaw_eq_mixture p hθ le_rfl, h, ← add_smul]

private theorem nb_moment {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) {f : ℕ → ℝ} {m : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hs : HasSum (fun k => f k * negBinomialReal θ μ k) m) :
    Integrable f (negBinomialMeasure θ μ) ∧ (∫ k, f k ∂negBinomialMeasure θ μ) = m := by
  have hn (k : ℕ) := negBinomialReal_nonneg hθ hμ k
  have hsum : Summable (fun k : ℕ => (ENNReal.ofReal (negBinomialReal θ μ k)).toReal * ‖f k‖) := by
    simpa only [ENNReal.toReal_ofReal (hn _), Real.norm_of_nonneg (hf _), mul_comm]
      using hs.summable
  refine ⟨integrable_sum_dirac (x := id) (fun _ => ENNReal.ofReal_ne_top) hsum, ?_⟩
  refine (hasSum_integral_sum_dirac (f := f) (x := id) (fun _ => ENNReal.ofReal_ne_top)
    hsum).unique ?_
  simpa only [id_eq, ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm] using hs

private theorem observed_moment (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) {f : ℕ → ℝ} {m : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hz : f 0 = 0) (hs : HasSum (fun k => f k * negBinomialReal θ μ k) m) :
    Integrable f (observedLaw p θ μ) ∧ (∫ k, f k ∂observedLaw p θ μ) = (1 - (p : ℝ)) * m := by
  obtain ⟨hi, he⟩ := nb_moment hθ hμ hf hs
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  rw [observedLaw_eq_mixture p hθ hμ]
  refine ⟨hd.smul_measure_nnreal.add_measure hi.smul_measure_nnreal, ?_⟩
  rw [integral_add_measure hd.smul_measure_nnreal hi.smul_measure_nnreal]
  simp [integral_smul_nnreal_measure, he, hz, NNReal.smul_def, unitInterval.coe_symm_eq]

/-- The expectation under the observed count law is the retained fraction times the NB mean:
`p ∈ [0,1]`, real inverse dispersion `θ > 0`, and `μ ≥ 0`. -/
theorem observedLaw_mean (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    (∫ k, (k : ℝ) ∂observedLaw p θ μ) = (1 - (p : ℝ)) * μ :=
  (observed_moment p hθ hμ (fun k => Nat.cast_nonneg k) (by simp)
    (hasSum_mul_negBinomialReal hθ hμ)).2

/-- For gate `p ∈ [0,1]`, positive real size `θ` and NB mean `μ ≥ 0`, the observed variance is
`(1−p)(μ+μ²/θ) + p(1−p)μ²`. Either term can vanish. -/
theorem observedLaw_variance (p : I) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    variance (fun k : ℕ => (k : ℝ)) (observedLaw p θ μ) =
      (1 - (p : ℝ)) * (μ + μ ^ 2 / θ) + p * (1 - p) * μ ^ 2 := by
  have := observedLaw_probability p hθ hμ
  obtain ⟨hi, he⟩ := observed_moment p hθ hμ (fun k : ℕ => sq_nonneg (k : ℝ))
    (by simp) (hasSum_sq_negBinomialReal hθ hμ)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi), observedLaw_mean p hθ hμ]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂observedLaw p θ μ) - _ = _
  rw [he]
  ring

/-- Finite real design matrices for the cell and gene covariates. Each optionally marked
unpenalized intercept column must consist of ones; an unmarked constant column is not exempt. -/
structure Design (n J M L : ℕ) where
  X : Matrix (Fin n) (Fin M) ℝ
  V : Matrix (Fin J) (Fin L) ℝ
  xIntercept : Option (Fin M)
  vIntercept : Option (Fin L)
  x_ones : ∀ a, xIntercept = some a → ∀ i, X i a = 1
  v_ones : ∀ b, vIntercept = some b → ∀ j, V j b = 1

/-- Coefficients, latent loadings and offsets for one real `n × J` predictor, with `M` cell
covariates, `L` gene covariates and `K` shared factors. -/
structure Channel (n J M L K : ℕ) where
  beta : Matrix (Fin M) (Fin J) ℝ
  gamma : Matrix (Fin L) (Fin n) ℝ
  alpha : Matrix (Fin K) (Fin J) ℝ
  offset : Matrix (Fin n) (Fin J) ℝ

/-- Two real channels, one shared `n × K` factor matrix and one real log inverse dispersion per
gene. The channels carry their respective offsets; all laws below condition on these inputs. -/
structure Parameters (n J M L K : ℕ) where
  W : Matrix (Fin n) (Fin K) ℝ
  nb : Channel n J M L K
  zi : Channel n J M L K
  zeta : Fin J → ℝ

/-- The `n × J` real linear predictor for one channel, with the gene-covariate term transposed. -/
def Channel.predictor {n J M L K : ℕ} (C : Channel n J M L K) (D : Design n J M L)
    (W : Matrix (Fin n) (Fin K) ℝ) : Matrix (Fin n) (Fin J) ℝ :=
  D.X * C.beta + (D.V * C.gamma)ᵀ + W * C.alpha + C.offset

namespace Parameters

/-- NB component mean for a cell and gene, the exponential of their NB predictor; it does not
include dropout. All design entries, coefficients, factors and offsets are finite reals. -/
def mean {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) : ℝ :=
  Real.exp (P.nb.predictor D P.W i j)

/-- Structural dropout probability for a cell and gene, the inverse logit of their finite real
ZI predictor, not the probability of an observed zero. -/
def gate {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) : I :=
  unitInterval.sigmoid (P.zi.predictor D P.W i j)

/-- Real inverse dispersion at a gene is the exponential of its finite log inverse dispersion. -/
def size {n J M L K : ℕ} (P : Parameters n J M L K) (j : Fin J) : ℝ := Real.exp (P.zeta j)

/-- Finite real predictors give positive NB mean and size and a dropout probability strictly
between zero and one at each cell and gene. -/
theorem parameter_bounds {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) :
    0 < P.mean D i j ∧ 0 < (P.gate D i j : ℝ) ∧ (P.gate D i j : ℝ) < 1 ∧ 0 < P.size j :=
  ⟨Real.exp_pos _, Real.sigmoid_pos _, Real.sigmoid_lt_one _, Real.exp_pos _⟩

/-- The observed cell law for fixed finite real design and factors, exponential NB mean and size,
and a Bernoulli dropout probability given by the other channel's inverse logit. -/
def cellLaw {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) : Measure ℕ :=
  observedLaw (P.gate D i j) (P.size j) (P.mean D i j)

instance {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) :
    IsProbabilityMeasure (P.cellLaw D i j) :=
  observedLaw_probability _ (Real.exp_pos _) (Real.exp_nonneg _)

/-- For fixed finite real predictors the expected observed count is strictly below the NB mean:
its dropout probability is positive and its NB mean is positive. -/
theorem observed_mean_lt {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) :
    (∫ k, (k : ℝ) ∂P.cellLaw D i j) < P.mean D i j := by
  have hb := P.parameter_bounds D i j
  rw [cellLaw, observedLaw_mean _ hb.2.2.2 hb.1.le]
  nlinarith [mul_pos hb.2.1 hb.1]

/-- Cell mass formula for finite real predictors and a natural count. Its first summand is
present only at zero; the normalized NB component includes zero as well. -/
def atom {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) (k : ℕ) : ℝ :=
  (if k = 0 then (P.gate D i j : ℝ) else 0) +
    (1 - (P.gate D i j : ℝ)) * negBinomialReal (P.size j) (P.mean D i j) k

/-- At fixed finite real predictors every natural count has positive observed mass, since the NB
mean and size are positive and the logistic gate leaves positive probability of retention. -/
theorem atom_pos {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) (k : ℕ) :
    0 < P.atom D i j k := by
  obtain ⟨hm, hp, hp', ht⟩ := P.parameter_bounds D i j
  exact add_pos_of_nonneg_of_pos (by split <;> positivity)
    (mul_pos (sub_pos.mpr hp') (negBinomialReal_pos ht hm k))

/-- Conditional on fixed finite real design and parameters, the observed count array is a product
of independent normalized gated NB laws, indexed by cell–gene pairs. -/
def countLaw {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) : Measure ((Fin n × Fin J) → ℕ) :=
  Measure.pi fun ij : Fin n × Fin J => P.cellLaw D ij.1 ij.2

instance {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) : IsProbabilityMeasure (P.countLaw D) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

/-- At fixed finite real design and factors the probability of an observed natural count array
is the product of its gated NB masses, with empty product one. -/
theorem countLaw_atom {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (y : Fin n × Fin J → ℕ) :
    (P.countLaw D).real {y} = ∏ ij : Fin n × Fin J, P.atom D ij.1 ij.2 (y ij) := by
  rw [countLaw, measureReal_def, ← Set.univ_pi_singleton y, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun ij _ =>
    observedLaw_atom _ (Real.exp_pos _) (Real.exp_nonneg _) _

/-- Every finite natural count array has strictly positive probability at finite real design and
parameters, including the unique empty array when either dimension is zero. -/
theorem countLaw_atom_pos {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (y : Fin n × Fin J → ℕ) :
    0 < (P.countLaw D).real {y} := by
  rw [countLaw_atom]
  exact Finset.prod_pos fun ij _ => P.atom_pos D ij.1 ij.2 _

/-- The log likelihood of a finite natural count array, the real logarithm of its strictly
positive singleton probability under the independent model at fixed finite real inputs. -/
def logLikelihood {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (y : Fin n × Fin J → ℕ) : ℝ :=
  Real.log ((P.countLaw D).real {y})

/-- For an array of natural counts and fixed finite real predictors, the logarithm of its joint
singleton probability is the double sum of the logarithms of the positive mixture masses. -/
theorem logLikelihood_eq_sum {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (y : Fin n × Fin J → ℕ) :
    P.logLikelihood D y = ∑ i, ∑ j, Real.log (P.atom D i j (y (i, j))) := by
  rw [logLikelihood, countLaw_atom, Real.log_prod (fun ij _ => (P.atom_pos D ij.1 ij.2 _).ne')]
  exact Fintype.sum_prod_type _

/-- If two sets of finite real inputs on the same design have equal mean and dropout predictors
and equal gene log dispersions, their conditional product count laws agree. This concerns the
law, not the quadratic cost of a factorization. -/
theorem countLaw_congr {n J M L K : ℕ} (P Q : Parameters n J M L K) (D : Design n J M L)
    (hm : P.nb.predictor D P.W = Q.nb.predictor D Q.W)
    (hp : P.zi.predictor D P.W = Q.zi.predictor D Q.W) (ht : P.zeta = Q.zeta) :
    P.countLaw D = Q.countLaw D := by simp only [countLaw, cellLaw, gate, mean, size, hm, hp, ht]

/-- With fixed finite real design, offsets, covariate coefficients and log dispersions,
replacing the shared factor and both loadings while keeping both matrix products unchanged
preserves the independent count-array law. For at least two genes and nonnegative weights,
the quadratic penalty can change or stay the same under such a refactorization. -/
theorem countLaw_refactor {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (W' : Matrix (Fin n) (Fin K) ℝ) (A B : Matrix (Fin K) (Fin J) ℝ)
    (hA : W' * A = P.W * P.nb.alpha) (hB : W' * B = P.W * P.zi.alpha) :
    ({ P with W := W', nb := { P.nb with alpha := A }, zi := { P.zi with alpha := B } } :
        Parameters n J M L K).countLaw D = P.countLaw D := by
  apply countLaw_congr <;> simp [Channel.predictor, hA, hB]

end Parameters

/-- Unbiased sample variance of the finite real gene log inverse dispersions. At least two genes
are required; the sum of squared deviations from their arithmetic mean is divided by `J − 1`. -/
def dispersionVariance {J : ℕ} (z : Fin J → ℝ) (_hJ : 2 ≤ J) : ℝ :=
  (∑ j, (z j - (∑ k, z k) / J) ^ 2) / ((J : ℝ) - 1)

private lemma mean_add_const {J : ℕ} (z : Fin J → ℝ) (hJ : 2 ≤ J) (c : ℝ) :
    (∑ j, (z j + c)) / J = (∑ j, z j) / J + c := by
  have h : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- With at least two genes the sample variance of real log inverse dispersions is unchanged by
adding the same real constant to each log dispersion; the likelihood need not be unchanged. -/
theorem dispersionVariance_add {J : ℕ} (z : Fin J → ℝ) (hJ : 2 ≤ J) (c : ℝ) :
    dispersionVariance (fun j => z j + c) hJ = dispersionVariance z hJ := by
  simp only [dispersionVariance, mean_add_const z hJ c, add_sub_add_right_eq_sub]

/-- For at least two genes the unscaled sample variance of real log inverse dispersions is zero
exactly when every gene has the same log inverse dispersion. -/
theorem dispersionVariance_eq_zero_iff {J : ℕ} (z : Fin J → ℝ) (hJ : 2 ≤ J) :
    dispersionVariance z hJ = 0 ↔ ∃ c : ℝ, ∀ j, z j = c := by
  have h : (1 : ℝ) < J := by exact_mod_cast (by omega : 1 < J)
  rw [dispersionVariance, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr h.ne')]
  constructor
  · intro hs
    refine ⟨(∑ k, z k) / J, fun j => ?_⟩
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hs j (by simp)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro ⟨c, hc⟩
    simp [hc, (by linarith : (J : ℝ) ≠ 0)]

/-- Nonnegative weights for the two coefficient blocks, shared factors, loadings and sample
variance of gene log dispersions in the ZINB-WaVE penalty. -/
structure Weights where
  beta : ℝ≥0
  gamma : ℝ≥0
  W : ℝ≥0
  alpha : ℝ≥0
  zeta : ℝ≥0

/-- Sum of squared entries of a finite real matrix outside an optional marked row; with no row
marked this is its squared Frobenius norm. -/
def rowsSq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (skipRow : Option (Fin a)) : ℝ :=
  ∑ t, if skipRow = some t then 0 else ∑ j, A t j ^ 2

/-- For finite real parameters and at least two genes, the source penalty uses half the
nonnegative weight times each squared Frobenius sum: both channels' coefficients except marked
intercept rows of constant-one columns, the shared factor matrix once, and both loadings.
The dispersion term is half its weight times the sample variance of gene log inverse dispersions
(denominator `J − 1`). -/
def Parameters.penalty {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L) (w : Weights)
    (hJ : 2 ≤ J) : ℝ :=
  (w.beta : ℝ) / 2 * (rowsSq P.nb.beta D.xIntercept + rowsSq P.zi.beta D.xIntercept) +
  (w.gamma : ℝ) / 2 * (rowsSq P.nb.gamma D.vIntercept + rowsSq P.zi.gamma D.vIntercept) +
  (w.W : ℝ) / 2 * rowsSq P.W none +
  (w.alpha : ℝ) / 2 * (rowsSq P.nb.alpha none + rowsSq P.zi.alpha none) +
  (w.zeta : ℝ) / 2 * dispersionVariance P.zeta hJ

/-- For fixed finite real inputs, an array of natural counts, nonnegative penalty weights and at
least two genes, subtract the quadratic and sample-variance penalty from the log of the joint
singleton probability. No maximizer or optimization procedure is part of this objective. -/
def Parameters.penalizedLogLikelihood {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) (hJ : 2 ≤ J) (y : Fin n × Fin J → ℕ) : ℝ :=
  P.logLikelihood D y - P.penalty D w hJ

/-- A real matrix equal to `c` throughout row `r` and zero elsewhere, used for intercept shifts. -/
def bump {a b : ℕ} (r : Fin a) (c : ℝ) : Matrix (Fin a) (Fin b) ℝ :=
  Matrix.of fun t _ => if t = r then c else 0

/-- Move a real constant from one row of cell-specific coefficients to one row of gene-specific
coefficients in a channel. This preserves its predictor when both design columns are ones. -/
def Channel.shift {n J M L K : ℕ}
    (C : Channel n J M L K) (a : Fin M) (b : Fin L) (c : ℝ) : Channel n J M L K :=
  { C with beta := C.beta + bump a c, gamma := C.gamma + bump b (-c) }

private lemma mul_bump {s a b : ℕ} (A : Matrix (Fin s) (Fin a) ℝ) (r : Fin a) (c : ℝ)
    (i : Fin s) (j : Fin b) : (A * bump r c) i j = A i r * c := by
  classical
  simp [Matrix.mul_apply, bump, mul_ite]

/-- Moving `c` between rows of a channel with marked constant-one cell and gene design columns
preserves its entire finite real predictor, holding the other coefficients and factors fixed. -/
theorem Channel.predictor_shift {n J M L K : ℕ} (C : Channel n J M L K) (D : Design n J M L)
    (W : Matrix (Fin n) (Fin K) ℝ) {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a)
    (hb : D.vIntercept = some b) (c : ℝ) : (C.shift a b c).predictor D W = C.predictor D W := by
  ext i j
  simp only [Channel.predictor, Channel.shift, Matrix.mul_add, Matrix.add_apply,
    Matrix.transpose_apply, mul_bump, D.x_ones a ha, D.v_ones b hb]
  ring

/-- Shift the two channels' indicated intercept rows by independently chosen real constants;
no shared factor, loading, offset or dispersion changes. -/
def Parameters.shift {n J M L K : ℕ} (P : Parameters n J M L K) (a : Fin M) (b : Fin L) (c d : ℝ) :
    Parameters n J M L K :=
  { P with nb := P.nb.shift a b c, zi := P.zi.shift a b d }

/-- Two marked constant-one intercept columns permit independent shifts in both channels
without changing the conditional product law of the natural count array at finite real inputs. -/
theorem Parameters.countLaw_shift {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a) (hb : D.vIntercept = some b) (c d : ℝ) :
    (P.shift a b c d).countLaw D = P.countLaw D :=
  countLaw_congr _ _ D (P.nb.predictor_shift D P.W ha hb c) (P.zi.predictor_shift D P.W ha hb d) rfl

/-- For fixed finite real inputs with both marked intercept columns, opposite shifts between the
intercept rows in each channel leave the observed natural count array's log likelihood unchanged. -/
theorem Parameters.logLikelihood_shift {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L)
    {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a) (hb : D.vIntercept = some b)
    (c d : ℝ) (y : Fin n × Fin J → ℕ) :
    (P.shift a b c d).logLikelihood D y = P.logLikelihood D y := by
  rw [logLikelihood, P.countLaw_shift D ha hb, logLikelihood]

private lemma rowsSq_add_bump {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (r : Fin a) (c : ℝ) :
    rowsSq (A + bump r c) (some r) = rowsSq A (some r) := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t = r <;> simp [h, bump, Matrix.add_apply]

/-- At least two genes and both marked unpenalized intercept rows allow independent shifts in
the two channels without changing the penalty for any nonnegative weights. -/
theorem Parameters.penalty_shift {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) (hJ : 2 ≤ J) {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a)
    (hb : D.vIntercept = some b) (c d : ℝ) : (P.shift a b c d).penalty D w hJ = P.penalty D w hJ :=
  by simp [penalty, shift, Channel.shift, ha, hb, rowsSq_add_bump]

/-- For finite real inputs, at least two genes, two marked unpenalized intercept columns and any
nonnegative weights, independent intercept shifts preserve the penalized log likelihood of every
natural count array. -/
theorem Parameters.penalizedLogLikelihood_shift {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) (hJ : 2 ≤ J) {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a)
    (hb : D.vIntercept = some b) (c d : ℝ) (y : Fin n × Fin J → ℕ) :
    (P.shift a b c d).penalizedLogLikelihood D w hJ y = P.penalizedLogLikelihood D w hJ y := by
  rw [penalizedLogLikelihood, P.logLikelihood_shift D ha hb, P.penalty_shift D w hJ ha hb,
    penalizedLogLikelihood]

/-- On nonempty cell and gene indices, two additive intercept decompositions of the same real
surface differ by just one constant shift. This compares only the intercepts with all other
predictor terms held fixed, not arbitrary coefficient or latent-factor decompositions. -/
theorem intercept_surface_iff {n J : ℕ}
    (hn : 0 < n) (hJ : 0 < J) (b b' : Fin J → ℝ) (g g' : Fin n → ℝ) :
    (∀ i j, b' j + g' i = b j + g i) ↔
      ∃ c : ℝ, (∀ j, b' j = b j + c) ∧ ∀ i, g' i = g i - c := by
  constructor
  · intro h
    let j₀ : Fin J := ⟨0, hJ⟩
    let i₀ : Fin n := ⟨0, hn⟩
    exact ⟨b' j₀ - b j₀, fun j => by linarith [h i₀ j, h i₀ j₀], fun i => by linarith [h i j₀]⟩
  · rintro ⟨c, hb, hg⟩ i j
    rw [hb, hg]
    ring

end Domains.Biology.Omics.ZINBWaVE
