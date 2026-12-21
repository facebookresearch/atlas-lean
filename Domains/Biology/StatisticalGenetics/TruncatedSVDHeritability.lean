/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LocalSNPHeritability
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Truncated-SVD and multi-locus SNP heritability estimators

`WantedExt.Biology.TruncatedSVDHeritabilityWanted.truncatedForm` and
`WantedExt.Biology.TruncatedSVDHeritabilityWanted.truncatedPrecision` define the retained
quadratic statistic and precision matrix;
`WantedExt.Biology.TruncatedSVDHeritabilityWanted.retainedSignal` defines its signal term.
`WantedExt.Biology.TruncatedSVDHeritabilityWanted.CoupledEstimates`,
`WantedExt.Biology.TruncatedSVDHeritabilityWanted.genomeEstimator`, and
`WantedExt.Biology.TruncatedSVDHeritabilityWanted.knownTotalEstimator` define the coupled,
genome-wide, and supplied-total corrections.
`WantedExt.Biology.TruncatedSVDHeritabilityWanted.reportedGenomeVariance` defines the source's
variance approximation.

## Main results

`WantedExt.Biology.TruncatedSVDHeritabilityWanted.truncatedSVDHeritability_estimators` proves
the single-locus and multi-locus identities under the Gaussian, covariance, eigenpair,
independence, positivity, and denominator hypotheses stated in its docstring. It also proves
the approximate-eigenpair error bounds, amplification threshold, and reference-panel mismatch.
The proof uses Gaussian fourth moments and independence of uncorrelated Gaussian projections;
the random-total variance formula retains its covariance term.

Source: H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of 30 complex
traits from summary association data", American Journal of Human Genetics 99 (2016), 139–153,
https://doi.org/10.1016/j.ajhg.2016.05.013 (PMC5005444). For the truncated form and local estimator,
see Equations 7–8; for independent loci and common truncation, see Equations 9–13; for a supplied
total, see Equations 14–15. Equation 7 does not state the matching-eigenpair hypotheses used here.
Equation 15 omits the covariance term for a random total. The approximate-eigenpair bounds, the
general per-direction expectation, the exact non-null variances and the 2 × 2 example are not in the
source.
-/

@[expose] public section

namespace WantedExt.Biology.TruncatedSVDHeritabilityWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.LocalSNPHeritabilityWanted

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, b ∈ ℝᵖ`, the sum
`∑_{i < k} (u i ⬝ b)² / w i` over the indices `i : Fin p` with `i < k` (all `p` indices when
`k ≥ p`; a term with `w i = 0` is `0`). In Shi, Kichaev and Pasaniuc’s reference-panel setting, take
the leading `k` positive eigenvalues in decreasing order, their corresponding orthonormal
eigenvectors, and `b` the marginal GWAS effects. The sum is their truncated quadratic form
`g(β̂, k)`. -/
noncomputable def truncatedForm {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, dotProduct (u i) b ^ 2 / w i

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i ∈ ℝᵖ`, the `p × p` matrix
`∑_{i < k} (w i)⁻¹ u i (u i)ᵀ` over the indices `i : Fin p` with `i < k` (with `0⁻¹ = 0`). For an
orthonormal eigenbasis `u` of a reference LD matrix with eigenvalues `w` in decreasing order, it is
the pseudoinverse obtained by retaining the first `min(k,p)` eigendirections and inverting their
nonzero eigenvalues. -/
noncomputable def truncatedPrecision {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin p with i.val < k, (w i)⁻¹ • Matrix.vecMulVec (u i) (u i)

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, β ∈ ℝᵖ`, the sum
`∑_{i < k} w i (u i ⬝ β)²` over the indices `i : Fin p` with `i < k`. In Shi, Kichaev and Pasaniuc’s
Equation 7, take the leading `k` positive reference-panel eigenvalues in decreasing order, their
corresponding orthonormal eigenvectors, and `β` the true effects. The sum is their signal term. -/
noncomputable def retainedSignal {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, w i * dotProduct (u i) β ^ 2

/-- For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g a : Fin m → ℝ`, the condition that
for every locus `i`, `a i = (n g i - (1 - ∑_{j ≠ i} a j) k i) / (n - k i)` (the right side read as
`0` when `n = k i`). With `g i` the truncated form at locus `i`, these are the `m` linear equations
of Shi, Kichaev and Pasaniuc's Equation 10 for the local estimates `a`. -/
def CoupledEstimates {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g a : Fin m → ℝ) : Prop :=
  ∀ i, a i = ((n : ℝ) * g i -
    (1 - ∑ j : Fin m with j ≠ i, a j) * (k i : ℝ)) / ((n : ℝ) - k i)

/-- For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g : Fin m → ℝ`, the number
`(n ∑ᵢ g i - ∑ᵢ k i) / (n - ∑ᵢ k i)`, taken to be `0` when `n = ∑ᵢ k i`. With a common level
`k i = k` and `g i` the truncated form at locus `i`, it is Shi, Kichaev and Pasaniuc's estimate of
total SNP heritability, their Equation 12, which they obtain by summing the equations of their
Equation 10. -/
noncomputable def genomeEstimator {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g : Fin m → ℝ) : ℝ :=
  ((n : ℝ) * ∑ i, g i - ∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ))

/-- For `n k : ℕ` and reals `g` and `H`, the number `g - (k / n)(1 - H)` (with `k / 0 = 0`). With
`g` the truncated form at a locus, `n` the GWAS sample size and `H` a known genome-wide SNP
heritability, it is Shi, Kichaev and Pasaniuc's local estimate, their Equation 14. -/
noncomputable def knownTotalEstimator (n k : ℕ) (g H : ℝ) : ℝ :=
  g - (k : ℝ) / n * (1 - H)

/-- For `n m k : ℕ`, the number `(n / (n - m k))² · m · heritabilityVariance n k 0`, which equals
`(n / (n - m k))² · 2 m k / (n - k)²` when `n ≠ 0` (division by `0` read as `0`). Shi, Kichaev and
Pasaniuc give this expression as an approximation of the variance of their genome-wide estimate
(their Equation 13); it is not an exact variance. -/
noncomputable def reportedGenomeVariance (n m k : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k)) ^ 2 *
    (m : ℝ) * heritabilityVariance n k 0

private theorem quadratic_form {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b : Fin p → ℝ) : A.toQuadraticForm' b = dotProduct b (A.mulVec b) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
private theorem precision_form {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (b : Fin p → ℝ) :
    (truncatedPrecision k w u).toQuadraticForm' b = truncatedForm k w u b := by
  classical
  rw [quadratic_form]
  unfold truncatedPrecision truncatedForm
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Matrix.vecMulVec_mulVec]
  simp only [dotProduct_smul]
  change (w i)⁻¹ * (dotProduct b (u i) * dotProduct (u i) b) = _
  rw [dotProduct_comm b (u i)]
  ring
private theorem truncated_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} (k : ℕ) (w : Fin p → ℝ) (u : Fin p → Fin p → ℝ)
    (B : Ω → Fin p → ℝ) (hB : HasGaussianLaw B μ) :
    MemLp (fun ω => truncatedForm k w u (B ω)) 2 μ := by
  apply memLp_finsetSum
  intro i _
  have hi : MemLp (fun ω => dotProduct (u i) (B ω)) 4 μ :=
    memLp_finsetSum Finset.univ fun j _ => (hB.eval j).memLp (by norm_num) |>.const_mul _
  have hi2 : MemLp (fun ω => dotProduct (u i) (B ω) ^ 2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hi.aestronglyMeasurable.pow 2)).mpr
    convert hi.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0) using 1
    ext ω
    change (dotProduct (u i) (B ω) ^ 2) ^ 2 = ‖dotProduct (u i) (B ω)‖ ^ 4
    rw [Real.norm_eq_abs]
    calc
      (dotProduct (u i) (B ω) ^ 2) ^ 2 = (|dotProduct (u i) (B ω)| ^ 2) ^ 2 :=
        (congrArg (fun t : ℝ => t ^ 2) (sq_abs (dotProduct (u i) (B ω)))).symm
      _ = |dotProduct (u i) (B ω)| ^ 4 := by ring
  simpa [div_eq_mul_inv] using hi2.mul_const (w i)⁻¹
private theorem sum_known_total {m : ℕ} (n : ℕ) (hn : 0 < n)
    (k : Fin m → ℕ) (g : Fin m → ℝ) (hden : (n : ℝ) ≠ ∑ i, (k i : ℝ)) :
    (∑ i, knownTotalEstimator n (k i) (g i) (genomeEstimator n k g)) =
      genomeEstimator n k g := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hd : (n : ℝ) - ∑ i, (k i : ℝ) ≠ 0 := sub_ne_zero.mpr hden
  unfold knownTotalEstimator genomeEstimator
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  field_simp
  ring
private theorem coupled_iff {m : ℕ} (n : ℕ) (hn : 0 < n) (k : Fin m → ℕ)
    (g a : Fin m → ℝ) (hnk : ∀ i, n ≠ k i)
    (hden : (n : ℝ) ≠ ∑ i, (k i : ℝ)) :
    CoupledEstimates n k g a ↔
      ∀ i, a i = knownTotalEstimator n (k i) (g i) (genomeEstimator n k g) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hd : (n : ℝ) - ∑ i, (k i : ℝ) ≠ 0 := sub_ne_zero.mpr hden
  have hk (i : Fin m) : (n : ℝ) - k i ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hnk i
  have hs (i : Fin m) : (∑ j : Fin m with j ≠ i, a j) = (∑ j, a j) - a i := by
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  constructor
  · intro ha
    have he (i : Fin m) : (n : ℝ) * a i =
        (n : ℝ) * g i - (k i : ℝ) * (1 - ∑ j, a j) := by
      have hi := (eq_div_iff (hk i)).mp (ha i)
      rw [hs] at hi
      nlinarith
    have hsum := congrArg (fun f : Fin m → ℝ => ∑ i, f i) (funext he)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have ht : (∑ i, a i) = genomeEstimator n k g := by
      unfold genomeEstimator
      apply (eq_div_iff hd).mpr
      nlinarith [hsum]
    intro i
    have hi := he i
    rw [ht] at hi
    unfold knownTotalEstimator
    field_simp
    nlinarith
  · intro ha i
    have ht : (∑ i, a i) = genomeEstimator n k g := by
      simp_rw [ha]
      exact sum_known_total n hn k g hden
    apply (eq_div_iff (hk i)).mpr
    rw [hs, ht, ha i]
    unfold knownTotalEstimator
    field_simp
    ring
private theorem direction_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ}
    (V : Matrix (Fin p) (Fin p) ℝ) (b v : Fin p → ℝ) (c : ℝ)
    (B : Ω → Fin p → ℝ) (hB : HasGaussianLaw B μ)
    (hmean : ∀ j, (∫ ω, B ω j ∂μ) = b j)
    (hcov : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l) :
    (∫ ω, dotProduct v (B ω) ^ 2 ∂μ) =
      c * V.toQuadraticForm' v + dotProduct v b ^ 2 := by
  have hZ (j : Fin p) : MemLp (fun ω => v j * B ω j) 2 μ :=
    (hB.eval j).memLp_two.const_mul (v j)
  have hp : MemLp (fun ω => dotProduct v (B ω)) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ => hZ j
  have hm : (∫ ω, dotProduct v (B ω) ∂μ) = dotProduct v b := by
    change (∫ ω, ∑ j, v j * B ω j ∂μ) = _
    rw [integral_finsetSum Finset.univ fun j _ =>
      (hZ j).integrable (by norm_num)]
    simp_rw [integral_const_mul, hmean]
    rfl
  have hv : variance (fun ω => dotProduct v (B ω)) μ = c * V.toQuadraticForm' v := by
    change variance (fun ω => ∑ j, v j * B ω j) μ = _
    rw [variance_fun_sum hZ, quadratic_form]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [variance_eq_sub hp] at hv
  change (∫ ω, dotProduct v (B ω) ^ 2 ∂μ) -
    (∫ ω, dotProduct v (B ω) ∂μ) ^ 2 = _ at hv
  rw [hm] at hv
  linarith
private theorem matching_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.IsHermitian)
    (β : Fin p → ℝ) (w : Fin p → ℝ) (u : Fin p → Fin p → ℝ)
    (B : Ω → Fin p → ℝ) (c : ℝ) (hB : HasGaussianLaw B μ)
    (hmean : ∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j)
    (hcov : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l)
    (hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (he : ∀ i, i.val < k → V.mulVec (u i) = w i • u i)
    (hw : ∀ i, i.val < k → 0 < w i) :
    (∫ ω, truncatedForm k w u (B ω) ∂μ) = (k : ℝ) * c + retainedSignal k w u β := by
  have hsq (i : Fin p) : Integrable (fun ω => dotProduct (u i) (B ω) ^ 2 / w i) μ := by
    have hi2 : MemLp (fun ω => dotProduct (u i) (B ω)) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ => (hB.eval j).memLp_two.const_mul (u i j)
    exact hi2.integrable_sq.div_const (w i)
  unfold truncatedForm
  rw [integral_finsetSum _ fun i _ => hsq i]
  calc
    _ = ∑ i : Fin p with i.val < k, (c + w i * dotProduct (u i) β ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik := (Finset.mem_filter.mp hi).2
      have hunit : dotProduct (u i) (u i) = 1 := by simpa only [ite_true] using hu i i
      have hQ : V.toQuadraticForm' (u i) = w i := by
        rw [quadratic_form, he i hik, dotProduct_smul, smul_eq_mul, hunit, mul_one]
      have hdot : dotProduct (u i) (V.mulVec β) = w i * dotProduct (u i) β := by
        have hh := hV.star_dotProduct_mulVec_comm (u i) β
        simp only [star_trivial] at hh
        rw [hh, he i hik, dotProduct_smul, smul_eq_mul, dotProduct_comm β (u i)]
      rw [integral_div, direction_second_moment V (V.mulVec β) (u i) c B hB hmean hcov,
        hQ, hdot]
      have hwi := (hw i hik).ne'
      field_simp
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Fin.card_filter_val_lt,
        Nat.min_eq_right hk, nsmul_eq_mul, retainedSignal]
private theorem exp_quadratic_fourth (a b : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (a * t + (b / 2) * t ^ 2)) 0 =
      a ^ 4 + 6 * a ^ 2 * b + 3 * b ^ 2 := by
  let E := fun t : ℝ => Real.exp (a * t + (b / 2) * t ^ 2)
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => a + b * t) b t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  have hE (t : ℝ) : HasDerivAt E ((a + b * t) * E t) t := by
    convert (((hasDerivAt_id t).const_mul a).add
      (((hasDerivAt_id t).pow 2).const_mul (b / 2))).exp using 1 <;>
      dsimp [E]
    ring_nf
  have hD1 : iteratedDeriv 1 E = fun t => (a + b * t) * E t := by
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    funext t
    exact (hE t).deriv
  have hD2 : iteratedDeriv 2 E = fun t => ((a + b * t) ^ 2 + b) * E t := by
    rw [iteratedDeriv_succ, hD1]
    funext t
    convert ((h1 t).mul (hE t)).deriv using 1;
      dsimp [E]
    ring_nf
  have hD3 : iteratedDeriv 3 E = fun t => ((a + b * t) ^ 3 + 3 * b * (a + b * t)) * E t := by
    rw [iteratedDeriv_succ, hD2]
    funext t
    convert (((h1 t).pow 2).add_const b |>.mul (hE t)).deriv using 1;
      dsimp [E]
    ring_nf
  change iteratedDeriv 4 E 0 = _
  rw [iteratedDeriv_succ, hD3]
  have hd := (((h1 0).pow 3).add ((h1 0).const_mul (3 * b))).mul (hE 0)
  simp only [Pi.add_def, Pi.mul_def, Pi.pow_def] at hd
  rw [hd.deriv]
  simp only [E, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, Real.exp_zero,
    mul_one]
  ring
private theorem normal_fourth (a : ℝ) (b : NNReal) :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal a b) = a ^ 4 + 6 * a ^ 2 * b + 3 * (b : ℝ) ^ 2 := by
  have hi : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal a b)) := by
    simp
  have hh := iteratedDeriv_mgf_zero hi 4
  rw [mgf_fun_id_gaussianReal] at hh
  have hf : (fun t : ℝ => Real.exp (a * t + (b : ℝ) * t ^ 2 / 2)) =
      (fun t : ℝ => Real.exp (a * t + ((b : ℝ) / 2) * t ^ 2)) := by
    funext t
    congr 1
    ring
  rw [hf, exp_quadratic_fourth] at hh
  change _ = (∫ x : ℝ, x ^ 4 ∂gaussianReal a b) at hh
  exact hh.symm
private theorem gaussian_square_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : HasGaussianLaw X μ) :
    variance (fun ω => X ω ^ 2) μ =
      2 * variance X μ ^ 2 + 4 * variance X μ * (∫ ω, X ω ∂μ) ^ 2 := by
  have h4 : MemLp X 4 μ := hX.memLp (by norm_num)
  have hs : MemLp (fun ω => X ω ^ 2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (f := fun ω => X ω ^ 2)
      (h4.aestronglyMeasurable.pow 2)).mpr
    convert h4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0) using 1
    ext ω
    change (X ω ^ 2) ^ 2 = ‖X ω‖ ^ 4
    rw [Real.norm_eq_abs]
    calc
      (X ω ^ 2) ^ 2 = (|X ω| ^ 2) ^ 2 := (congrArg (fun t : ℝ => t ^ 2) (sq_abs (X ω))).symm
      _ = |X ω| ^ 4 := by ring
  have hLaw : HasLaw X (gaussianReal (∫ ω, X ω ∂μ) (variance X μ).toNNReal) μ :=
    ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩
  have hi := hLaw.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  simp only [Function.comp_def] at hi
  rw [normal_fourth] at hi
  have hv : ((variance X μ).toNNReal : ℝ) = variance X μ :=
    Real.coe_toNNReal _ (variance_nonneg X μ)
  rw [hv] at hi
  have h2 := variance_eq_sub hX.memLp_two
  change variance X μ = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 at h2
  rw [variance_eq_sub hs]
  change (∫ ω, (X ω ^ 2) ^ 2 ∂μ) - (∫ ω, X ω ^ 2 ∂μ) ^ 2 = _
  simp_rw [← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [hi]
  rw [show (∫ ω, X ω ^ 2 ∂μ) = variance X μ + (∫ ω, X ω ∂μ) ^ 2 by linarith]
  ring
private theorem direction_covariance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ}
    (V : Matrix (Fin p) (Fin p) ℝ) (v t : Fin p → ℝ) (c : ℝ)
    (B : Ω → Fin p → ℝ) (hB : HasGaussianLaw B μ)
    (hcov : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l) :
    covariance (fun ω => dotProduct v (B ω)) (fun ω => dotProduct t (B ω)) μ =
      c * dotProduct v (V.mulVec t) := by
  change covariance (fun ω => ∑ j, v j * B ω j) (fun ω => ∑ l, t l * B ω l) μ = _
  rw [covariance_fun_sum_fun_sum (fun j => (hB.eval j).memLp_two.const_mul (v j))
    (fun l => (hB.eval l).memLp_two.const_mul (t l))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring
private theorem matching_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.IsHermitian)
    (β : Fin p → ℝ) (w : Fin p → ℝ) (u : Fin p → Fin p → ℝ)
    (B : Ω → Fin p → ℝ) (c : ℝ) (hB : HasGaussianLaw B μ)
    (hmean : ∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j)
    (hcov : ∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ = c * V j l)
    (hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (he : ∀ i, i.val < k → V.mulVec (u i) = w i • u i)
    (hw : ∀ i, i.val < k → 0 < w i) :
    variance (fun ω => truncatedForm k w u (B ω)) μ =
      2 * (k : ℝ) * c ^ 2 + 4 * c * retainedSignal k w u β := by
  classical
  let I := { i : Fin p // i.val < k }
  let U : Matrix I (Fin p) ℝ := fun i => u i.val
  have hZ : HasGaussianLaw (fun ω (i : I) => dotProduct (u i.val) (B ω)) μ :=
    hB.map_fun (Matrix.mulVecLin U).toContinuousLinearMap
  have h_ind : iIndepFun (fun (i : I) ω => dotProduct (u i.val) (B ω)) μ := by
    apply hZ.iIndepFun_of_covariance_eq_zero
    intro i j hij
    have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rw [direction_covariance V (u i.val) (u j.val) c B hB hcov,
      he j.val j.property, dotProduct_smul, smul_eq_mul, hu, ite_eq_right hij', mul_zero, mul_zero]
  have hm (i : I) : (∫ ω, dotProduct (u i.val) (B ω) ∂μ) =
      w i.val * dotProduct (u i.val) β := by
    change (∫ ω, ∑ j, u i.val j * B ω j ∂μ) = _
    rw [integral_finsetSum Finset.univ fun j _ =>
      ((hB.eval j).integrable.const_mul (u i.val j))]
    simp_rw [integral_const_mul, hmean]
    change dotProduct (u i.val) (V.mulVec β) = _
    have hh := hV.star_dotProduct_mulVec_comm (u i.val) β
    simp only [star_trivial] at hh
    rw [hh, he i.val i.property, dotProduct_smul, smul_eq_mul,
      dotProduct_comm β (u i.val)]
  have hv (i : I) : variance (fun ω => dotProduct (u i.val) (B ω)) μ = c * w i.val := by
    rw [← covariance_self (hZ.eval i).aemeasurable,
      direction_covariance V (u i.val) (u i.val) c B hB hcov,
      he i.val i.property, dotProduct_smul, smul_eq_mul, hu]
    simp only [ite_true, mul_one]
  have hvar (i : I) : variance (fun ω => dotProduct (u i.val) (B ω) ^ 2 / w i.val) μ =
      2 * c ^ 2 + 4 * c * (w i.val * dotProduct (u i.val) β ^ 2) := by
    have hf : (fun ω => dotProduct (u i.val) (B ω) ^ 2 / w i.val) =
        (fun ω => (w i.val)⁻¹ * dotProduct (u i.val) (B ω) ^ 2) := by
      funext ω
      ring
    rw [hf, variance_const_mul, gaussian_square_variance _ (hZ.eval i), hv, hm]
    have hwi := (hw i.val i.property).ne'
    field_simp
  let s := Finset.univ.filter (fun i : Fin p => i.val < k)
  have hLp (i : Fin p) (hi : i ∈ s) :
      MemLp (fun ω => dotProduct (u i) (B ω) ^ 2 / w i) 2 μ := by
    let ii : I := ⟨i, (Finset.mem_filter.mp hi).2⟩
    have h4 : MemLp (fun ω => dotProduct (u i) (B ω)) 4 μ := (hZ.eval ii).memLp (by norm_num)
    have hs : MemLp (fun ω => dotProduct (u i) (B ω) ^ 2) 2 μ := by
      apply (memLp_two_iff_integrable_sq (f := fun ω => dotProduct (u i) (B ω) ^ 2)
        (h4.aestronglyMeasurable.pow 2)).mpr
      convert h4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0) using 1
      ext ω
      change (dotProduct (u i) (B ω) ^ 2) ^ 2 = ‖dotProduct (u i) (B ω)‖ ^ 4
      rw [Real.norm_eq_abs]
      calc
        _ = (|dotProduct (u i) (B ω)| ^ 2) ^ 2 :=
          (congrArg (fun t : ℝ => t ^ 2) (sq_abs (dotProduct (u i) (B ω)))).symm
        _ = _ := by ring
    simpa only [div_eq_mul_inv] using hs.mul_const (w i)⁻¹
  have hpair : (↑s : Set (Fin p)).Pairwise fun i j =>
      IndepFun (fun ω => dotProduct (u i) (B ω) ^ 2 / w i)
        (fun ω => dotProduct (u j) (B ω) ^ 2 / w j) μ := by
    intro i hi j hj hij
    let ii : I := ⟨i, (Finset.mem_filter.mp hi).2⟩
    let jj : I := ⟨j, (Finset.mem_filter.mp hj).2⟩
    have hne : ii ≠ jj := fun h => hij (congrArg Subtype.val h)
    simpa only [Function.comp_def] using (h_ind.indepFun hne).comp
      (show Measurable (fun x : ℝ => x ^ 2 / w i) by fun_prop)
      (show Measurable (fun x : ℝ => x ^ 2 / w j) by fun_prop)
  have hh := IndepFun.variance_sum hLp hpair
  have hfn : (∑ i ∈ s, fun ω => dotProduct (u i) (B ω) ^ 2 / w i) =
      (fun ω => truncatedForm k w u (B ω)) := by
    ext ω
    simp only [Finset.sum_apply, truncatedForm, s]
  rw [hfn] at hh
  rw [hh]
  calc
    _ = ∑ i ∈ s, (2 * c ^ 2 + 4 * c * (w i * dotProduct (u i) β ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hvar ⟨i, (Finset.mem_filter.mp hi).2⟩
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
      simp only [s, Fin.card_filter_val_lt, Nat.min_eq_right hk, nsmul_eq_mul, retainedSignal]
      ring
private theorem signal_le {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (β : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosSemidef)
    (hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (he : ∀ i, i.val < k → V.mulVec (u i) = w i • u i) :
    retainedSignal k w u β ≤ V.toQuadraticForm' β := by
  classical
  let s := Finset.univ.filter (fun i : Fin p => i.val < k)
  let P := ∑ i ∈ s, dotProduct (u i) β • u i
  have hP (i : Fin p) (hi : i ∈ s) : dotProduct (u i) P = dotProduct (u i) β := by
    dsimp only [P]
    rw [dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, hu, mul_ite, mul_one, mul_zero]
    simp [hi]
  have hVP : V.mulVec P = ∑ i ∈ s, (dotProduct (u i) β * w i) • u i := by
    dsimp only [P]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mulVec_smul, he i (Finset.mem_filter.mp hi).2, smul_smul]
  have hbP : dotProduct β (V.mulVec P) = retainedSignal k w u β := by
    rw [hVP, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm β (u i)]
    ring
  have hPP : dotProduct P (V.mulVec P) = retainedSignal k w u β := by
    rw [hVP, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm P (u i), hP i hi]
    ring
  have hPb : dotProduct P (V.mulVec β) = retainedSignal k w u β := by
    have hh := hV.isHermitian.star_dotProduct_mulVec_comm β P
    simp only [star_trivial] at hh
    rw [← hh, hbP]
  have hnonneg := hV.dotProduct_mulVec_nonneg (β - P)
  simp only [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    hbP, hPP, hPb] at hnonneg
  rw [quadratic_form]
  linarith
private theorem signal_error (a t lam η : ℝ) (hlam : 0 < lam) (hη : 0 ≤ η)
    (ha : |a - lam * t| ≤ η) : |a ^ 2 / lam - lam * t ^ 2| ≤ η * (2 * |t| + η / lam) := by
  have hb : |a + lam * t| ≤ η + 2 * lam * |t| := by
    calc
      |a + lam * t| = |(a - lam * t) + 2 * (lam * t)| := by congr 1; ring
      _ ≤ |a - lam * t| + |2 * (lam * t)| := abs_add_le _ _
      _ ≤ η + 2 * lam * |t| := by
        rw [abs_mul, abs_mul, abs_of_pos hlam]
        norm_num
        linarith
  have hf : |a ^ 2 / lam - lam * t ^ 2| = |a - lam * t| * |a + lam * t| / lam := by
    calc
      |a ^ 2 / lam - lam * t ^ 2| = |(a - lam * t) * (a + lam * t) / lam| := by
        congr 1
        field_simp
        ring
      _ = _ := by rw [abs_div, abs_mul, abs_of_pos hlam]
  rw [hf]
  apply (div_le_iff₀ hlam).mpr
  calc
    |a - lam * t| * |a + lam * t| ≤ η * (η + 2 * lam * |t|) :=
      mul_le_mul ha hb (abs_nonneg _) hη
    _ = η * (2 * |t| + η / lam) * lam := by field_simp; ring
private theorem amplification (n m k : ℕ) (h : (m : ℝ) * k < n) :
    ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k) < 2 ↔ 2 * (m : ℝ) * k < n) := by
  rw [div_lt_iff₀ (sub_pos.mpr h)]
  constructor <;> intro h' <;> linarith
private theorem reference_mismatch :
    (let V : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2
     let Vhat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 4
     V.PosSemidef ∧ Vhat.PosSemidef ∧
       ∃ v : Fin 2 → ℝ, dotProduct v v = 1 ∧
         V.mulVec v = (3 / 2 : ℝ) • v ∧ Vhat.mulVec v = (5 / 4 : ℝ) • v ∧
         ((3 / 2) / (5 / 4) : ℝ) = 6 / 5 ∧ (6 / 5 : ℝ) ≠ 1) := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2
  let Vhat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 4
  change V.PosSemidef ∧ Vhat.PosSemidef ∧ _
  constructor
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change Matrix.conjTranspose _ = _
      ext i j
      rw [Matrix.conjTranspose_apply]
      simp only [V, star_trivial, eq_comm]
    · intro x
      simp only [star_trivial, dotProduct, Matrix.mulVec, V, Fin.sum_univ_two]
      norm_num
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  constructor
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change Matrix.conjTranspose _ = _
      ext i j
      rw [Matrix.conjTranspose_apply]
      simp only [Vhat, star_trivial, eq_comm]
    · intro x
      simp only [star_trivial, dotProduct, Matrix.mulVec, Vhat, Fin.sum_univ_two]
      norm_num
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  refine ⟨fun _ => Real.sqrt 2 / 2, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
/-- **Matching retained eigenpairs gives the mean and null variance of the truncated estimator.**
Truncated-SVD local heritability and its coupled multi-locus corrections under Gaussian
summary-effect models. Let `n > 0`. At one locus let `V` and `V̂` be `p × p` positive semidefinite
matrices with unit diagonal, `β ∈ ℝᵖ` with `0 ≤ h ≤ 1`, where `h = βᵀVβ` is the source's `h²`, and
let the summary-effect vector `B` be Gaussian with mean `Vβ` and covariance `(1 − h)V/n`. The
orthonormal eigenbasis `u₀, …, u_{p−1}` of `V̂` is complete, with eigenvalues `ŵᵢ` decreasing; only
its first `k` directions are used, where `k ≤ p`, `k < rank V̂`, `n ≠ k` and `ŵᵢ > 0` for `i < k`.
With `g` the truncated form of `B` and `A` the truncated precision, `bᵀAb` is the truncated form of
`b`, the estimator built from `A` is `(n g − k)/(n − k)`, `g` has a finite second moment, and
`E[(uᵢ·B)²/ŵᵢ] = ((1 − h)uᵢᵀVuᵢ/n + (uᵢ·Vβ)²)/ŵᵢ` for `i < k`. If `Vuᵢ = wᵢuᵢ` for `i < k`, this
equals `((1 − h)wᵢ/n + wᵢ²(uᵢ·β)²)/ŵᵢ`, which is `wᵢ/(nŵᵢ)` when `β = 0`. If also `ŵᵢ = wᵢ` for
`i < k`, then with `S = ∑_{i<k} wᵢ(uᵢ·β)²`, `E[g] = k(1 − h)/n + S`, `0 ≤ S ≤ h`, and the corrected
estimator has mean `(nS − kh)/(n − k)`, which is `h` when `S = h`; if moreover `β = 0`, the
uncorrected statistic has variance `2k/n²` and the corrected estimator `2k/(n − k)²`.

If `δ, η ≥ 0`, `|uᵢᵀVuᵢ/ŵᵢ − 1| ≤ δ` and `|uᵢ·Vβ − ŵᵢ(uᵢ·β)| ≤ η` for `i < k`, then with
`Ŝ = ∑_{i<k} ŵᵢ(uᵢ·β)²` and `τ = k(1 − h)δ/n + ∑_{i<k} η(2|uᵢ·β| + η/ŵᵢ)`,
`|E[g] − (k(1 − h)/n + Ŝ)| ≤ τ` and `|E[(n g − k)/(n − k)] − (nŜ − kh)/(n − k)| ≤ |n/(n − k)| τ`.
For `m` loci, let locus `i` carry `Vᵢ`, `V̂ᵢ`, `βᵢ`, `kᵢ`, eigenvalues `wᵢⱼ` and eigenvectors `uᵢⱼ`
as above, with `n ≠ ∑ᵢ kᵢ`; genotype vectors `Xᵢ` with mean zero, covariance `Vᵢ` and finite second
moments, pairwise independent and each independent of a residual `ε` with finite second moment;
phenotype `y = ∑ᵢ βᵢ·Xᵢ + ε` with variance `1`; `hᵢ = βᵢᵀVᵢβᵢ` and `H = ∑ᵢ hᵢ`; and pairwise
independent Gaussian summary vectors `Bᵢ` with mean `Vᵢβᵢ`, covariance `(1 − H)Vᵢ/n` and truncated
forms `gᵢ`. Then `βᵢ·Xᵢ` has variance `hᵢ`, `Var y = H + Var ε`, `Var ε = 1 − H`, `0 ≤ H ≤ 1`, each
`gᵢ` has a finite second moment, and with `T = (n∑ᵢgᵢ − ∑ᵢkᵢ)/(n − ∑ᵢkᵢ)` the simultaneous equations
hold exactly when `aᵢ = gᵢ − (kᵢ/n)(1 − T)` for every `i`; these values sum to `T`.
`Var T = (n/(n − ∑ᵢkᵢ))² ∑ᵢ Var gᵢ`; with a common level `K`, `T = n/(n − mK)·∑ᵢgᵢ − mK/(n − mK)`
and `reportedGenomeVariance n m K = (n/(n − mK))²·2mK/(n − K)²`. With matching retained eigenpairs
at every locus, each statistic has expectation `kᵢ(1 − H)/n + Sᵢ` and variance
`2kᵢ(1 − H)²/n² + 4(1 − H)Sᵢ/n`, where `H` is the total and `Sᵢ` the retained signal; its
known-total correction has expectation `Sᵢ`; and at zero signal the genome-wide estimate has
variance `2∑ kᵢ/(n − ∑ kᵢ)²`. All subtractions in denominators take place in `ℝ`.

That expression is the approximation of Equation (13); it is not asserted to be an exact variance.
For `mk < n`, the source's recommendation `n/(n − mk) < 2` holds if and only if `2mk < n`. For a
deterministic known total, correction leaves variance unchanged. For a random total `R` with finite
second moment, `Var[gᵢ − (kᵢ/n)(1 − R)] = Var gᵢ + (kᵢ/n)² Var R + 2(kᵢ/n) Cov(gᵢ, R)`, which is the
source's additive form when `Cov(gᵢ, R) = 0`. Finally, the `2 × 2` correlation matrices with
off-diagonal entries `1/2` and `1/4` share a unit eigenvector, with eigenvalues `3/2` and `5/4`,
whose ratio `6/5` is not one.

Source: H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of 30 complex
traits from summary association data", American Journal of Human Genetics 99 (2016), 139–153,
https://doi.org/10.1016/j.ajhg.2016.05.013 (PMC5005444). For the truncated form and local estimator,
see Equations 7–8; for independent loci and common truncation, see Equations 9–13; for a supplied
total, see Equations 14–15. Equation 7 does not state the matching-eigenpair hypotheses used here.
Equation 15 omits the covariance term for a random total. The approximate-eigenpair bounds, the
general per-direction expectation, the exact non-null variances and the 2 × 2 example are not in the
source. -/
public theorem truncatedSVDHeritability_estimators
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) :
    (∀ (p k : ℕ) (V Vhat : Matrix (Fin p) (Fin p) ℝ)
      (β : Fin p → ℝ) (B : Ω → Fin p → ℝ)
      (what : Fin p → ℝ) (u : Fin p → Fin p → ℝ),
      V.PosSemidef → (∀ j, V j j = 1) → Vhat.PosSemidef →
      (∀ j, Vhat j j = 1) → k ≤ p → k < Vhat.rank → n ≠ k →
      Antitone what →
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) →
      (∀ i, Vhat.mulVec (u i) = what i • u i) →
      (∀ i, i.val < k → 0 < what i) →
      (0 ≤ V.toQuadraticForm' β ∧ V.toQuadraticForm' β ≤ 1) →
      HasGaussianLaw B μ →
      (∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j) →
      (∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ =
        (1 - V.toQuadraticForm' β) / n * V j l) →
      let h := V.toQuadraticForm' β
      let g := fun ω => truncatedForm k what u (B ω)
      let A := truncatedPrecision k what u
      (∀ b, A.toQuadraticForm' b = truncatedForm k what u b) ∧
      (∀ b, heritabilityEstimator n k A b =
        ((n : ℝ) * truncatedForm k what u b - k) / ((n : ℝ) - k)) ∧
      MemLp g 2 μ ∧
      (∀ i, i.val < k →
        (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
          ((1 - h) / n * V.toQuadraticForm' (u i) +
            dotProduct (u i) (V.mulVec β) ^ 2) / what i) ∧
      (∀ (w : Fin p → ℝ),
        (∀ i, i.val < k → V.mulVec (u i) = w i • u i) →
        (∀ i, i.val < k →
          (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
            ((1 - h) * w i / n + w i ^ 2 * dotProduct (u i) β ^ 2) / what i) ∧
        (β = 0 → ∀ i, i.val < k →
          (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
            w i / ((n : ℝ) * what i)) ∧
        ((∀ i, i.val < k → what i = w i) →
          let S := retainedSignal k w u β
          (∫ ω, g ω ∂μ) = (k : ℝ) * (1 - h) / n + S ∧
          0 ≤ S ∧ S ≤ h ∧
          (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) =
            ((n : ℝ) * S - (k : ℝ) * h) / ((n : ℝ) - k) ∧
          (S = h → (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) = h) ∧
          (β = 0 → variance g μ = 2 * (k : ℝ) / (n : ℝ) ^ 2 ∧
            variance (fun ω => heritabilityEstimator n k A (B ω)) μ =
              2 * (k : ℝ) / ((n : ℝ) - k) ^ 2))) ∧
      (∀ (δ η : ℝ), 0 ≤ δ → 0 ≤ η →
        (∀ i, i.val < k →
          |V.toQuadraticForm' (u i) / what i - 1| ≤ δ) →
        (∀ i, i.val < k →
          |dotProduct (u i) (V.mulVec β) - what i * dotProduct (u i) β| ≤ η) →
        (|(∫ ω, g ω ∂μ) -
          ((k : ℝ) * (1 - h) / n + retainedSignal k what u β)| ≤
            (k : ℝ) * (1 - h) / n * δ +
              ∑ i : Fin p with i.val < k,
                η * (2 * |dotProduct (u i) β| + η / what i)) ∧
        |(∫ ω, heritabilityEstimator n k A (B ω) ∂μ) -
          ((n : ℝ) * retainedSignal k what u β - (k : ℝ) * h) /
            ((n : ℝ) - k)| ≤
          |(n : ℝ) / ((n : ℝ) - k)| *
            ((k : ℝ) * (1 - h) / n * δ +
              ∑ i : Fin p with i.val < k,
                η * (2 * |dotProduct (u i) β| + η / what i)))) ∧
    (∀ (m : ℕ) (p : Fin m → ℕ)
      (V Vhat : (i : Fin m) → Matrix (Fin (p i)) (Fin (p i)) ℝ)
      (β : (i : Fin m) → Fin (p i) → ℝ)
      (X B : (i : Fin m) → Ω → Fin (p i) → ℝ) (ε : Ω → ℝ)
      (k : Fin m → ℕ) (w : (i : Fin m) → Fin (p i) → ℝ)
      (u : (i : Fin m) → Fin (p i) → Fin (p i) → ℝ),
      (∀ i, (V i).PosSemidef ∧ ∀ j, V i j j = 1) →
      (∀ i, (Vhat i).PosSemidef ∧ ∀ j, Vhat i j j = 1) →
      (∀ i, k i ≤ p i ∧ k i < (Vhat i).rank ∧ n ≠ k i) →
      (n : ℝ) ≠ ∑ i, (k i : ℝ) →
      (∀ i, Antitone (w i)) →
      (∀ i j l, dotProduct (u i j) (u i l) = if j = l then 1 else 0) →
      (∀ i j, (Vhat i).mulVec (u i j) = w i j • u i j) →
      (∀ i j, j.val < k i → 0 < w i j) →
      (∀ i j, MemLp (fun ω => X i ω j) 2 μ) →
      (∀ i j, (∫ ω, X i ω j ∂μ) = 0) →
      (∀ i j l, covariance (fun ω => X i ω j) (fun ω => X i ω l) μ = V i j l) →
      (∀ i j, i ≠ j → IndepFun (X i) (X j) μ) →
      (∀ i, IndepFun (X i) ε μ) → MemLp ε 2 μ →
      variance (fun ω => (∑ i, dotProduct (β i) (X i ω)) + ε ω) μ = 1 →
      (∀ i, HasGaussianLaw (B i) μ) →
      (∀ i j, i ≠ j → IndepFun (B i) (B j) μ) →
      (∀ i j, (∫ ω, B i ω j ∂μ) = (V i).mulVec (β i) j) →
      (∀ i j l, covariance (fun ω => B i ω j) (fun ω => B i ω l) μ =
        (1 - ∑ t, (V t).toQuadraticForm' (β t)) / n * V i j l) →
      let h := fun i => (V i).toQuadraticForm' (β i)
      let H := ∑ i, h i
      let Y := fun i ω => dotProduct (β i) (X i ω)
      let y := fun ω => (∑ i, Y i ω) + ε ω
      let g := fun i ω => truncatedForm (k i) (w i) (u i) (B i ω)
      let T := fun ω => genomeEstimator n k (fun i => g i ω)
      (∀ i, MemLp (Y i) 2 μ ∧ variance (Y i) μ = h i) ∧
      variance y μ = (∑ i, h i) + variance ε μ ∧
      variance ε μ = 1 - H ∧ 0 ≤ H ∧ H ≤ 1 ∧
      (∀ i, MemLp (g i) 2 μ) ∧
      (∀ ω a, CoupledEstimates n k (fun i => g i ω) a ↔
        ∀ i, a i = knownTotalEstimator n (k i) (g i ω) (T ω)) ∧
      (∀ ω, CoupledEstimates n k (fun i => g i ω)
        (fun i => knownTotalEstimator n (k i) (g i ω) (T ω))) ∧
      (∀ ω, (∑ i, knownTotalEstimator n (k i) (g i ω) (T ω)) = T ω) ∧
      variance T μ = ((n : ℝ) / ((n : ℝ) - ∑ i, (k i : ℝ))) ^ 2 *
        ∑ i, variance (g i) μ ∧
      (∀ (K : ℕ), (∀ i, k i = K) →
        (∀ ω, T ω = (n : ℝ) / ((n : ℝ) - (m : ℝ) * K) * (∑ i, g i ω) -
          ((m : ℝ) * K) / ((n : ℝ) - (m : ℝ) * K)) ∧
        reportedGenomeVariance n m K =
          ((n : ℝ) / ((n : ℝ) - (m : ℝ) * K)) ^ 2 *
            (2 * (m : ℝ) * K / ((n : ℝ) - K) ^ 2)) ∧
      ((∀ i j, j.val < k i → (V i).mulVec (u i j) = w i j • u i j) →
        (∀ i, (∫ ω, g i ω ∂μ) =
          (k i : ℝ) * (1 - H) / n + retainedSignal (k i) (w i) (u i) (β i)) ∧
        (∀ i, (∫ ω, knownTotalEstimator n (k i) (g i ω) H ∂μ) =
          retainedSignal (k i) (w i) (u i) (β i)) ∧
        (∀ i, variance (g i) μ =
          2 * (k i : ℝ) * (1 - H) ^ 2 / (n : ℝ) ^ 2 +
            4 * (1 - H) / n * retainedSignal (k i) (w i) (u i) (β i)) ∧
        ((∀ i, β i = 0) → variance T μ =
          2 * (∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ)) ^ 2)) ∧
      (∀ i, variance (fun ω => knownTotalEstimator n (k i) (g i ω) H) μ =
        variance (g i) μ) ∧
      (∀ (R : Ω → ℝ), MemLp R 2 μ → ∀ i,
        variance (fun ω => knownTotalEstimator n (k i) (g i ω) (R ω)) μ =
          variance (g i) μ + ((k i : ℝ) / n) ^ 2 * variance R μ +
            2 * ((k i : ℝ) / n) * covariance (g i) R μ ∧
        (covariance (g i) R μ = 0 →
          variance (fun ω => knownTotalEstimator n (k i) (g i ω) (R ω)) μ =
            variance (g i) μ + ((k i : ℝ) / n) ^ 2 * variance R μ))) ∧
    (∀ (m k : ℕ), (m : ℝ) * k < n →
      ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k) < 2 ↔ 2 * (m : ℝ) * k < n)) ∧
    (let V : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2
     let Vhat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 4
     V.PosSemidef ∧ Vhat.PosSemidef ∧
       ∃ v : Fin 2 → ℝ, dotProduct v v = 1 ∧
         V.mulVec v = (3 / 2 : ℝ) • v ∧ Vhat.mulVec v = (5 / 4 : ℝ) • v ∧
         ((3 / 2) / (5 / 4) : ℝ) = 6 / 5 ∧ (6 / 5 : ℝ) ≠ 1)
    := by
  classical
  refine ⟨?_, ?_, fun m k h => amplification n m k h, reference_mismatch⟩
  · intro p k V Vhat β B what u hV hdiag hVhat hdiaghat hkp hkr hnk
      hwhat hu hVhatu hpos hh hB hmean hcov
    dsimp only
    refine ⟨precision_form k what u, ?_, truncated_memLp k what u B hB, ?_, ?_, ?_⟩
    · intro b
      rw [heritabilityEstimator, precision_form]
    · intro i hi
      rw [integral_div]
      rw [direction_second_moment V (V.mulVec β) (u i)
        ((1 - V.toQuadraticForm' β) / n) B hB hmean hcov]
    · intro w hVu
      have hunit (i : Fin p) : dotProduct (u i) (u i) = 1 := by
        simpa only [ite_true] using hu i i
      have hQ (i : Fin p) (hi : i.val < k) : V.toQuadraticForm' (u i) = w i := by
        rw [quadratic_form, hVu i hi, dotProduct_smul, smul_eq_mul, hunit, mul_one]
      have hs := hV.isHermitian
      change V.conjTranspose = V at hs
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hs
      have hdot (i : Fin p) (hi : i.val < k) :
          dotProduct (u i) (V.mulVec β) = w i * dotProduct (u i) β := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, hVu i hi,
          smul_dotProduct, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [integral_div, direction_second_moment V (V.mulVec β) (u i)
          ((1 - V.toQuadraticForm' β) / n) B hB hmean hcov, hQ i hi, hdot i hi]
        ring
      · intro hb i hi
        rw [integral_div, direction_second_moment V (V.mulVec β) (u i)
          ((1 - V.toQuadraticForm' β) / n) B hB hmean hcov, hQ i hi, hdot i hi, hb]
        simp only [map_zero, dotProduct_zero, sub_zero]
        ring
      · intro hmatch
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
        have hd : (n : ℝ) - k ≠ 0 := by
          apply sub_ne_zero.mpr
          exact_mod_cast hnk
        have hterm (i : Fin p) (hi : i.val < k) :
            (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
              (1 - V.toQuadraticForm' β) / n + w i * dotProduct (u i) β ^ 2 := by
          rw [integral_div, direction_second_moment V (V.mulVec β) (u i)
            ((1 - V.toQuadraticForm' β) / n) B hB hmean hcov, hQ i hi, hdot i hi,
            hmatch i hi]
          have hw : w i ≠ 0 := by rw [← hmatch i hi]; exact (hpos i hi).ne'
          field_simp
        have hg : (∫ ω, truncatedForm k what u (B ω) ∂μ) =
            (k : ℝ) * (1 - V.toQuadraticForm' β) / n + retainedSignal k w u β := by
          have hsq (i : Fin p) : Integrable
              (fun ω => dotProduct (u i) (B ω) ^ 2 / what i) μ := by
            have hi2 : MemLp (fun ω => dotProduct (u i) (B ω)) 2 μ :=
              memLp_finsetSum Finset.univ fun j _ => (hB.eval j).memLp_two.const_mul (u i j)
            exact hi2.integrable_sq.div_const (what i)
          unfold truncatedForm
          rw [integral_finsetSum _ fun i _ => hsq i]
          calc
            _ = ∑ i : Fin p with i.val < k,
                ((1 - V.toQuadraticForm' β) / n + w i * dotProduct (u i) β ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hterm i (Finset.mem_filter.mp hi).2
            _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Fin.card_filter_val_lt,
                Nat.min_eq_right hkp, nsmul_eq_mul, retainedSignal]
              ring
        have hE : (∫ ω, heritabilityEstimator n k (truncatedPrecision k what u) (B ω) ∂μ) =
            ((n : ℝ) * retainedSignal k w u β - (k : ℝ) * V.toQuadraticForm' β) /
              ((n : ℝ) - k) := by
          simp_rw [heritabilityEstimator, precision_form]
          rw [integral_div, integral_sub
            (((truncated_memLp k what u B hB).integrable (by norm_num)).const_mul (n : ℝ))
            (integrable_const (k : ℝ)), integral_const_mul, hg, integral_const]
          have hμ : μ.real Set.univ = 1 := by simp
          rw [hμ]
          field_simp
          ring
        refine ⟨hg, ?_, signal_le k w u β V hV hu hVu, hE, ?_, ?_⟩
        · apply Finset.sum_nonneg
          intro i hi
          have hwi : 0 ≤ w i := by
            rw [← hmatch i (Finset.mem_filter.mp hi).2]
            exact (hpos i (Finset.mem_filter.mp hi).2).le
          exact mul_nonneg hwi (sq_nonneg _)
        · intro hS
          rw [hE, hS]
          field_simp
        · intro hb
          have hhe : ∀ i, i.val < k → V.mulVec (u i) = what i • u i := by
            intro i hi
            rw [hmatch i hi]
            exact hVu i hi
          have hvar := matching_variance k hkp V hV.isHermitian β what u B
            ((1 - V.toQuadraticForm' β) / n) hB hmean hcov hu hhe hpos
          have hnull : variance (fun ω => truncatedForm k what u (B ω)) μ =
              2 * (k : ℝ) / (n : ℝ) ^ 2 := by
            simp only [hb, map_zero, sub_zero, retainedSignal, dotProduct_zero,
              zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, add_zero] at hvar
            convert hvar using 1
            field_simp
          refine ⟨hnull, ?_⟩
          have hf : (fun ω => heritabilityEstimator n k (truncatedPrecision k what u) (B ω)) =
              (fun ω => (n : ℝ) / ((n : ℝ) - k) * truncatedForm k what u (B ω) -
                (k : ℝ) / ((n : ℝ) - k)) := by
            funext ω
            rw [heritabilityEstimator, precision_form, sub_div, mul_div_right_comm]
          rw [hf, variance_sub_const
            ((truncated_memLp k what u B hB).const_mul _).aestronglyMeasurable,
            variance_const_mul, hnull]
          field_simp
    · intro δ η hδ hη hnoise hsignal
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hd : (n : ℝ) - k ≠ 0 := by
        apply sub_ne_zero.mpr
        exact_mod_cast hnk
      let c := (1 - V.toQuadraticForm' β) / (n : ℝ)
      have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hh.2) (Nat.cast_nonneg n)
      have hterm (i : Fin p) (hi : i.val < k) :
          |(∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) -
              (c + what i * dotProduct (u i) β ^ 2)| ≤
            c * δ + η * (2 * |dotProduct (u i) β| + η / what i) := by
        rw [integral_div, direction_second_moment V (V.mulVec β) (u i) c B hB hmean hcov]
        have ha : (c * V.toQuadraticForm' (u i) + dotProduct (u i) (V.mulVec β) ^ 2) /
            what i - (c + what i * dotProduct (u i) β ^ 2) =
            c * (V.toQuadraticForm' (u i) / what i - 1) +
              (dotProduct (u i) (V.mulVec β) ^ 2 / what i - what i * dotProduct (u i) β ^ 2) := by
          ring
        rw [ha]
        apply (abs_add_le _ _).trans
        apply add_le_add
        · rw [abs_mul, abs_of_nonneg hc]
          exact mul_le_mul_of_nonneg_left (hnoise i hi) hc
        · exact signal_error _ _ _ _ (hpos i hi) hη (hsignal i hi)
      have hsq (i : Fin p) : Integrable
          (fun ω => dotProduct (u i) (B ω) ^ 2 / what i) μ := by
        have hi2 : MemLp (fun ω => dotProduct (u i) (B ω)) 2 μ :=
          memLp_finsetSum Finset.univ fun j _ => (hB.eval j).memLp_two.const_mul (u i j)
        exact hi2.integrable_sq.div_const (what i)
      have hg : (∫ ω, truncatedForm k what u (B ω) ∂μ) =
          ∑ i : Fin p with i.val < k, (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) := by
        unfold truncatedForm
        rw [integral_finsetSum _ fun i _ => hsq i]
      have href : (∑ i : Fin p with i.val < k, (c + what i * dotProduct (u i) β ^ 2)) =
          (k : ℝ) * (1 - V.toQuadraticForm' β) / n + retainedSignal k what u β := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Fin.card_filter_val_lt,
          Nat.min_eq_right hkp, nsmul_eq_mul, retainedSignal, c]
        ring
      have hbound : |(∫ ω, truncatedForm k what u (B ω) ∂μ) -
          ((k : ℝ) * (1 - V.toQuadraticForm' β) / n + retainedSignal k what u β)| ≤
          (k : ℝ) * (1 - V.toQuadraticForm' β) / n * δ +
            ∑ i : Fin p with i.val < k, η * (2 * |dotProduct (u i) β| + η / what i) := by
        rw [hg, ← href, ← Finset.sum_sub_distrib]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ i : Fin p with i.val < k,
              (c * δ + η * (2 * |dotProduct (u i) β| + η / what i)) := by
            apply Finset.sum_le_sum
            intro i hi
            exact hterm i (Finset.mem_filter.mp hi).2
          _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Fin.card_filter_val_lt,
              Nat.min_eq_right hkp, nsmul_eq_mul, c]
            ring
      refine ⟨hbound, ?_⟩
      have hE : (∫ ω, heritabilityEstimator n k (truncatedPrecision k what u) (B ω) ∂μ) =
          ((n : ℝ) * (∫ ω, truncatedForm k what u (B ω) ∂μ) - k) / ((n : ℝ) - k) := by
        simp_rw [heritabilityEstimator, precision_form]
        rw [integral_div, integral_sub
          (((truncated_memLp k what u B hB).integrable (by norm_num)).const_mul (n : ℝ))
          (integrable_const (k : ℝ)), integral_const_mul, integral_const]
        simp
      have herr : ((n : ℝ) * (∫ ω, truncatedForm k what u (B ω) ∂μ) - k) / ((n : ℝ) - k) -
          ((n : ℝ) * retainedSignal k what u β - (k : ℝ) * V.toQuadraticForm' β) /
            ((n : ℝ) - k) = (n : ℝ) / ((n : ℝ) - k) *
              ((∫ ω, truncatedForm k what u (B ω) ∂μ) -
                ((k : ℝ) * (1 - V.toQuadraticForm' β) / n + retainedSignal k what u β)) := by
        field_simp
        ring
      rw [hE, herr, abs_mul]
      exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  · intro m p V Vhat β X B ε k w u hV hVhat hk hden hw hu he hpos
      hX hXm hXc hXi hXε hε hy hB hBi hBm hBc
    dsimp only
    have hmg (i : Fin m) : MemLp (fun ω => truncatedForm (k i) (w i) (u i) (B i ω)) 2 μ :=
      truncated_memLp (k i) (w i) (u i) (B i) (hB i)
    have hmY (i : Fin m) : MemLp (fun ω => dotProduct (β i) (X i ω)) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ => (hX i j).const_mul (β i j)
    have hvY (i : Fin m) : variance (fun ω => dotProduct (β i) (X i ω)) μ =
        (V i).toQuadraticForm' (β i) := by
      change variance (fun ω => ∑ j, β i j * X i ω j) μ = _
      rw [variance_fun_sum (fun j => (hX i j).const_mul (β i j)), quadratic_form]
      simp_rw [covariance_const_mul_left, covariance_const_mul_right, hXc]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hiY (i j : Fin m) (hij : i ≠ j) :
        IndepFun (fun ω => dotProduct (β i) (X i ω))
          (fun ω => dotProduct (β j) (X j ω)) μ :=
      by
        simpa only [Function.comp_def] using
          (hXi i j hij).comp
            (show Measurable (fun x : Fin (p i) → ℝ => dotProduct (β i) x) by
              unfold dotProduct; fun_prop)
            (show Measurable (fun x : Fin (p j) → ℝ => dotProduct (β j) x) by
              unfold dotProduct; fun_prop)
    have hiYε (i : Fin m) : IndepFun (fun ω => dotProduct (β i) (X i ω)) ε μ :=
      by
        simpa only [Function.comp_def, id_eq] using
          (hXε i).comp
            (show Measurable (fun x : Fin (p i) → ℝ => dotProduct (β i) x) by
              unfold dotProduct; fun_prop) measurable_id
    have hsumY : variance (fun ω => ∑ i, dotProduct (β i) (X i ω)) μ =
        ∑ i, (V i).toQuadraticForm' (β i) := by
      have hh := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hmY i)
        (fun i _ j _ hij => hiY i j hij)
      have hfn : (∑ i, fun ω => dotProduct (β i) (X i ω)) =
          (fun ω => ∑ i, dotProduct (β i) (X i ω)) := by
        ext ω
        simp only [Finset.sum_apply]
      rw [hfn] at hh
      simpa only [hvY] using hh
    have hcovY : covariance (fun ω => ∑ i, dotProduct (β i) (X i ω)) ε μ = 0 := by
      rw [covariance_fun_sum_left hmY hε]
      simp only [fun i => (hiYε i).covariance_eq_zero (hmY i) hε, Finset.sum_const_zero]
    have hdecomp : variance (fun ω => (∑ i, dotProduct (β i) (X i ω)) + ε ω) μ =
        (∑ i, (V i).toQuadraticForm' (β i)) + variance ε μ := by
      rw [variance_fun_add (memLp_finsetSum Finset.univ fun i _ => hmY i) hε,
        hsumY, hcovY]
      ring
    have hres : variance ε μ = 1 - ∑ i, (V i).toQuadraticForm' (β i) := by
      linarith [hy, hdecomp]
    have hvarT : variance (fun ω => genomeEstimator n k
        (fun i => truncatedForm (k i) (w i) (u i) (B i ω))) μ =
        ((n : ℝ) / ((n : ℝ) - ∑ i, (k i : ℝ))) ^ 2 *
          ∑ i, variance (fun ω => truncatedForm (k i) (w i) (u i) (B i ω)) μ := by
      have hiG (i j : Fin m) (hij : i ≠ j) :
          IndepFun (fun ω => truncatedForm (k i) (w i) (u i) (B i ω))
            (fun ω => truncatedForm (k j) (w j) (u j) (B j ω)) μ :=
        by
          simpa only [Function.comp_def] using
            (hBi i j hij).comp
              (show Measurable (fun x : Fin (p i) → ℝ => truncatedForm (k i) (w i) (u i) x) by
                unfold truncatedForm dotProduct; fun_prop)
              (show Measurable (fun x : Fin (p j) → ℝ => truncatedForm (k j) (w j) (u j) x) by
                unfold truncatedForm dotProduct; fun_prop)
      have hsumG := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hmg i)
        (fun i _ j _ hij => hiG i j hij)
      have hfn : (∑ i, fun ω => truncatedForm (k i) (w i) (u i) (B i ω)) =
          (fun ω => ∑ i, truncatedForm (k i) (w i) (u i) (B i ω)) := by
        ext ω
        simp only [Finset.sum_apply]
      rw [hfn] at hsumG
      have hT : (fun ω => genomeEstimator n k
          (fun i => truncatedForm (k i) (w i) (u i) (B i ω))) =
          (fun ω => (n : ℝ) / ((n : ℝ) - ∑ i, (k i : ℝ)) *
            (∑ i, truncatedForm (k i) (w i) (u i) (B i ω)) -
              (∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ))) := by
        funext ω
        unfold genomeEstimator
        rw [sub_div, mul_div_right_comm]
      rw [hT, variance_sub_const
        ((memLp_finsetSum Finset.univ fun i _ => hmg i).const_mul _).aestronglyMeasurable,
        variance_const_mul, hsumG]
    refine ⟨fun i => ⟨hmY i, hvY i⟩, hdecomp, hres, ?_, ?_, hmg,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => by
        simpa only [quadratic_form, star_trivial] using (hV i).1.dotProduct_mulVec_nonneg (β i)
    · linarith [variance_nonneg ε μ]
    · intro ω a
      exact coupled_iff n hn k (fun i => truncatedForm (k i) (w i) (u i) (B i ω)) a
        (fun i => (hk i).2.2) hden
    · intro ω
      apply (coupled_iff n hn k _ _ (fun i => (hk i).2.2) hden).mpr
      intro i
      rfl
    · intro ω
      exact sum_known_total n hn k _ hden
    · exact hvarT
    · intro K hK
      constructor
      · intro ω
        unfold genomeEstimator
        simp only [hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [sub_div, mul_div_right_comm]
      · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
        unfold reportedGenomeVariance heritabilityVariance
        field_simp
        ring
    · intro hmatch
      have hmeans (i : Fin m) :
          (∫ ω, truncatedForm (k i) (w i) (u i) (B i ω) ∂μ) =
            (k i : ℝ) * (1 - ∑ t, (V t).toQuadraticForm' (β t)) / n +
              retainedSignal (k i) (w i) (u i) (β i) := by
        convert matching_mean (k i) (hk i).1 (V i) (hV i).1.isHermitian
          (β i) (w i) (u i) (B i) ((1 - ∑ t, (V t).toQuadraticForm' (β t)) / n)
          (hB i) (hBm i) (hBc i) (hu i) (hmatch i) (hpos i) using 1
        ring
      have hvars : ∀ i, variance (fun ω => truncatedForm (k i) (w i) (u i) (B i ω)) μ =
          2 * (k i : ℝ) * (1 - ∑ t, (V t).toQuadraticForm' (β t)) ^ 2 / (n : ℝ) ^ 2 +
            4 * (1 - ∑ t, (V t).toQuadraticForm' (β t)) / n *
              retainedSignal (k i) (w i) (u i) (β i) := by
        intro i
        convert matching_variance (k i) (hk i).1 (V i) (hV i).1.isHermitian
          (β i) (w i) (u i) (B i) ((1 - ∑ t, (V t).toQuadraticForm' (β t)) / n)
          (hB i) (hBm i) (hBc i) (hu i) (hmatch i) (hpos i) using 1
        ring
      refine ⟨hmeans, ?_, hvars, ?_⟩
      · intro i
        unfold knownTotalEstimator
        rw [integral_sub ((hmg i).integrable (by norm_num)) (integrable_const _),
          hmeans, integral_const]
        have hμ : μ.real Set.univ = 1 := by simp
        rw [hμ]
        simp only [one_smul]
        ring
      · intro hb
        have hH : (∑ t, (V t).toQuadraticForm' (β t)) = 0 := by
          simp only [hb, map_zero, Finset.sum_const_zero]
        have hS (i : Fin m) : retainedSignal (k i) (w i) (u i) (β i) = 0 := by
          simp only [hb, retainedSignal, dotProduct_zero, zero_pow two_ne_zero, mul_zero,
            Finset.sum_const_zero]
        rw [hvarT]
        simp_rw [hvars, hH, hS]
        simp only [sub_zero, one_pow, mul_one, mul_zero, add_zero]
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
        have hd : (n : ℝ) - ∑ i, (k i : ℝ) ≠ 0 := sub_ne_zero.mpr hden
        field_simp
    · intro i
      exact variance_sub_const (hmg i).aestronglyMeasurable _
    · intro R hR i
      unfold knownTotalEstimator
      have hc : MemLp (fun ω => (k i : ℝ) / n * (1 - R ω)) 2 μ :=
        ((memLp_const 1).sub hR).const_mul _
      rw [variance_fun_sub (hmg i) hc, variance_const_mul,
        variance_const_sub hR.aestronglyMeasurable 1, covariance_const_mul_right,
        covariance_const_sub_right (hR.integrable (by norm_num)) 1]
      constructor
      · ring
      · intro hcov
        rw [hcov]
        ring

end WantedExt.Biology.TruncatedSVDHeritabilityWanted
