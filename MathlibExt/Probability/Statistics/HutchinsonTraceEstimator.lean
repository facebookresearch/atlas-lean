/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Matrix.Spectrum
import MathlibExt.Probability.Distributions.ChiSquare
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Hutchinson's randomized trace estimator

For any finite real square matrix and mean-zero probes with square-integrable coordinates and
identity second-moment matrix, a probe quadratic form is unbiased for the trace. The average of
any positive number of copies is also unbiased, even without independence. For a real symmetric
matrix `A`, the quadratic form of a standard Gaussian probe has variance `2 tr(A²)`, which is
divided by `B` when averaging `B > 0` independent probes. The Gram and symmetric-square cases
also have pointwise squared-norm formulas. Empty matrix dimensions are allowed.

## References

* M.F. Hutchinson, *A Stochastic Estimator of the Trace of the Influence Matrix for Laplacian
  Smoothing Splines*, Communications in Statistics – Simulation and Computation 18 (1989),
  1059–1076. https://doi.org/10.1080/03610918908812806
* Yue Wu and Sriram Sankararaman, *A scalable estimator of SNP heritability for biobank-scale data*,
  Bioinformatics 34 (2018), i187–i194, §2.2, equations (9)–(10) and Appendix A2;
  Appendix A5, Lemma 1 for Gaussian quadratic-form covariance.
  https://doi.org/10.1093/bioinformatics/bty253
-/

public section

noncomputable section

open MeasureTheory Matrix WithLp
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]

private theorem measurable_quadratic (A : Matrix ι ι ℝ) : Measurable (fun x => x ⬝ᵥ A *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private theorem integral_quadratic {μ : Measure Ω} [DecidableEq ι] (A : Matrix ι ι ℝ)
    {z : Ω → ι → ℝ} (hz : ∀ i, MemLp (fun ω => z ω i) 2 μ)
    (hsecond : ∀ i j, (∫ ω, z ω i * z ω j ∂μ) = if i = j then 1 else 0) :
    Integrable (fun ω => z ω ⬝ᵥ A *ᵥ z ω) μ ∧ (∫ ω, z ω ⬝ᵥ A *ᵥ z ω ∂μ) = A.trace := by
  have hint (i j : ι) : Integrable (fun ω => A i j * (z ω i * z ω j)) μ :=
    ((hz i).integrable_mul (hz j)).const_mul _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp_rw [show ∀ (ω : Ω) (i j : ι), z ω i * (A i j * z ω j) = A i j * (z ω i * z ω j)
    from fun ω i j => by ac_rfl]
  have hi (i : ι) := integrable_finsetSum Finset.univ fun j _ => hint i j
  refine ⟨integrable_finsetSum Finset.univ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ => hi i]
  simp_rw [integral_finsetSum Finset.univ fun j _ => hint _ j, integral_const_mul, hsecond]
  simp [Matrix.trace, mul_ite]

private theorem integral_average {μ : Measure Ω} (A : Matrix ι ι ℝ) {z : Ω → ι → ℝ}
    (hint : Integrable (fun ω => z ω ⬝ᵥ A *ᵥ z ω) μ)
    (hmean : (∫ ω, z ω ⬝ᵥ A *ᵥ z ω ∂μ) = A.trace)
    {B : ℕ} (hB : 0 < B) (Z : Fin B → Ω → ι → ℝ) (hz : AEMeasurable z μ)
    (hZ : ∀ b, HasLaw (Z b) (μ.map z) μ) :
    (∫ ω, (B : ℝ)⁻¹ * ∑ b, Z b ω ⬝ᵥ A *ᵥ Z b ω ∂μ) = A.trace := by
  have hq := (measurable_quadratic A).aestronglyMeasurable (μ := μ.map z)
  have hpush : Integrable (fun x => x ⬝ᵥ A *ᵥ x) (μ.map z) :=
    (integrable_map_measure hq hz).2 hint
  have hcopy (b : Fin B) : (∫ ω, Z b ω ⬝ᵥ A *ᵥ Z b ω ∂μ) = A.trace :=
    ((hZ b).integral_comp hq).trans ((integral_map hz hq).trans hmean)
  have hZint (b : Fin B) : Integrable (fun ω => Z b ω ⬝ᵥ A *ᵥ Z b ω) μ :=
    (hZ b).integrable_fun_comp hpush
  rw [integral_const_mul, integral_finsetSum Finset.univ fun b _ => hZint b]
  simp only [hcopy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB' : (B : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hB', one_mul]

private theorem gram_quadratic (M : Matrix ι κ ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M * Mᵀ) *ᵥ x = ‖toLp 2 (Mᵀ *ᵥ x)‖ ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private theorem std_normal_sq_moments :
    MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) ∧
    Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 2 := by
  have h : HasLaw (fun x : ℝ => x ^ 2) (gammaMeasure (1 / 2) (1 / 2)) (gaussianReal 0 1) :=
    ⟨by fun_prop, by simpa [chiSquareMeasure] using gaussianReal_map_sq⟩
  exact ⟨h.memLp (memLp_id_gammaMeasure (by norm_num) (by norm_num)),
    h.variance_eq.trans (by rw [variance_id_gammaMeasure (by norm_num) (by norm_num)]; norm_num)⟩

private theorem gaussian_quadratic {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    MemLp (fun x => x ⬝ᵥ A *ᵥ x) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
    Var[fun x => x ⬝ᵥ A *ᵥ x; Measure.pi fun _ : ι => gaussianReal 0 1] = 2 * (A * A).trace := by
  classical
  let Q := hA.eigenvectorUnitary
  let P : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  let f (x : ι → ℝ) := x ⬝ᵥ A *ᵥ x
  let Y (i : ι) (t : ℝ) := hA.eigenvalues i * t ^ 2
  let R (x : ι → ℝ) := (Q : Matrix ι ι ℝ) *ᵥ x
  have hR : Measurable R := Measurable.of_eval fun i => by
    change Measurable (fun x : ι → ℝ => ∑ j, (Q : Matrix ι ι ℝ) i j * x j)
    fun_prop
  have hrot : HasLaw R P P := ⟨hR.aemeasurable, by
    have hstd : P.map (fun x => toLp 2 (R x)) = stdGaussian (EuclideanSpace ℝ ι) := by
      rw [stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis]
      congr 1
      funext x
      apply PiLp.ext
      intro i
      simp [R, Q, Matrix.mulVec, dotProduct, mul_comm]
    calc
      P.map R = (P.map (fun x => toLp 2 (R x))).map (ofLp (p := 2)) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = P := by
        rw [hstd, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
        simp [P, Function.comp_def]⟩
  let C := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star Q)
  have hd : C A = diagonal hA.eigenvalues := by
    simpa [C, Q, Function.comp_def] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have htrace (T : Matrix ι ι ℝ) : (C T).trace = T.trace := by
    have hQ : (Q : Matrix ι ι ℝ) * star (Q : Matrix ι ι ℝ) = 1 := by
      simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self Q
    rw [show C T = star (Q : Matrix ι ι ℝ) * T * Q from Unitary.conjStarAlgAut_star_apply Q T,
      Matrix.trace_mul_cycle, hQ, one_mul]
  have htr : (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
    rw [← htrace (A * A), map_mul, hd, diagonal_mul_diagonal]
    simp [Matrix.trace, sq]
  have hform : (fun x => f (R x)) = fun x => ∑ i, Y i (x i) := by
    funext x
    have hdiag : (Q : Matrix ι ι ℝ)ᵀ * A * Q = diagonal hA.eigenvalues := by
      simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, C] using hd
    change R x ⬝ᵥ A *ᵥ R x = _
    simp only [R]
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hdiag]
    simp only [dotProduct, mulVec_diagonal, Y]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hY (i : ι) : MemLp (Y i) 2 (gaussianReal 0 1) :=
    std_normal_sq_moments.1.const_mul _
  have hmem : MemLp (fun x => f (R x)) 2 P := by
    rw [hform]
    exact memLp_finsetSum _ fun i _ => (hY i).comp_measurePreserving (measurePreserving_eval _ i)
  have hvar : Var[fun x => f (R x); P] = 2 * (A * A).trace := by
    rw [hform, htr, Finset.mul_sum]
    have heq : (fun x : ι → ℝ => ∑ i, Y i (x i)) = ∑ i, fun x : ι → ℝ => Y i (x i) := by
      ext x
      simp
    rw [heq]
    change Var[∑ i, fun x : ι → ℝ => Y i (x i); Measure.pi fun _ : ι => gaussianReal 0 1] = _
    rw [variance_sum_pi hY]
    congr with i
    rw [show Y i = fun t => hA.eigenvalues i * t ^ 2 from rfl,
      variance_const_mul, std_normal_sq_moments.2, mul_comm]
  have hf : Measurable f := measurable_quadratic A
  change MemLp f 2 P ∧ Var[f; P] = _
  rw [← hrot.map_eq, memLp_map_measure_iff hf.aestronglyMeasurable hrot.aemeasurable,
    variance_map hf.aemeasurable hrot.aemeasurable]
  exact ⟨hmem, hvar⟩

private theorem gaussian_variance_average {μ : Measure Ω}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {B : ℕ} (hB : 0 < B) (Z : Fin B → Ω → ι → ℝ)
    (hind : iIndepFun Z μ) (hZ : ∀ b, HasLaw (Z b) (Measure.pi fun _ => gaussianReal 0 1) μ) :
    Var[fun ω => (B : ℝ)⁻¹ * ∑ b, Z b ω ⬝ᵥ A *ᵥ Z b ω; μ] = 2 * (A * A).trace / B := by
  let f (x : ι → ℝ) := x ⬝ᵥ A *ᵥ x
  let X (b : Fin B) (ω : Ω) := f (Z b ω)
  have hf : Measurable f := measurable_quadratic A
  have hX (b : Fin B) : MemLp (X b) 2 μ := (hZ b).memLp_comp (gaussian_quadratic hA).1
  have hi : iIndepFun X μ := hind.comp (fun _ => f) (fun _ => hf)
  have hvar (b : Fin B) : Var[X b; μ] = 2 * (A * A).trace := by
    rw [show X b = f ∘ Z b from rfl, ← variance_map hf.aemeasurable (hZ b).aemeasurable,
      (hZ b).map_eq]
    exact (gaussian_quadratic hA).2
  change Var[fun ω => (B : ℝ)⁻¹ * ∑ b, X b ω; μ] = _
  rw [variance_const_mul, show (fun ω => ∑ b, X b ω) = ∑ b, X b from by ext ω; simp,
    IndepFun.variance_sum (fun b _ => hX b) (fun _ _ _ _ h => hi.indepFun h)]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Hutchinson's randomized trace estimator.** On a probability space, for a finite real
square matrix `A` and a probe `z` with square-integrable coordinates, zero coordinate means, and
second moments `E[zᵢ zⱼ] = δᵢⱼ`, the expectation of `zᵀ A z` is `tr A`. The same holds for
`B⁻¹ ∑ b, Z_bᵀ A Z_b` when `B > 0` and each `Z_b` has the law of `z`; independence is not
needed for unbiasedness. If `A` is symmetric and `z` has the product standard normal law, then
`Var(zᵀ A z) = 2 tr(A²)`. For `B > 0` independent probes of that law the variance of the
average is `2 tr(A²) / B`. For any conformable rectangular real `M`, pointwise
`xᵀ (M Mᵀ) x = ‖Mᵀ x‖²`; for any symmetric real `K`, `xᵀ K² x = ‖K x‖²`. Norms are
Euclidean and matrix index types may be empty.

See Yue Wu and Sriram Sankararaman, *A scalable estimator of SNP heritability for biobank-scale
data*, §2.2, equations (9)–(10) and Appendix A2; Appendix A5, Lemma 1 for the Gaussian case. -/
theorem hutchinson_trace_estimator [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (∀ z : Ω → ι → ℝ, (∀ i, MemLp (fun ω => z ω i) 2 μ) →
      (∀ i, (∫ ω, z ω i ∂μ) = 0) →
      (∀ i j, (∫ ω, z ω i * z ω j ∂μ) = if i = j then 1 else 0) →
      (∫ ω, z ω ⬝ᵥ A *ᵥ z ω ∂μ) = A.trace ∧
        ∀ (B : ℕ), 0 < B → ∀ Z : Fin B → Ω → ι → ℝ,
          (∀ b, HasLaw (Z b) (μ.map z) μ) →
          (∫ ω, (B : ℝ)⁻¹ * ∑ b, Z b ω ⬝ᵥ A *ᵥ Z b ω ∂μ) = A.trace) ∧
    (A.IsSymm →
      (∀ z : Ω → ι → ℝ, HasLaw z (Measure.pi fun _ => gaussianReal 0 1) μ →
        Var[fun ω => z ω ⬝ᵥ A *ᵥ z ω; μ] = 2 * (A * A).trace) ∧
      (∀ (B : ℕ), 0 < B → ∀ Z : Fin B → Ω → ι → ℝ,
        iIndepFun Z μ → (∀ b, HasLaw (Z b) (Measure.pi fun _ => gaussianReal 0 1) μ) →
        Var[fun ω => (B : ℝ)⁻¹ * ∑ b, Z b ω ⬝ᵥ A *ᵥ Z b ω; μ] = 2 * (A * A).trace / B)) ∧
    (∀ (M : Matrix ι κ ℝ) (x : ι → ℝ), x ⬝ᵥ (M * Mᵀ) *ᵥ x = ‖toLp 2 (Mᵀ *ᵥ x)‖ ^ 2) ∧
    (∀ (K : Matrix ι ι ℝ), K.IsSymm → ∀ x : ι → ℝ, x ⬝ᵥ (K * K) *ᵥ x = ‖toLp 2 (K *ᵥ x)‖ ^ 2) := by
  refine ⟨?_, ?_, gram_quadratic, ?_⟩
  · intro z hz _ hsecond
    obtain ⟨hint, hmean⟩ := integral_quadratic A hz hsecond
    have hm : AEMeasurable z μ := AEMeasurable.of_eval fun i => (hz i).aemeasurable
    exact ⟨hmean, fun _ hB Z hZ => integral_average A hint hmean hB Z hm hZ⟩
  · intro hA
    have hAH : A.IsHermitian := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
      Matrix.IsSymm] using hA
    refine ⟨?_, fun B hB Z hind hZ => gaussian_variance_average hAH hB Z hind hZ⟩
    intro z hz
    change Var[(fun x => x ⬝ᵥ A *ᵥ x) ∘ z; μ] = _
    rw [← variance_map (measurable_quadratic A).aemeasurable hz.aemeasurable, hz.map_eq]
    exact (gaussian_quadratic hAH).2
  · intro K hK x
    simpa only [hK.eq] using gram_quadratic K x

end ProbabilityTheory
