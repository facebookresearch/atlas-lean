/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
public import MathlibExt.Probability.Distributions.CochranTheorem
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Coordinate bounds for Gaussian Wald ellipsoids

A single marginal of a centered Gaussian can certify undercoverage of an ellipsoid,
without diagonalizing either covariance matrix. Probabilities below use an open cutoff.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory.GaussianWald

/-- The quadratic Wald statistic is `zᵀ V⁻¹ z`, with the ordinary matrix inverse.
Inputs: `V` is a real square matrix indexed by a finite type and `z` is a real vector.
On singular matrices Lean's totalized inverse is zero.
Sources: Willis, *Confidence sets for phylogenetic trees*, arXiv:1607.08288v2, §4, (4). -/
noncomputable def statistic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := z ⬝ᵥ V⁻¹ *ᵥ z

/-- The bivariate Wald statistic dominates the squared standardized second coordinate.
Hypothesis: the symmetric matrix with entries `a,b;b,d` has `d > 0`.
Hypothesis: its determinant `ad-b²` is positive.
Inputs: `z` is any real pair.
Sources: derived here by completing the square for the quadratic form in Willis,
arXiv:1607.08288v2, §4, (4). -/
theorem snd_sq_div_le {a b d : ℝ} (hd : 0 < d) (hdet : 0 < a * d - b ^ 2)
    (z : Fin 2 → ℝ) : z 1 ^ 2 / d ≤ statistic !![a, b; b, d] z := by
  have hne := hdet.ne'
  rw [statistic, Matrix.inv_def, Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of,
    Ring.inverse_eq_inv]
  simp only [Fin.isValue, smul_of, smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty, cons_mulVec,
    cons_dotProduct, neg_mul, dotProduct_of_isEmpty, add_zero, empty_mulVec, dotProduct_cons,
    ge_iff_le]
  have hdet' : 0 < d * a - b ^ 2 := by simpa only [mul_comm d a] using hdet
  field_simp [hd, hdet, hdet', hne]
  change z 1 ^ 2 * (d * a - b ^ 2) ≤ d *
    (z 0 * (d * z 0 + -(b * z 1)) + z 1 * (-(z 0 * b) + a * z 1))
  nlinarith [sq_nonneg (d * z 0 - b * z 1)]

private theorem exp_neg_quadratic_bound (u : ℝ) (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos u)]
  have hpos : 0 ≤ 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have h := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hu) hpos
  nlinarith [sq_nonneg (u ^ 2)]

/-- A polynomial upper bound for the probability of a centered standard normal interval.
Hypothesis: the half-width `r` is nonnegative.
The bound is `2(r − r³/6 + r⁵/40)/√(2π)`, obtained by integrating a quartic density bound.
Sources: derived here from the normal density, Abramowitz and Stegun (1964), §26.2.1. -/
theorem std_normal_interval_upper {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Ioo (-r) r) ≤
      2 * (r - r ^ 3 / 6 + r ^ 5 / 40) / √(2 * π) := by
  have hab : -r ≤ r := by linarith
  have hpdf : (gaussianReal 0 1).real (Ioo (-r) r) =
      (√(2 * π))⁻¹ * ∫ x in (-r)..r, exp (-x ^ 2 / 2) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ =>
        gaussianPDFReal_nonneg _ _ _), intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    simp [gaussianPDFReal]
  have hle : (∫ x in (-r)..r, exp (-x ^ 2 / 2)) ≤
      ∫ x in (-r)..r, (1 - x ^ 2 / 2 + x ^ 4 / 8) := by
    apply intervalIntegral.integral_mono_on hab <;>
      try exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro x _
    convert exp_neg_quadratic_bound (x ^ 2 / 2) (by positivity) using 1 <;> ring_nf
  have hint : (∫ x in (-r)..r, (1 - x ^ 2 / 2 + x ^ 4 / 8)) =
      2 * (r - r ^ 3 / 6 + r ^ 5 / 40) := by
    let F : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 40
    have hd (x : ℝ) : HasDerivAt F (1 - x ^ 2 / 2 + x ^ 4 / 8) x := by
      dsimp [F]
      convert (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add
        (((hasDerivAt_id x).pow 5).div_const 40)) using 1 <;>
        first | (funext y; rfl) | (norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [F]
    ring
  rw [hpdf, ← div_eq_inv_mul, ← hint]
  exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)

/-- The outer probability of the acceptance set `{ω | Q ω < c}` is at most the standard
normal probability of `(-r, r)`. For a measurable acceptance set this bounds its ordinary
probability; measurability of `Q` is not required.
Hypothesis: `Y` has the standard normal law under the probability measure `P`.
Hypothesis: the constant `k` is positive.
Hypothesis: `k Y² ≤ Q` pointwise.
Hypothesis: the radius `r` is nonnegative.
Hypothesis: the cutoff `c` is at most `k r²`.
The bound does not require independence of `Y` and any other coordinate.
Sources: derived here by projecting the ellipsoid in Willis, arXiv:1607.08288v2, §4, (4). -/
theorem coverage_le_interval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Q : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P)
    {k r c : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hc : c ≤ k * r ^ 2)
    (hQ : ∀ ω, k * Y ω ^ 2 ≤ Q ω) :
    P.real {ω | Q ω < c} ≤ (gaussianReal 0 1).real (Ioo (-r) r) := by
  have hsub : {ω | Q ω < c} ⊆ Y ⁻¹' Ioo (-r) r := by
    intro ω hω
    have hsq : (Y ω) ^ 2 < r ^ 2 := (mul_lt_mul_iff_right₀ hk).1
      ((hQ ω).trans_lt ((show Q ω < c from hω).trans_le hc))
    exact abs_lt.mp (by simpa only [abs_of_nonneg hr] using sq_lt_sq.mp hsq)
  exact (measureReal_mono hsub).trans_eq (congrArg ENNReal.toReal
    (hY.measure_eq (p := fun y => y ∈ Ioo (-r) r) measurableSet_Ioo))


/-- Multiplication by an invertible covariance factor `L` preserves the squared Euclidean
length when measured with the matching precision `(L Lᵀ)⁻¹`.
Hypothesis: `L` is a square real matrix with nonzero determinant.
Inputs: `x` is a real vector on the same finite coordinate set.
Sources: derived here by matrix inversion; Cochran (1934), pp. 178–191, Gaussian quadratic forms. -/
theorem statistic_covariance_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (hL : L.det ≠ 0) (x : ι → ℝ) :
    statistic (L * L.transpose) (L *ᵥ x) = ∑ i, x i ^ 2 := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  have ht : IsUnit L.transpose.det := by simpa using hu
  rw [statistic, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    L.nonsing_inv_mul hu, Matrix.mul_one, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    Matrix.mul_nonsing_inv _ ht, Matrix.vecMul_one]
  simp [dotProduct, sq]

/-- The correctly standardized Gaussian Wald statistic has the chi-square law in the full
coordinate dimension, not just its expectation.
Hypothesis: `L` is a square real matrix with nonzero determinant.
Hypothesis: the finite coordinate set is nonempty.
The input vector has independent standard normal coordinates, and `L` is applied before testing.
Sources: Cochran (1934), *The distribution of quadratic forms in a normal system*, pp. 178–191;
the nonsingular covariance-factor version is derived here. -/
theorem map_statistic_covariance_factor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L : Matrix ι ι ℝ) (hL : L.det ≠ 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map
      (fun x => statistic (L * L.transpose) (L *ᵥ x)) = chiSquareMeasure (Fintype.card ι) := by
  simp_rw [statistic_covariance_factor L hL]
  simpa using pi_gaussianReal_map_sum_sq (ι := ι) Finset.univ_nonempty

/-- The correct Gaussian Wald ellipsoid has exact open-set probability `1-α`.
Hypothesis: `L` has nonzero determinant.
Hypothesis: the finite coordinate set is nonempty.
Hypothesis: the tail level `α` lies strictly between zero and one.
The data are `L` times independent standard normal coordinates and the covariance is `L Lᵀ`.
Sources: Cochran (1934), pp. 178–191, and the chi-square quantile definition; derived here. -/
theorem coverage_covariance_factor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L : Matrix ι ι ℝ) (hL : L.det ≠ 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | statistic (L * L.transpose) (L *ᵥ x) <
      chiSquareCriticalValue (Fintype.card ι) α} = 1 - α := by
  let p := Fintype.card ι
  have hp : 0 < p := Fintype.card_pos
  have := isProbabilityMeasure_chiSquareMeasure hp
  have hl : HasLaw (fun x => statistic (L * L.transpose) (L *ᵥ x)) (chiSquareMeasure p)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    refine ⟨?_, map_statistic_covariance_factor L hL⟩
    simp_rw [statistic_covariance_factor L hL]
    exact (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).aemeasurable
  rw [hl.measureReal_eq (p := fun s => s < chiSquareCriticalValue p α) measurableSet_Iio]
  change (chiSquareMeasure p).real (Iio _) = _
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, chiSquareCriticalValue]
  apply cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_chiSquareMeasure hp)
  exact ⟨by linarith [hα.2], by linarith [hα.1]⟩


private theorem finite_quad_fiber (a b d : ℝ) (hd : d ≠ 0) :
    Set.Finite {x : ℝ | a * x ^ 2 + b * x + d = 0} := by
  let p : Polynomial ℝ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C d
  have hn : p ≠ 0 := by
    intro e; have h := congrArg (Polynomial.eval (0 : ℝ)) e
    exact hd (by simpa [p] using h)
  exact (Polynomial.finite_setOfPred_isRoot hn).subset (fun x hx => by
    change Polynomial.eval x p = 0; simpa [p] using hx)

private theorem prod_quad_null (a b d q : ℝ) (hq : q ≠ 0) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {z | a * z.1 ^ 2 + b * z.1 * z.2 + d * z.2 ^ 2 = q} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun (by fun_prop) measurable_const)
  have he : (gaussianReal 0 1) {x : ℝ | a * x ^ 2 + 0 * x + (-q) = 0} = 0 :=
    (finite_quad_fiber a 0 (-q) (neg_ne_zero.mpr hq)).measure_zero _
  filter_upwards [compl_mem_ae_iff.mpr he] with x hx
  have hn : a * x ^ 2 - q ≠ 0 := by simpa [sub_eq_add_neg] using hx
  apply measure_mono_null _
    ((finite_quad_fiber d (b * x) (a * x ^ 2 - q) hn).measure_zero (gaussianReal 0 1))
  intro y hy
  change a * x ^ 2 + b * x * y + d * y ^ 2 = q at hy
  change d * y ^ 2 + (b * x) * y + (a * x ^ 2 - q) = 0; linarith

private theorem pi_quad_null (M : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) (hq : q ≠ 0) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) {x | x ⬝ᵥ M *ᵥ x = q} = 0 := by
  have hl := (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).hasLaw
  let a := M 0 0; let b := M 0 1 + M 1 0; let d := M 1 1
  have hm : MeasurableSet {z : ℝ × ℝ | a * z.1 ^ 2 + b * z.1 * z.2 + d * z.2 ^ 2 = q} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h := hl.measure_eq (p := fun z => a * z.1 ^ 2 + b * z.1 * z.2 + d * z.2 ^ 2 = q) hm
  rw [prod_quad_null _ _ _ _ hq] at h
  convert h using 2
  ext x
  change x ⬝ᵥ M *ᵥ x = q ↔ a * (x 0) ^ 2 + b * x 0 * x 1 + d * (x 1) ^ 2 = q
  have he : x ⬝ᵥ M *ᵥ x = a * (x 0) ^ 2 + b * x 0 * x 1 + d * (x 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a,b,d]; ring
  rw [he]

/-- A bivariate centered Gaussian quadratic form does not charge a nonzero level. Neither the
quadratic form nor the covariance need be invertible.
Hypothesis: the level `q` is nonzero. At zero the conclusion fails for the zero form.
Inputs: `H` is the covariance parameter of the centered Gaussian and `M` the real matrix of the
form. In Mathlib a non-positive-semidefinite covariance parameter gives the point mass at zero.
Sources: derived here from the Gaussian linear-image representation and the finite root set of
a nonzero real polynomial. -/
theorem quadratic_level_null (H M : Matrix (Fin 2) (Fin 2) ℝ) {q : ℝ} (hq : q ≠ 0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) H) {z | z ⬝ᵥ M *ᵥ z = q} = 0 := by
  let L := CFC.sqrt H
  have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z ⬝ᵥ M *ᵥ z = q} :=
    measurableSet_eq_fun (by simp only [vec2_dotProduct, Fin.isValue]; fun_prop) measurable_const
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) hm]
  convert pi_quad_null (L.transpose * M * L) q hq using 2
  ext x
  simp only [Set.mem_preimage, Function.comp_apply, zero_add, Set.mem_ofPred_eq,
    Matrix.ofLp_toEuclideanCLM]
  change ((L *ᵥ x) ⬝ᵥ M *ᵥ (L *ᵥ x) = q) ↔ _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]


private theorem prob_open_cut_tendsto {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    (h0 : P' {ω | Z ω = 0} = 0) :
    Tendsto (fun n => P.real {ω | X n ω < 0}) atTop (𝓝 (P'.real {ω | Z ω < 0})) := by
  have he : (P'.map Z) (frontier (Iio (0 : ℝ))) = 0 := by
    rw [frontier_Iio, Measure.map_apply_of_aemeasurable h.aemeasurable_limit
      (measurableSet_singleton _)]
    exact h0
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Iio (0 : ℝ)) h.tendsto he
  have hfin : (P'.map Z) (Iio 0) ≠ ⊤ := by
    exact lt_top_iff_ne_top.mp ((measure_mono (subset_univ _)).trans_lt (by
      rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit MeasurableSet.univ]; simp))
  change Tendsto (fun n => (P.map (X n)) (Iio 0)) atTop (𝓝 ((P'.map Z) (Iio 0))) at hprob
  have hr : Tendsto (fun n => ((P.map (X n)) (Iio 0)).toReal) atTop
      (𝓝 (((P'.map Z) (Iio 0)).toReal)) := (ENNReal.continuousAt_toReal hfin).tendsto.comp hprob
  have hn (n : ℕ) : ((P.map (X n)) (Iio 0)).toReal = P.real {ω | X n ω < 0} := by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iio]; rfl
  have hz : ((P'.map Z) (Iio 0)).toReal = P'.real {ω | Z ω < 0} := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_Iio]; rfl
  rw [hz] at hr
  exact hr.congr hn

/-- Asymptotic coverage of a studentized bivariate Gaussian limit with a possibly mismatched
covariance: the probability tends to the Gaussian mass of the *specified* ellipsoid.
Hypothesis: the centered, scaled estimator `X n` converges in law to a centered Gaussian
with covariance parameter `H`.
Hypothesis: `P` is a probability measure.
Hypothesis: each estimated covariance `S n` is measurable up to null sets.
Hypothesis: the covariance estimates converge almost surely entrywise to `V`.
Hypothesis: `V` has nonzero determinant.
Hypothesis: the real cutoffs converge to `q`.
Hypothesis: `q` is nonzero.
Sources: Slutsky's theorem and the continuity-set form of the Portmanteau theorem, van der
Vaart, *Asymptotic Statistics* (1998), Chapter 2; the matrix specialization is derived here. -/
theorem coverage_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {H V : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 H))
    {S : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ} (hS : ∀ n, AEMeasurable (S n) P)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 V)) (hdet : V.det ≠ 0)
    {c : ℕ → ℝ} {q : ℝ} (hc : Tendsto c atTop (𝓝 q)) (hq : q ≠ 0) :
    Tendsto (fun n => P.real {ω | statistic (S n ω) (X n ω) < c n}) atTop
      (𝓝 ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) H).real
        {z | statistic V z < q})) := by
  let est (n : ℕ) (ω : Ω) : (Fin 2 → Fin 2 → ℝ) × ℝ := (fun i j => (S n ω)⁻¹ i j, c n)
  let lim : (Fin 2 → Fin 2 → ℝ) × ℝ := (fun i j => V⁻¹ i j, q)
  have hm : Measurable (fun B : Matrix (Fin 2) (Fin 2) ℝ => fun i j => B⁻¹ i j) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.det_fin_two, Matrix.adjugate_fin_two]
    fun_prop
  have hestm (n : ℕ) : AEMeasurable (est n) P :=
    (hm.comp_aemeasurable (hS n)).prodMk aemeasurable_const
  have hi : ContinuousAt (fun B : Matrix (Fin 2) (Fin 2) ℝ => fun i j => B⁻¹ i j) V := by
    have hd : V 0 0 * V 1 1 - V 0 1 * V 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hdet
    have el (i j : Fin 2) : ContinuousAt (fun B : Matrix (Fin 2) (Fin 2) ℝ => B i j) V :=
      (continuous_apply_apply i j).continuousAt
    have hd' := (((el 0 0).mul (el 1 1)).sub ((el 0 1).mul (el 1 0))).inv₀ hd
    apply continuousAt_pi.mpr; intro i; apply continuousAt_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.inv_def, Matrix.det_fin_two, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
        Matrix.smul_apply, smul_eq_mul] <;>
      first | exact hd'.mul (el 1 1) | exact hd'.mul (el 0 1).neg |
        exact hd'.mul (el 1 0).neg | exact hd'.mul (el 0 0)
  have he : TendstoInMeasure P est atTop (fun _ => lim) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hestm n).aestronglyMeasurable)
    filter_upwards [hconv] with ω hω
    exact (hi.tendsto.comp hω).prodMk_nhds hc
  let F : EuclideanSpace ℝ (Fin 2) × ((Fin 2 → Fin 2 → ℝ) × ℝ) → ℝ :=
    fun v => v.1 ⬝ᵥ (v.2.1 *ᵥ v.1) - v.2.2
  have hf : Continuous F := by unfold F; simp only [vec2_dotProduct, Fin.isValue]; fun_prop
  have hlim := hX.continuous_comp_prodMk_of_tendstoInMeasure_const hf he hestm
  have hz : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) H) {z | F (id z,lim) = 0} = 0 := by
    simpa [F, lim, sub_eq_zero] using quadratic_level_null H V⁻¹ hq
  simpa [F, est, lim, statistic, sub_lt_zero] using prob_open_cut_tendsto hlim hz

end ProbabilityTheory.GaussianWald
