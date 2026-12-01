/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.HutchinsonTraceEstimator
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Distributions.ChiSquare
import MathlibExt.Probability.Distributions.GammaMoments

/-! # Regression tests for Hutchinson's randomized trace estimator -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ProbabilityTheory

private def signs : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

private abbrev signLaw : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count

private abbrev nonsymm : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

-- The four quadratic-form values are 10, 0, 0, 10, even though the matrix is nonsymmetric.
example : (∫ w, signs w ⬝ᵥ nonsymm *ᵥ signs w ∂signLaw) = 5 := by
  rw [integral_smul_measure, integral_count, Fin.sum_univ_four]
  norm_num [signs, nonsymm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ENNReal.toReal_inv]

-- The second copy flips one sign, so every two-probe average is exactly 5.
private def pairedSigns (b : Fin 2) (w : Fin 4) : Fin 2 → ℝ :=
  if b = 0 then signs w else ![signs w 0, -signs w 1]

example : (∫ w, (2 : ℝ)⁻¹ * ∑ b, pairedSigns b w ⬝ᵥ nonsymm *ᵥ pairedSigns b w ∂signLaw) = 5 := by
  rw [integral_smul_measure, integral_count, Fin.sum_univ_four]
  norm_num [pairedSigns, signs, nonsymm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    ENNReal.toReal_inv]

-- A non-square Gram factor sends (1,-1) to -1 after transposing.
example :
    let M : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]
    let x : Fin 2 → ℝ := ![1, -1]
    (x ⬝ᵥ (M * Mᵀ) *ᵥ x = 1) ∧ ‖toLp 2 (Mᵀ *ᵥ x)‖ ^ 2 = 1 := by
  dsimp only
  constructor
  · norm_num [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 3]
    let x : Fin 2 → ℝ := ![1, -1]
    (x ⬝ᵥ (K * K) *ᵥ x = 2) ∧ ‖toLp 2 (K *ᵥ x)‖ ^ 2 = 2 := by
  dsimp only
  constructor
  · norm_num [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private abbrev gauss (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private abbrev diagonalProbeMatrix : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -2]

private def weightedSquare (i : Fin 2) (x : ℝ) := (![1, -2] : Fin 2 → ℝ) i * x ^ 2

private theorem diag_eval (x : Fin 2 → ℝ) :
    x ⬝ᵥ diagonalProbeMatrix *ᵥ x = ∑ i, weightedSquare i (x i) := by
  simp only [dotProduct, mulVec_diagonal, weightedSquare]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- Identify the squared-normal law by its MGF, using only public facts about the two laws.
private theorem squareLaw :
    HasLaw (fun t : ℝ => t ^ 2) (gammaMeasure (1 / 2) (1 / 2)) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, eq_gammaMeasure_of_mgf_eq (by norm_num) (by norm_num) ?_⟩
  funext t
  rw [mgf_id_map_sq_stdGaussian]
  by_cases ht : t < 1 / 2
  · rw [mgf_gammaMeasure_half_half_eq_sqrt ht]
  · rw [Real.sqrt_eq_zero'.2 (by linarith), _root_.inv_zero]
    symm
    refine mgf_undef fun hi => ht ?_
    have hi' : t ∈ integrableExpSet id (gammaMeasure (1 / 2) (1 / 2)) := hi
    rw [integrableExpSet_gammaMeasure (by norm_num) (by norm_num)] at hi'
    exact hi'

private theorem weightedSquare_mem (i : Fin 2) : MemLp (weightedSquare i) 2 (gaussianReal 0 1) :=
  (squareLaw.memLp (memLp_id_gammaMeasure (by norm_num) (by norm_num))).const_mul _

private theorem diag_mem : MemLp (fun x => x ⬝ᵥ diagonalProbeMatrix *ᵥ x) 2 (gauss (Fin 2)) := by
  simp_rw [diag_eval]
  exact memLp_finsetSum _ fun i _ => (weightedSquare_mem i).comp_measurePreserving
    (measurePreserving_eval _ i)

-- Independent squared normals have variance 2; the two weights give 2 + 8.
private theorem diag_var : Var[fun x => x ⬝ᵥ diagonalProbeMatrix *ᵥ x; gauss (Fin 2)] = 10 := by
  have hs : Var[fun t : ℝ => t ^ 2; gaussianReal 0 1] = 2 := by
    rw [squareLaw.variance_eq, variance_id_gammaMeasure (by norm_num) (by norm_num)]
    norm_num
  have heq : (fun x : Fin 2 → ℝ => x ⬝ᵥ diagonalProbeMatrix *ᵥ x) =
      ∑ i, fun x : Fin 2 → ℝ => weightedSquare i (x i) := by
    funext x
    rw [Finset.sum_apply]
    exact diag_eval x
  have hv (i : Fin 2) : Var[weightedSquare i; gaussianReal 0 1] =
      ((![1, -2] : Fin 2 → ℝ) i) ^ 2 * 2 := by
    change Var[fun x => (![1, -2] : Fin 2 → ℝ) i * x ^ 2; gaussianReal 0 1] = _
    rw [variance_const_mul, hs]
  rw [heq, variance_sum_pi weightedSquare_mem]
  simp_rw [hv]
  norm_num [Fin.sum_univ_two]

-- Two independent copies give (10 + 10)/4, by the product-measure variance formula.
example :
    Var[fun w : Fin 2 → Fin 2 → ℝ => (2 : ℝ)⁻¹ * ∑ b, w b ⬝ᵥ diagonalProbeMatrix *ᵥ w b;
      Measure.pi fun _ : Fin 2 => gauss (Fin 2)] = 5 := by
  rw [variance_const_mul]
  have heq : (fun w : Fin 2 → Fin 2 → ℝ => ∑ b, w b ⬝ᵥ diagonalProbeMatrix *ᵥ w b) =
      ∑ b, fun w : Fin 2 → Fin 2 → ℝ => w b ⬝ᵥ diagonalProbeMatrix *ᵥ w b := by
    ext w
    simp
  rw [heq, variance_sum_pi (fun _ : Fin 2 => diag_mem), Fin.sum_univ_two, diag_var]
  norm_num

-- An off-diagonal quadratic form has nonzero variance even though both diagonal entries vanish.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    Var[fun x => x ⬝ᵥ A *ᵥ x; gauss (Fin 2)] = 4 := by
  dsimp only
  have hform : (fun x : Fin 2 → ℝ => x ⬝ᵥ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
      fun x => 2 * (x 0 * x 1) := by
    funext x
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hcoord (i : Fin 2) : HasLaw (fun x : Fin 2 → ℝ => x i) (gaussianReal 0 1) (gauss (Fin 2)) :=
    (measurePreserving_eval (fun _ => gaussianReal 0 1) i).hasLaw
  have hind : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) (gauss (Fin 2)) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hsplit (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ x, f (x 0) * f (x 1) ∂gauss (Fin 2)) = (∫ t, f t ∂gaussianReal 0 1) ^ 2 := by
    rw [(hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).integral_fun_comp_mul_comp
      (hcoord 0).aemeasurable (hcoord 1).aemeasurable hf.aestronglyMeasurable hf.aestronglyMeasurable]
    exact (congrArg₂ (· * ·) ((hcoord 0).integral_comp hf.aestronglyMeasurable)
      ((hcoord 1).integral_comp hf.aestronglyMeasurable)).trans (by rw [sq])
  have hm : (∫ x, x 0 * x 1 ∂gauss (Fin 2)) = 0 := by
    simpa using hsplit id measurable_id
  have hs : (∫ t, t ^ 2 ∂gaussianReal 0 1) = 1 := by
    rw [squareLaw.integral_eq, integral_id_gammaMeasure (by norm_num) (by norm_num)]
    norm_num
  rw [hform, variance_const_mul, variance_of_integral_eq_zero (by fun_prop) hm]
  simp_rw [mul_pow, hsplit (fun t => t ^ 2) (by fun_prop), hs]
  norm_num

-- Zero-dimensional probes and matrices have an identically zero quadratic form.
example : Var[fun x : Fin 0 → ℝ => x ⬝ᵥ (0 : Matrix (Fin 0) (Fin 0) ℝ) *ᵥ x;
    gauss (Fin 0)] = 0 := by
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
  exact variance_zero _

-- Public client: apply the variance formula to two independent standard Gaussian probes.
example :
    Var[fun w : Fin 2 → Fin 2 → ℝ => (2 : ℝ)⁻¹ * ∑ b, w b ⬝ᵥ diagonalProbeMatrix *ᵥ w b;
      Measure.pi fun _ : Fin 2 => gauss (Fin 2)] = 5 := by
  let μ := Measure.pi fun _ : Fin 2 => gauss (Fin 2)
  have hA : diagonalProbeMatrix.IsSymm := isSymm_diagonal _
  have hind : iIndepFun (fun (b : Fin 2) (w : Fin 2 → Fin 2 → ℝ) => w b) μ :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h := ((hutchinson_trace_estimator (κ := Fin 1) diagonalProbeMatrix μ).2.1 hA).2 2 (by decide)
    (fun b w => w b) hind (fun b => (measurePreserving_eval (fun _ => gauss (Fin 2)) b).hasLaw)
  have htrace : (diagonalProbeMatrix * diagonalProbeMatrix).trace = 5 := by
    rw [diagonal_mul_diagonal]
    norm_num [Matrix.trace, Fin.sum_univ_two]
  exact h.trans (by rw [htrace]; norm_num)
