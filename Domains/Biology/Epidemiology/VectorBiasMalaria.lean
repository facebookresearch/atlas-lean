/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The vector-bias malaria model

The four compartments are susceptible and infected humans and susceptible and infected
mosquitoes. The model includes biased biting, saturating hospital treatment, and fumigation.
We use a positive diagonal transition matrix, the negative of the paper's `V`.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation on
malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
https://doi.org/10.1016/j.heliyon.2021.e06824, system (1), equations (2)–(3), and Theorem 1.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.VectorBiasMalaria

/-- The parameters of system (1): recruitment `lambdaH`, `lambdaV`, natural mortality
`muH`, `muV`, transmission `betaH`, `betaV`, relative biting preference `bias`, natural
recovery `delta0`, maximum added recovery `delta1`, hospital fraction `u1`, fumigation
`u2`, and treatment saturation `a`. -/
structure Params where
  lambdaH : ℝ
  lambdaV : ℝ
  muH : ℝ
  muV : ℝ
  betaH : ℝ
  betaV : ℝ
  bias : ℝ
  delta0 : ℝ
  delta1 : ℝ
  u1 : ℝ
  u2 : ℝ
  a : ℝ

/-- The parameter range of the model: strictly positive demographic, transmission,
biting-bias and recovery parameters, nonnegative saturation and fumigation, and a
hospital fraction in `[0, 1]`. -/
structure Params.Admissible (p : Params) : Prop where
  lambdaH_pos : 0 < p.lambdaH
  lambdaV_pos : 0 < p.lambdaV
  muH_pos : 0 < p.muH
  muV_pos : 0 < p.muV
  betaH_pos : 0 < p.betaH
  betaV_pos : 0 < p.betaV
  bias_pos : 0 < p.bias
  delta0_pos : 0 < p.delta0
  delta1_pos : 0 < p.delta1
  u1_nonneg : 0 ≤ p.u1
  u1_le_one : p.u1 ≤ 1
  u2_nonneg : 0 ≤ p.u2
  a_nonneg : 0 ≤ p.a

/-- State coordinates in the source's order: `S_h`, `I_h`, `S_v`, `I_v`. -/
abbrev State := Fin 4 → ℝ

/-- The mosquito removal rate, including natural mortality and fumigation. -/
noncomputable def vectorRemoval (p : Params) : ℝ := p.muV + p.u2

/-- The infected-human removal rate at zero prevalence. -/
noncomputable def humanRemoval (p : Params) : ℝ := p.u1 * p.delta1 + p.delta0 + p.muH

private theorem vectorRemoval_pos {p : Params} (hp : p.Admissible) : 0 < vectorRemoval p :=
  add_pos_of_pos_of_nonneg hp.muV_pos hp.u2_nonneg

private theorem humanRemoval_pos {p : Params} (hp : p.Admissible) : 0 < humanRemoval p :=
  add_pos (add_pos_of_nonneg_of_pos (mul_nonneg hp.u1_nonneg hp.delta1_pos.le) hp.delta0_pos)
    hp.muH_pos

/-- System (1) of Aldila and Angelina (2021). The incidence and treatment quotients
are computed using real division; a zero denominator gives zero. This specifies the
field on the otherwise singular zero-human-population face as well. -/
noncomputable def field (p : Params) (x : State) : State :=
  let d := p.bias * x 1 + x 0
  let infH := p.betaH * (x 0 * x 3 / d)
  let infV := p.betaV * (p.bias * x 1 / d) * x 2
  let recH := (1 - p.u1) * p.delta0 * x 1 +
    p.u1 * (p.delta0 + p.delta1 / (1 + p.a * x 1)) * x 1
  ![p.lambdaH - infH - p.muH * x 0 + recH, infH - p.muH * x 1 - recH,
    p.lambdaV - infV - vectorRemoval p * x 2, infV - vectorRemoval p * x 3]

/-- The disease-free state `(Λ_h / μ_h, 0, Λ_v / (μ_v + u₂), 0)`, equation (2). -/
noncomputable def diseaseFree (p : Params) : State :=
  ![p.lambdaH / p.muH, 0, p.lambdaV / vectorRemoval p, 0]

/-- The disease-free state of Aldila and Angelina (2021), equation (2), is an equilibrium
when both denominators are nonzero. -/
theorem field_diseaseFree {p : Params} (hh : p.muH ≠ 0) (hv : vectorRemoval p ≠ 0) :
    field p (diseaseFree p) = 0 := by
  have hH : p.muH * (p.lambdaH / p.muH) = p.lambdaH := by field_simp
  have hV : vectorRemoval p * (p.lambdaV / vectorRemoval p) = p.lambdaV := by field_simp
  ext i
  fin_cases i <;> simp [field, diseaseFree, hH, hV]

/-- For nonzero mortality denominators, an equilibrium with both infected compartments
zero equals the disease-free state in equation (2) of Aldila and Angelina (2021). -/
theorem eq_diseaseFree_of_field_eq_zero {p : Params} (hh : p.muH ≠ 0)
    (hv : vectorRemoval p ≠ 0) {x : State} (he : field p x = 0) (hIh : x 1 = 0)
    (hIv : x 3 = 0) : x = diseaseFree p := by
  have hSh := congrFun he (0 : Fin 4)
  have hSv := congrFun he (2 : Fin 4)
  simp [field, hIh, hIv] at hSh hSv
  have hh' : x 0 = p.lambdaH / p.muH := (eq_div_iff hh).2 (by linarith)
  have hv' : x 2 = p.lambdaV / vectorRemoval p := (eq_div_iff hv).2 (by linarith)
  ext i
  fin_cases i <;> simp [diseaseFree, hIh, hIv, hh', hv']

/-- The new-infection matrix at the disease-free equilibrium, ordered `(I_h, I_v)`,
from Section 3.1 of Aldila and Angelina (2021). -/
noncomputable def infectionMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, p.betaH;
    p.betaV * p.bias * p.lambdaV * p.muH / (p.lambdaH * vectorRemoval p), 0]

/-- The diagonal transition matrix at the disease-free equilibrium, using the
positive-removal convention (the negative of `V` in Aldila and Angelina, Section 3.1). -/
noncomputable def transitionMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![humanRemoval p, vectorRemoval p]

/-- The basic reproduction number defined by the next-generation matrix `F V⁻¹`. -/
noncomputable def reproductionNumber (p : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (infectionMatrix p) (transitionMatrix p)

private theorem infectionMatrix_nonneg {p : Params} (hp : p.Admissible) (i j : Fin 2) :
    0 ≤ infectionMatrix p i j := by
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hp.betaH_pos.le
  · change 0 ≤ p.betaV * p.bias * p.lambdaV * p.muH / (p.lambdaH * vectorRemoval p)
    have := hp.betaV_pos
    have := hp.bias_pos
    have := hp.lambdaV_pos
    have := hp.lambdaH_pos
    have := hp.muH_pos
    have := vectorRemoval_pos hp
    positivity
  · exact le_rfl

private theorem transitionMatrix_isNonsingularMMatrix {p : Params} (hp : p.Admissible) :
    (transitionMatrix p).IsNonsingularMMatrix := by
  apply Matrix.isNonsingularMMatrix_diagonal
  intro i
  fin_cases i
  · exact humanRemoval_pos hp
  · exact vectorRemoval_pos hp

private theorem spectralRadius_offDiagonal (x y : ℝ) (h : 0 ≤ x * y) :
    spectralRadius ℂ (!![0, (x : ℂ); (y : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      ENNReal.ofReal (Real.sqrt (x * y)) := by
  let r := Real.sqrt (x * y)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : (r : ℂ) ^ 2 = (x : ℂ) * (y : ℂ) := by
    exact_mod_cast Real.sq_sqrt h
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, (x : ℂ); (y : ℂ), 0]
  change spectralRadius ℂ A = ENNReal.ofReal r
  have hσ : spectrum ℂ A = {(r : ℂ), -(r : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin 2) z - A = !![z, -(x : ℂ); -(y : ℂ), z] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.scalar_apply, Matrix.sub_apply]
    rw [hmat, Matrix.det_fin_two_of, neg_mul_neg, ← hsq, ← pow_two, sq_sub_sq,
      mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  have hnorm : ((‖(r : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  rw [spectralRadius_eq_of_unital, hσ]
  refine le_antisymm (iSup₂_le fun z hz => ?_) ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hnorm.le
    · rw [nnNorm_neg, hnorm]
  · rw [← hnorm]
    exact le_iSup₂ (f := fun z (_ : z ∈ ({(r : ℂ), -(r : ℂ)} : Set ℂ)) =>
      ((‖z‖₊ : ℝ≥0) : ℝ≥0∞)) (r : ℂ) (by simp)

/-- For admissible parameters, the spectral radius of the next-generation matrix of
Aldila and Angelina (2021), equation (3), is the square root of
`p Λ_v β_h β_v μ_h / (Λ_h (μ_v + u₂)² (u₁ δ₁ + δ₀ + μ_h))`. -/
theorem reproductionNumber_eq_sqrt {p : Params} (hp : p.Admissible) :
    reproductionNumber p = Real.sqrt (p.bias * p.lambdaV * p.betaH * p.betaV * p.muH /
      (p.lambdaH * vectorRemoval p ^ 2 * humanRemoval p)) := by
  have hv := vectorRemoval_pos hp
  have hh := humanRemoval_pos hp
  let v := p.betaV * p.bias * p.lambdaV * p.muH / (p.lambdaH * vectorRemoval p)
  have hv' : 0 ≤ v := infectionMatrix_nonneg hp 1 0
  have hdiag : transitionMatrix p = !![humanRemoval p, 0; 0, vectorRemoval p] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transitionMatrix]
  have hinv : (transitionMatrix p)⁻¹ = !![(humanRemoval p)⁻¹, 0; 0, (vectorRemoval p)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, mul_inv_cancel₀ hh.ne', mul_inv_cancel₀ hv.ne']
  have hK : infectionMatrix p * (transitionMatrix p)⁻¹ =
      !![0, p.betaH / vectorRemoval p; v / humanRemoval p, 0] := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [infectionMatrix, Matrix.mul_apply, div_eq_mul_inv, v]
  have hmap : (!![0, p.betaH / vectorRemoval p; v / humanRemoval p, 0] :
      Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) =
      !![0, ((p.betaH / vectorRemoval p : ℝ) : ℂ); ((v / humanRemoval p : ℝ) : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply]
  unfold reproductionNumber MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
  rw [hK, hmap, spectralRadius_offDiagonal _ _ (mul_nonneg (div_nonneg hp.betaH_pos.le hv.le)
    (div_nonneg hv' hh.le)), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  congr 1
  dsimp [v]
  field_simp [hv.ne', hh.ne', hp.lambdaH_pos.ne']

/-- The infected block `F - V` in the disease-free linearization of Aldila and Angelina
(2021), Theorem 1, is Hurwitz exactly when the basic reproduction number is below one. -/
theorem infectedBlock_isHurwitz_iff {p : Params} (hp : p.Admissible) :
    (infectionMatrix p - transitionMatrix p).IsHurwitz ↔ reproductionNumber p < 1 :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one
    (infectionMatrix_nonneg hp) (transitionMatrix_isNonsingularMMatrix hp)

/-- The infected block `F - V` in the disease-free linearization of Aldila and Angelina
(2021), Theorem 1, has an eigenvalue with positive real part exactly when the basic
reproduction number exceeds one. -/
theorem infectedBlock_exists_re_pos_iff {p : Params} (hp : p.Admissible) :
    (∃ z ∈ spectrum ℂ ((infectionMatrix p - transitionMatrix p).map (algebraMap ℝ ℂ)),
      0 < z.re) ↔ 1 < reproductionNumber p :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0
    (infectionMatrix_nonneg hp) (transitionMatrix_isNonsingularMMatrix hp)

/-- The full Jacobian of system (1) at the disease-free state, in the source's state order
`(S_h, I_h, S_v, I_v)`. Aldila and Angelina (2021), proof of Theorem 1. -/
noncomputable def diseaseFreeJacobian (p : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  let v := infectionMatrix p 1 0
  !![-p.muH, p.delta0 + p.u1 * p.delta1, 0, -p.betaH;
    0, -humanRemoval p, 0, p.betaH;
    0, -v, -vectorRemoval p, 0;
    0, v, 0, -vectorRemoval p]

/-- At the disease-free state of an admissible model, `diseaseFreeJacobian` is the
Fréchet derivative of system (1), as in Aldila and Angelina (2021), Theorem 1. -/
theorem hasFDerivAt_diseaseFree {p : Params} (hp : p.Admissible) :
    HasFDerivAt (field p) (Matrix.toLin' (diseaseFreeJacobian p)).toContinuousLinearMap
      (diseaseFree p) := by
  let q := diseaseFree p
  let e := fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  have hs (i : Fin 4) : HasFDerivAt (fun x : State => x i) (e i) q := hasFDerivAt_apply i q
  let d := fun x : State => p.bias * x 1 + x 0
  have hd : HasFDerivAt d (p.bias • e 1 + e 0) q := ((hs 1).const_mul p.bias).add (hs 0)
  have hhost : p.lambdaH / p.muH ≠ 0 := (div_pos hp.lambdaH_pos hp.muH_pos).ne'
  have hd0 : d q ≠ 0 := by simpa [d, q, diseaseFree] using hhost
  have hdi := (hasDerivAt_inv hd0).comp_hasFDerivAt q hd
  have hH : HasFDerivAt (fun x : State => p.betaH * (x 0 / d x) * x 3) (p.betaH • e 3) q := by
    simp only [div_eq_mul_inv]
    refine ((((hs 0).mul hdi).const_mul p.betaH).mul (hs 3)).congr_fderiv ?_
    simp [d, q, diseaseFree, mul_inv_cancel₀ hhost, -inv_div]
  have hv0 := (vectorRemoval_pos hp).ne'
  have hV : HasFDerivAt (fun x : State => p.betaV * (x 2 / d x) * (p.bias * x 1))
      (infectionMatrix p 1 0 • e 1) q := by
    simp only [div_eq_mul_inv]
    refine ((((hs 2).mul hdi).const_mul p.betaV).mul ((hs 1).const_mul p.bias)).congr_fderiv ?_
    have hc : p.betaV * (p.lambdaV / vectorRemoval p * (p.lambdaH / p.muH)⁻¹) * p.bias =
        infectionMatrix p 1 0 := by
      change _ = p.betaV * p.bias * p.lambdaV * p.muH / (p.lambdaH * vectorRemoval p)
      field_simp [hp.muH_pos.ne', hp.lambdaH_pos.ne', hv0]
    simp [d, q, diseaseFree, smul_smul, hc, -inv_div]
  have ht := (hasFDerivAt_const (1 : ℝ) q).add ((hs 1).const_mul p.a)
  have ht0 : (fun x : State => 1 + p.a * x 1) q ≠ 0 := by simp [q, diseaseFree]
  have hti := (hasDerivAt_inv ht0).comp_hasFDerivAt q ht
  have hr : HasFDerivAt (fun x : State => (p.delta0 + p.u1 * p.delta1 / (1 + p.a * x 1)) * x 1)
      ((p.delta0 + p.u1 * p.delta1) • e 1) q := by
    simp only [div_eq_mul_inv]
    refine (((hasFDerivAt_const p.delta0 q).add
      (hti.const_mul (p.u1 * p.delta1))).mul (hs 1)).congr_fderiv ?_
    simp [q, diseaseFree]
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · convert (((hasFDerivAt_const p.lambdaH q).sub hH).sub ((hs 0).const_mul p.muH)).add hr using 1
    · funext x
      simp [field, d, div_eq_mul_inv]
      ring
    · ext x
      simp [diseaseFreeJacobian, e, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
      ring
  · convert (hH.sub ((hs 1).const_mul p.muH)).sub hr using 1
    · funext x
      simp [field, d, div_eq_mul_inv]
      ring
    · ext x
      simp [diseaseFreeJacobian, e, humanRemoval, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_succ]
      ring
  · have hSv := ((hasFDerivAt_const p.lambdaV q).sub hV).sub ((hs 2).const_mul (vectorRemoval p))
    convert hSv using 1
    · funext x
      simp [field, d, div_eq_mul_inv]
      ring
    · ext x
      simp [diseaseFreeJacobian, e, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
      ring
  · convert hV.sub ((hs 3).const_mul (vectorRemoval p)) using 1
    · funext x
      simp [field, d, div_eq_mul_inv]
      ring
    · ext x
      simp [diseaseFreeJacobian, e, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
      ring

/-- The infected-coordinate submatrix of the disease-free Jacobian is `F - V`, in the
order `(I_h, I_v)`. Aldila and Angelina (2021), proof of Theorem 1. -/
theorem submatrix_diseaseFreeJacobian (p : Params) :
    (diseaseFreeJacobian p).submatrix (![1, 3] : Fin 2 → Fin 4) (![1, 3] : Fin 2 → Fin 4) =
      infectionMatrix p - transitionMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diseaseFreeJacobian, infectionMatrix, transitionMatrix]

end Domains.Biology.Epidemiology.VectorBiasMalaria
