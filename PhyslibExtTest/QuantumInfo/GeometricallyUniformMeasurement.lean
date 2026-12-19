/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.GeometricallyUniformMeasurement

open Matrix PhyslibExt.QuantumInfo.UniformDetection
open scoped Matrix ComplexOrder

namespace PhyslibExtTest.QuantumInfo.UniformDetection

/-- Four labels: the second coordinate does not change the signal. -/
private abbrev G := Multiplicative (Fin 2 × Fin 2)
/-- Sign character of the first coordinate. -/
private def sign (g : G) : ℂ := if g.toAdd.1 = 0 then 1 else -1

private lemma sign_mul (g h : G) : sign (g * h) = sign g * sign h := by
  change (if g.toAdd.1 + h.toAdd.1 = 0 then _ else _) = _
  unfold sign; generalize g.toAdd.1 = a; generalize h.toAdd.1 = b
  fin_cases a <;> fin_cases b <;> norm_num

/-- Two nonorthogonal coherent qutrit signals, each used by two different labels. -/
private noncomputable def state (g : G) : Ket (Fin 3) where
  vec := ![3 / 5, sign g * (4 * Complex.I / 5), 0]
  normalized' := by
    by_cases e : g.toAdd.1 = 0 <;>
      norm_num [Fin.sum_univ_three, sign, e, norm_div, norm_mul]

/-- Local sign changes of the second amplitude, fixing the unused qutrit level. -/
private noncomputable def action : G →* unitaryGroup (Fin 3) ℂ where
  toFun g := ⟨diagonal ![1, sign g, 1], by
    rw [mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> by_cases e : g.toAdd.1 = 0 <;>
      norm_num [diagonal_apply, Matrix.mul_apply, Fin.sum_univ_three, sign, e, Matrix.one_apply]⟩
  map_one' := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sign, diagonal_apply, Matrix.one_apply]
  map_mul' g h := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sign_mul]

private lemma cov (g h : G) : (state (g * h)).vec = (action g).val *ᵥ (state h).vec := by
  funext a; fin_cases a <;> simp [state, action, mulVec, dotProduct,
    diagonal_apply, sign_mul, mul_assoc]

/-- Eigenvalues of the unweighted frame operator: 36/25, 64/25, and zero. -/
private noncomputable def spec : Fin 3 → ℝ := ![36 / 25, 64 / 25, 0]

private lemma frame_eq : (∑ g : G, (MState.pure (state g)).M) = HermitianMat.diagonal ℂ spec := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  ext a b; change (∑ g : Fin 2 × Fin 2, (MState.pure (state (.ofAdd g))).m a b) = _
  fin_cases a <;> fin_cases b
  all_goals
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, MState.pure_apply, Ket.apply, state, sign,
      spec, HermitianMat.diagonal, diagonal_apply, Complex.I_sq, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]

private lemma root_spec (i : Fin 3) : Real.sqrt (spec i) = ![6 / 5, 8 / 5, 0] i := by
  apply (Real.sqrt_eq_iff_eq_sq (by fin_cases i <;> norm_num [spec])
    (by fin_cases i <;> norm_num)).mpr
  fin_cases i <;> norm_num [spec]

private lemma measurement_vector (g : G) :
    (((HermitianMat.diagonal ℂ spec).cfc (fun a ↦ (Real.sqrt a)⁻¹)).mat *ᵥ (state g).vec) =
      ![1 / 2, sign g * (Complex.I / 2), 0] := by
  rw [HermitianMat.cfc_diagonal]; funext i; fin_cases i <;>
    norm_num [state, HermitianMat.diagonal, diagonal_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, root_spec]; ring

-- The four labels span only two dimensions, and the states are neither distinct nor orthogonal.
-- Test the witness supplied by the orbit theorem, using only its public statement.
example :
    let score := fun F : POVM G (Fin 3) ↦ (∑ g, (F.measure (MState.pure (state g)) g : ℝ)) / 4
    ∃ E : POVM G (Fin 3), (∀ g, (E.mats g).mat 2 2 = 1 / 4) ∧ score E = 49 / 100 ∧
      ∀ F, score F ≤ 49 / 100 := by
  obtain ⟨E, effects, _, best⟩ := optimal_on_orbit state action cov
  have entry (g : G) (a b : Fin 3) : (E.mats g).mat a b =
      ![(1 / 2 : ℂ), sign g * (Complex.I / 2), 0] a *
        star (![(1 / 2 : ℂ), sign g * (Complex.I / 2), 0] b) +
        if a = 2 ∧ b = 2 then 1 / 4 else 0 := by
    rw [effects, frame_eq, measurement_vector, HermitianMat.cfc_diagonal]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, Complex.real_smul]; congr 1
    fin_cases a <;> fin_cases b <;>
      norm_num [HermitianMat.diagonal, diagonal_apply, Matrix.one_apply, spec, G]
  have prob (g) : (E.measure (MState.pure (state g)) g : ℝ) = 49 / 100 := by
    change inner ℝ (E.mats g) (MState.pure (state g)).M = _
    rw [HermitianMat.inner_eq_re_trace]
    change ((E.mats g).mat * (MState.pure (state g)).m).trace.re = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entry, MState.pure_apply]
    by_cases e : g.toAdd.1 = 0 <;>
      norm_num [Fin.sum_univ_three, Ket.apply, state, sign, e, map_ofNat,
        Complex.div_re, Complex.div_im,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have val : (∑ g, (E.measure (MState.pure (state g)) g : ℝ)) / 4 = 49 / 100 := by simp [prob, G]
  refine ⟨E, fun g ↦ ?_, val, fun F ↦ ?_⟩
  · rw [entry]; norm_num
  · simpa [G] using (best F).trans_eq (by simpa [G] using val)

end PhyslibExtTest.QuantumInfo.UniformDetection
