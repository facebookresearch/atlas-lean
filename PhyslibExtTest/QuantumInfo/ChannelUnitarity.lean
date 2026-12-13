/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ChannelUnitarity

noncomputable section
open Matrix PhyslibExt.QuantumInfo.ChannelUnitarity
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExtTest.QuantumInfo.ChannelUnitarity

/-- A damped qubit with a phase on the surviving excited amplitude. -/
private abbrev K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 3 * Complex.I / 5], !![0, 4 / 5; 0, 0]]
private lemma complete : ∑ k, (K k)ᴴ * K k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply,
      Matrix.vecMul, dotProduct, map_ofNat, Complex.I_sq]; ring_nf; norm_num [Complex.I_sq]
/-- The CPTP channel of these two Kraus operators. -/
private def damp := CPTPMap.of_kraus_CPTPMap K complete
private lemma choi_entry (a b i j : Fin 2) : damp.choi (a, i) (b, j) =
    K 0 a i * star (K 0 b j) + K 1 a i * star (K 1 b j) := by
  change (MatrixMap.of_kraus K K).choi_matrix (a, i) (b, j) = _
  rw [MatrixMap.choi_of_kraus]; simp [Fin.sum_univ_two, vecMulVec_apply]
private lemma purity_trace {n : Type*} [Fintype n] [DecidableEq n] (σ : MState n) :
    (σ.purity : ℝ) = (σ.m * σ.m).trace.re := by
  change inner ℝ σ.M σ.M = _; rw [HermitianMat.inner_eq_re_trace]; rfl
private lemma choi_purity : ((choiState damp).purity : ℝ) = 353 / 625 := by
  have sc : damp.choi = (2 : ℂ) • (choiState damp).m := by
    change damp.map.choi_matrix = (2 : ℂ) • (damp.map.kron
      (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ)) (MState.pure (Ket.MES (Fin 2))).m
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using MatrixMap.choi_matrix_state_rep damp.map
  have half : (choiState damp).m = (1 / 2 : ℂ) • damp.choi := by rw [sc, smul_smul]; norm_num
  rw [purity_trace, half, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
  norm_num [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, choi_entry,
    K, RCLike.star_def, map_ofNat, Complex.I_sq]
private lemma output : (damp MState.uniform).m = !![41 / 50, 0; 0, 9 / 50] := by
  have mix : (MState.uniform : MState (Fin 2)).m = (1 / 2 : ℂ) • 1 := by
    ext i j; change diagonal (fun k : Fin 2 ↦ ((ProbDistribution.uniform k : ℝ) : ℂ)) i j = _
    fin_cases i <;> fin_cases j <;>
      norm_num [diagonal_apply, ProbDistribution.uniform_def, Matrix.one_apply]
  change MatrixMap.of_kraus K K MState.uniform.m = _; rw [mix, MatrixMap.of_kraus_eq_sum_conj]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply,
      Matrix.vecMul, dotProduct, map_ofNat, Complex.I_sq]; ring_nf; norm_num [Complex.I_sq]

-- Omitting the identity-input correction would give the wrong answer on this nonunital map.
example : unitarity damp = 177 / 625 ∧ ¬ damp.IsUnitary := by
  have ho : ((damp MState.uniform).purity : ℝ) = 881 / 1250 := by
    rw [purity_trace, output]
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have h := purity_identity (d := 2) (by decide) damp; rw [choi_purity, ho] at h; norm_num at h
  have v : unitarity damp = 177 / 625 := by linarith
  exact ⟨v, fun hu ↦ by have e := (le_one_and_eq_iff (by decide) damp).2.mpr hu; linarith⟩

example (U : unitaryGroup (Fin 3) ℂ) : unitarity (CPTPMap.ofUnitary U) = 1 :=
  (le_one_and_eq_iff (by decide) _).2.mpr ⟨U, rfl⟩

end PhyslibExtTest.QuantumInfo.ChannelUnitarity
