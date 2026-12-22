/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.OperationalMinEntropy
import QuantumInfo.States.Pure.Qubit

noncomputable section
open Matrix PhyslibExt.QuantumInfo.OperationalMinEntropy
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExtTest.QuantumInfo.OperationalMinEntropy

/-- Qubit coordinates. -/
private abbrev Q := Fin 2
/-- Two-qubit basis. -/
private abbrev D := Q × Q
/-- A pure state with unequal Schmidt amplitudes. -/
private def ψ : Ket D where
  vec i := if i = (0, 0) then 3 / 5 else if i = (1, 1) then 4 / 5 else 0
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, norm_div]
/-- The pure test input. -/
private abbrev ρ := MState.pure ψ
/-- A feasible Bob operator that saturates the trace bound. -/
private def σ : HermitianMat Q ℂ := HermitianMat.diagonal ℂ ![21 / 25, 28 / 25]
private lemma tr_test : (49 / 25 : ℝ) ∈ dominationTraces ρ := by
  have hp : 0 ≤ σ := by
    apply HermitianMat.zero_le_iff.mpr; apply posSemidef_diagonal_iff.mpr
    intro i; apply Complex.zero_le_real.mpr; fin_cases i <;> norm_num
  refine ⟨σ, hp, ?_, by norm_num [σ, HermitianMat.trace_diagonal, Fin.sum_univ_two]⟩
  let v : D → ℂ := fun i ↦ if i = (0, 0) then 1 else if i = (1, 1) then - 1 else 0
  let w : D → ℝ := fun i ↦ !![0, 28 / 25; 21 / 25, 0] i.1 i.2
  have pos : (diagonal (fun i ↦ (w i : ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; rintro ⟨a, b⟩; apply Complex.zero_le_real.mpr
    fin_cases a <;> fin_cases b <;> norm_num [w]
  apply sub_nonneg.mp; apply HermitianMat.zero_le_iff.mpr
  have eq : (HermitianMat.kronecker (1 : HermitianMat Q ℂ) σ - ρ.M).mat =
      (12 / 25 : ℝ) • vecMulVec v (star v) + diagonal (fun i ↦ (w i : ℂ)) := by
    ext ⟨a, b⟩ ⟨c, d⟩; change (_ - ρ.m (a, b) (c, d)) = _
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [ρ, MState.pure_apply, ψ, Ket.apply, σ,
        HermitianMat.kronecker, HermitianMat.diagonal,
        kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Complex.real_smul,
        v, w, vecMulVec_apply, map_ofNat]
  rw [eq]; exact ((PosSemidef.outer_self_conj _).smul (show 0 ≤ (12 / 25 : ℝ) by norm_num)).add pos

private lemma bell_overlap : (49 / 50 : ℝ) = (ρ.m * (MState.pure (Ket.MES Q)).m).trace.re := by
  have mes (i j : D) : (MState.pure (Ket.MES Q)).m i j =
      if i.1 = i.2 ∧ j.1 = j.2 then 1 / 2 else 0 := by
    obtain ⟨a, b⟩ := i; obtain ⟨c, d⟩ := j
    rw [MState.pure_apply]; simp only [Ket.MES, Ket.apply]; split_ifs <;>
      simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mes]
  norm_num [ρ, MState.pure_apply,
    ψ, Ket.apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]

private lemma id_overlap : (49 / 50 : ℝ) ∈ recoveryOverlaps ρ := by
  refine ⟨(CPTPMap.id : CPTPMap Q Q), ?_⟩
  have e : (((CPTPMap.id : CPTPMap Q Q).prod (CPTPMap.id : CPTPMap Q Q)) ρ).m = ρ.m := by
    change MatrixMap.kron (MatrixMap.id Q ℂ) (MatrixMap.id Q ℂ) ρ.m = ρ.m
    rw [MatrixMap.kron_id_id]; rfl
  rw [e]; exact bell_overlap

/-- The same Schmidt amplitudes with a negative imaginary relative phase. -/
private def phased : Ket D where
  vec i := if i = (0, 0) then 3 / 5 else if i = (1, 1) then - 4 * Complex.I / 5 else 0
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, norm_div, norm_mul]

-- A nonreal recovery channel corrects the phase before the Bell overlap is evaluated.
example : (49 / 50 : ℝ) ∈ recoveryOverlaps (MState.pure phased) := by
  let Λ := CPTPMap.ofUnitary Qubit.S
  refine ⟨Λ, ?_⟩
  have elem (i j a b : Q) : Λ.map (Matrix.single i j 1) a b =
      Qubit.S.val a i * star (Qubit.S.val b j) := by
    change ((Qubit.S.val * (Matrix.single i j (1 : ℂ)) * Qubit.S.valᴴ) : Matrix Q Q ℂ) a b = _
    simp [Matrix.mul_apply, Matrix.single, ite_and, conjTranspose_apply]
  have recovered : (((CPTPMap.id : CPTPMap Q Q).prod Λ) (MState.pure phased)).m = ρ.m := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change MatrixMap.kron (MatrixMap.id Q ℂ) Λ.map (MState.pure phased).m (a, b) (c, d) =
      ρ.m (a, b) (c, d)
    rw [MatrixMap.kron_def]; simp only [elem, MState.pure_apply, ρ]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [MatrixMap.id, Matrix.single, Qubit.S, Fin.sum_univ_two, ψ, phased, Ket.apply,
        map_ofNat, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]
  rw [recovered]; exact bell_overlap

-- The optimal dominating trace need not be one. The actual identity recovery channel witnesses
-- the lower bound; the feasible diagonal operator witnesses the reverse bound.
example : IsLeast (dominationTraces ρ) (49 / 25) ∧ IsGreatest (recoveryOverlaps ρ) (49 / 50) := by
  obtain ⟨t, hl, hg⟩ := exists_optimal_recovery ρ
  have u := hl.2 tr_test; have l := hg.2 id_overlap
  norm_num [Fintype.card_fin] at u hl; have e : t = 49 / 50 := by linarith
  subst t; exact ⟨by norm_num at hl ⊢; exact hl, hg⟩

-- With a maximally mixed qubit and no correlations with the qutrit, one-sided recovery can
-- only give overlap 1/4. This also distinguishes the input and output dimensions of Bob's map.
example : IsGreatest (recoveryOverlaps (MState.uniform (d := Q × Fin 3))) (1 / 4) := by
  let η := MState.uniform (d := Q × Fin 3)
  let Y : HermitianMat (Fin 3) ℂ := (1 / 6 : ℝ) • 1
  have eq : η.M = HermitianMat.kronecker (1 : HermitianMat Q ℂ) Y := by
    apply HermitianMat.ext; ext ⟨a, b⟩ ⟨c, d⟩
    norm_num [η, MState.uniform, MState.ofClassical, ProbDistribution.uniform, ProbDistribution.mk',
      ProbDistribution.funlike_apply, Y, HermitianMat.kronecker, HermitianMat.diagonal,
      kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Complex.real_smul]
    split_ifs <;> simp_all
  have hp : 0 ≤ Y := by
    apply HermitianMat.zero_le_iff.mpr
    exact PosSemidef.one.smul (show 0 ≤ (1 / 6 : ℝ) by norm_num)
  have ht : Y.trace = 1 / 2 := by
    rw [show Y = (1 / 6 : ℝ) • (1 : HermitianMat (Fin 3) ℂ) from rfl, HermitianMat.trace_smul]
    norm_num
  obtain ⟨t, ⟨⟨Z, _, dom, z⟩, least⟩, best⟩ := exists_optimal_recovery η
  have ub := least (show 1 / 2 ∈ dominationTraces η from ⟨Y, hp, eq.le, ht.symm⟩)
  have lb := HermitianMat.trace_nonneg (sub_nonneg.mpr dom)
  rw [HermitianMat.trace_sub, HermitianMat.trace_kronecker, η.tr, ← z] at lb
  norm_num at ub lb; have tv : t = 1 / 4 := by linarith
  rwa [← tv]

end PhyslibExtTest.QuantumInfo.OperationalMinEntropy
