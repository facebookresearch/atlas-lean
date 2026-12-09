/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.So3CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the so(3) cross-product isomorphism

Concrete consumers of every component of `MathlibExt.Physics.so3_crossProduct` use
nonparallel vectors, a vector with three nonzero coordinates, a quarter-turn rotation,
and a nonconstant smooth rotation curve. The general-domain curve is zero outside its
open domain; its spatial and body angular-velocity matrices at zero are distinct and nonzero.
-/

public section

namespace MathlibExtTest.Physics.So3CrossProduct

open scoped Matrix Matrix.Norms.Elementwise

private def a : Fin 3 → ℝ := ![1, 2, 3]
private def b : Fin 3 → ℝ := ![2, -1, 4]
private def c : Fin 3 → ℝ := ![3, 1, -2]
private def quarterTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

private lemma quarterTurn_mem :
    quarterTurn ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [quarterTurn, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
  · norm_num [quarterTurn, Matrix.det_fin_three]

example : ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ,
    (e a : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.crossProductMatrix a ∧ e a ≠ e b := by
  obtain ⟨e, he⟩ := MathlibExt.Physics.so3_crossProduct.1
  refine ⟨e, he a, fun h => ?_⟩
  have h0 := congrFun (e.injective h) 0
  norm_num [a, b] at h0

example : Matrix.crossProductMatrix a = !![0, -3, 2; 3, 0, -1; -2, 1, 0] := by
  simpa [a] using MathlibExt.Physics.so3_crossProduct.2.1 a

example : Matrix.crossProductMatrix a *ᵥ b = ![11, 2, -5] := by
  rw [MathlibExt.Physics.so3_crossProduct.2.2.1]
  ext i
  fin_cases i <;> norm_num [a, b, cross_apply]

example : Matrix.crossProductMatrix a * Matrix.crossProductMatrix b -
    Matrix.crossProductMatrix b * Matrix.crossProductMatrix a =
      Matrix.crossProductMatrix ![11, 2, -5] := by
  have h : Matrix.crossProductMatrix a * Matrix.crossProductMatrix b -
      Matrix.crossProductMatrix b * Matrix.crossProductMatrix a =
        Matrix.crossProductMatrix (a ⨯₃ b) := MathlibExt.Physics.so3_crossProduct.2.2.2.1 a b
  rw [h]
  congr 1
  ext i
  fin_cases i <;> norm_num [a, b, cross_apply]

example :
    let hat := Matrix.crossProductMatrix
    let comm := fun A B : Matrix (Fin 3) (Fin 3) ℝ => A * B - B * A
    comm (hat a) (comm (hat b) (hat c)) +
      comm (hat b) (comm (hat c) (hat a)) +
      comm (hat c) (comm (hat a) (hat b)) = 0 :=
  MathlibExt.Physics.so3_crossProduct.2.2.2.2.1 a b c

example : Matrix.crossProductMatrix a ^ 2 = Matrix.of (fun i j => a i * a j) -
    (14 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    Matrix.crossProductMatrix a ^ 3 = (-14 : ℝ) • Matrix.crossProductMatrix a := by
  have h := MathlibExt.Physics.so3_crossProduct.2.2.2.2.2.1 a
  norm_num [a, Fin.sum_univ_three] at h
  simpa only [a, neg_smul] using h

example : quarterTurn * Matrix.crossProductMatrix a * quarterTurnᵀ =
    Matrix.crossProductMatrix ![-2, 1, 3] := by
  rw [MathlibExt.Physics.so3_crossProduct.2.2.2.2.2.2.1 quarterTurn quarterTurn_mem]
  congr 1
  ext i
  fin_cases i <;> norm_num [quarterTurn, a, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private noncomputable def rotationCurve (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Q + Real.sin t • (Matrix.crossProductMatrix ![1, 0, 0] * Q) +
    (1 - Real.cos t) • (Matrix.crossProductMatrix ![1, 0, 0] ^ 2 * Q)

private lemma rotationCurve_smooth (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ 1 (rotationCurve Q) := by
  unfold rotationCurve
  fun_prop

private lemma rotationCurve_deriv (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    deriv (rotationCurve Q) 0 = Matrix.crossProductMatrix ![1, 0, 0] * Q := by
  let : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    (inferInstance : PseudoMetricSpace (Matrix (Fin 3) (Fin 3) ℝ)).toUniformSpace.toTopologicalSpace
  have h : HasDerivAt (rotationCurve Q) (Matrix.crossProductMatrix ![1, 0, 0] * Q) 0 := by
    unfold rotationCurve
    convert ((hasDerivAt_const (0 : ℝ) Q).add
      ((Real.hasDerivAt_sin 0).smul_const (Matrix.crossProductMatrix ![1, 0, 0] * Q))).add
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).smul_const
        (Matrix.crossProductMatrix ![1, 0, 0] ^ 2 * Q)) using 1
    simp
  exact h.deriv

private lemma rotationCurve_mem (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ) :
    rotationCurve Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h1 : rotationCurve 1 t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotationCurve, Matrix.crossProductMatrix, pow_two, Matrix.mul_apply,
          Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [rotationCurve, Matrix.crossProductMatrix, pow_two, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have heq : rotationCurve Q t = rotationCurve 1 t * Q := by
    simp only [rotationCurve, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  rw [heq]
  exact (Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem h1 hQ

example : deriv (rotationCurve 1) 0 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
    deriv (rotationCurve 1) 0 ≠ 0 := by
  refine ⟨MathlibExt.Physics.so3_crossProduct.2.2.2.2.2.2.2.1 1 (rotationCurve 1)
    (by norm_num) (rotationCurve_smooth 1).contDiffOn
    (fun t _ => rotationCurve_mem 1 (by simp) t) (by simp [rotationCurve]), ?_⟩
  rw [rotationCurve_deriv, Matrix.mul_one]
  intro h
  have h21 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 1) h
  norm_num [Matrix.crossProductMatrix] at h21

open scoped Classical in
private noncomputable def localCurve (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if t ∈ Set.Ioo (-1 : ℝ) 2 then rotationCurve quarterTurn t else 0

private lemma localCurve_smooth : ContDiffOn ℝ 1 localCurve (Set.Ioo (-1 : ℝ) 2) := by
  apply (rotationCurve_smooth quarterTurn).contDiffOn.congr
  intro t ht
  simp [localCurve, ht]

private lemma localCurve_deriv :
    deriv localCurve 0 = Matrix.crossProductMatrix ![1, 0, 0] * quarterTurn := by
  have heq : localCurve =ᶠ[nhds 0] rotationCurve quarterTurn := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 by norm_num)]
      with t ht
    simp [localCurve, ht]
  have hd : deriv localCurve 0 = deriv (rotationCurve quarterTurn) 0 := heq.deriv_eq
  exact hd.trans (rotationCurve_deriv quarterTurn)

example :
    deriv localCurve 0 * (localCurve 0)ᵀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
    (localCurve 0)ᵀ * deriv localCurve 0 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
    deriv localCurve 0 * (localCurve 0)ᵀ ≠ 0 ∧
    (localCurve 0)ᵀ * deriv localCurve 0 ≠ 0 ∧
    deriv localCurve 0 * (localCurve 0)ᵀ ≠ (localCurve 0)ᵀ * deriv localCurve 0 := by
  have h := MathlibExt.Physics.so3_crossProduct.2.2.2.2.2.2.2.2
    (Set.Ioo (-1 : ℝ) 2) localCurve isOpen_Ioo localCurve_smooth
    (fun t ht => by
      simpa [localCurve, ht] using rotationCurve_mem quarterTurn quarterTurn_mem t)
    0 (by norm_num)
  refine ⟨h.1, h.2, ?_, ?_, ?_⟩
  · intro heq
    have h21 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 1) heq
    norm_num [localCurve_deriv, localCurve, rotationCurve, quarterTurn,
      Matrix.crossProductMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h21
  · intro heq
    have h20 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 0) heq
    norm_num [localCurve_deriv, localCurve, rotationCurve, quarterTurn,
      Matrix.crossProductMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h20
  · intro heq
    have h21 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 1) heq
    norm_num [localCurve_deriv, localCurve, rotationCurve, quarterTurn,
      Matrix.crossProductMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h21

example : localCurve 3 = 0 := by
  norm_num [localCurve]

end MathlibExtTest.Physics.So3CrossProduct
