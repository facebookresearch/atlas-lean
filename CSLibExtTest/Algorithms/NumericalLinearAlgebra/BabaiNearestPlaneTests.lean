/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.NumericalLinearAlgebra.BabaiNearestPlane
public import MathlibExt.LinearAlgebra.Matrix.QR

open InnerProductSpace Matrix
open Cslib.Algorithms.NumericalLinearAlgebra.Babai

namespace CSLibExtTest.Algorithms.NumericalLinearAlgebra.BabaiNearestPlane

private abbrev Vec := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec (x y : ℝ) : Vec := WithLp.toLp 2 ![x, y]

private noncomputable def basis : Fin 2 → Vec := ![vec 1 0, vec 1 1]

private noncomputable def target : Vec := vec (1 / 4) (1 / 2)

private lemma inner_vec (x y a b : ℝ) : inner ℝ (vec x y) (vec a b) = x * a + y * b := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vec, Fin.sum_univ_two, mul_comm]

private lemma gs_zero : gramSchmidt ℝ basis 0 = vec 1 0 := by
  exact gramSchmidt_bot ℝ basis

private lemma gs_one : gramSchmidt ℝ basis 1 = vec 0 1 := by
  have hi : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [gramSchmidt_def, hi, Finset.sum_singleton, Submodule.starProjection_singleton, gs_zero,
    show basis 1 = vec 1 1 from rfl]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← real_inner_self_eq_norm_sq, inner_vec]
  ext i
  fin_cases i <;> norm_num [vec]

-- The backward sweep first rounds `1/2` to `1`, then `-3/4` to `-1`.
-- A sweep in the other order would return `(1, 1)` instead of `(0, 1)`.
private lemma output : babaiNearestPlane basis target = vec 0 1 := by
  have hrange : List.finRange 2 = [0, 1] := by decide
  have hhalf : round (1 / 2 : ℝ) = 1 := round_eq_iff.mpr (by norm_num [Set.mem_Ico])
  have hneg : round (-3 / 4 : ℝ) = -1 := round_eq_iff.mpr (by norm_num [Set.mem_Ico])
  have hres : target - vec 1 1 = vec (-3 / 4) (-1 / 2) := by
    ext i
    fin_cases i <;> norm_num [target, vec]
  rw [babaiNearestPlane_eq_foldr, hrange, List.foldr_cons, List.foldr_cons, List.foldr_nil,
    sub_zero, gs_one]
  rw [show basis 1 = vec 1 1 from rfl, show basis 0 = vec 1 0 from rfl, gs_zero]
  simp only [target, inner_vec, mul_zero, mul_one, zero_add, add_zero, div_one, hhalf,
    Int.cast_one, one_smul]
  change vec 1 1 + (round (inner ℝ (target - vec 1 1) (vec 1 0)) : ℝ) • vec 1 0 = _
  rw [hres, inner_vec]
  norm_num [hneg]
  ext i
  fin_cases i <;> norm_num [vec]

-- The output is the explicit integer combination `-b₀ + b₁`.
example : babaiNearestPlane basis target = (-1 : ℤ) • basis 0 + (1 : ℤ) • basis 1 := by
  rw [output, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  ext i
  fin_cases i <;> norm_num [basis, vec]

-- Check each residual coordinate without the general correctness theorem.
example (j : Fin 2) :
    |inner ℝ (gramSchmidt ℝ basis j) (target - babaiNearestPlane basis target)| ≤
      ‖gramSchmidt ℝ basis j‖ ^ 2 / 2 := by
  have hres : target - vec 0 1 = vec (1 / 4) (-1 / 2) := by
    ext i
    fin_cases i <;> norm_num [target, vec]
  rw [output, hres]
  have hv0 : ‖vec 1 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq (vec 1 0), inner_vec]
    norm_num
  have hv1 : ‖vec 0 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq (vec 0 1), inner_vec]
    norm_num
  fin_cases j <;> norm_num [gs_zero, gs_one, hv0, hv1, inner_vec]

private def scaledBasis : Fin 2 → Fin 2 → ℚ := ![![2, 1], ![1, 1]]

private def scaledTarget : Fin 2 → ℚ := ![0, 1 / 4]

-- Here v₀ = (2, 1), v₁ = (-1/5, 2/5), with squared norms 5 and 1/5.
-- The rational sweep rounds (1/10)/(1/5) = 1/2 to 1 and then (-11/4)/5 = -11/20 to -1.
-- It returns -b₀ + b₁ = (-1, 0). Omitting the denominators would round both steps to zero.
example : babaiNearestPlane (fun j => WithLp.toLp 2 (fun i => (scaledBasis j i : ℝ)))
    (WithLp.toLp 2 (fun i => (scaledTarget i : ℝ))) = vec (-1) 0 := by
  obtain ⟨v, hrec, houtput⟩ := babaiNearestPlane_eq_rat scaledBasis scaledTarget
  have hi0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hi1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hv0 : v 0 = ![2, 1] := by simpa [hi0, scaledBasis] using hrec 0
  have hv1 : v 1 = ![-1 / 5, 2 / 5] := by
    rw [hrec 1, hi1, Finset.sum_singleton, hv0]
    ext i
    fin_cases i <;> norm_num [scaledBasis, dotProduct, Fin.sum_univ_two]
  have hrange : List.finRange 2 = [0, 1] := by decide
  have hc1 : round ((scaledTarget ⬝ᵥ v 1) / (v 1 ⬝ᵥ v 1)) = 1 := by
    rw [hv1, round_eq_iff]
    norm_num [scaledTarget, dotProduct, Fin.sum_univ_two, Set.mem_Ico]
  have hres : scaledTarget - scaledBasis 1 = ![-1, -3 / 4] := by
    ext i
    fin_cases i <;> norm_num [scaledBasis, scaledTarget]
  have hc0 : round ((scaledTarget - scaledBasis 1) ⬝ᵥ v 0 / (v 0 ⬝ᵥ v 0)) = -1 := by
    rw [hres, hv0, round_eq_iff]
    norm_num [dotProduct, Fin.sum_univ_two, Set.mem_Ico]
  rw [houtput, hrange]
  simp only [List.foldr_cons, List.foldr_nil, hc1, Int.cast_one, one_smul, hc0]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> norm_num [scaledTarget, scaledBasis, vec]

-- A negative half-integer also rounds toward positive infinity.
example : babaiNearestPlane (fun _ : Fin 1 => vec 1 0) (vec (-1 / 2) 2) = 0 := by
  have hrange : List.finRange 1 = [0] := by decide
  have hhalf : round (-1 / 2 : ℝ) = 0 := round_eq_iff.mpr (by norm_num [Set.mem_Ico])
  rw [babaiNearestPlane_eq_foldr, hrange, List.foldr_cons, List.foldr_nil, sub_zero,
    show gramSchmidt ℝ (fun _ : Fin 1 => vec 1 0) 0 = vec 1 0 from gramSchmidt_bot ℝ _,
    inner_vec, inner_vec]
  norm_num [hhalf]

-- The empty family returns zero; dependent zero vectors are no-ops.
example (b : Fin 0 → Vec) (t : Vec) : babaiNearestPlane b t = 0 := by
  rw [babaiNearestPlane_eq_foldr]
  rfl

example (t : Vec) : babaiNearestPlane (0 : Fin 1 → Vec) t = 0 := by
  have hrange : List.finRange 1 = [0] := by decide
  rw [babaiNearestPlane_eq_foldr, hrange]
  simp

-- Full-column-rank matrix clients use the same column family as the QR API.
example {m : Type*} [Fintype m] {k : ℕ} (A : Matrix m (Fin k) ℝ)
    (h : LinearIndependent ℝ Aᵀ) (t : EuclideanSpace ℝ m) (j : Fin k) :
    |inner ℝ (gramSchmidt ℝ (MathlibExt.LinearAlgebra.Matrix.QR.colVec A) j)
      (t - babaiNearestPlane (MathlibExt.LinearAlgebra.Matrix.QR.colVec A) t)| ≤
      ‖gramSchmidt ℝ (MathlibExt.LinearAlgebra.Matrix.QR.colVec A) j‖ ^ 2 / 2 := by
  have hcol := MathlibExt.LinearAlgebra.Matrix.QR.linearIndependent_colVec (A := A) h
  exact (babaiNearestPlane_spec (MathlibExt.LinearAlgebra.Matrix.QR.colVec A) hcol t).2 j

end CSLibExtTest.Algorithms.NumericalLinearAlgebra.BabaiNearestPlane
