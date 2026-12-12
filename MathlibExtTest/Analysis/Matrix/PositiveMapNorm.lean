/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.PositiveMapNorm
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace MathlibExtTest.Analysis.Matrix.PositiveMapNorm

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def transposeMap : M →ₚ[ℂ] M := PositiveLinearMap.mk₀
  (transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap
  (fun _ h ↦ (nonneg_iff_posSemidef.mp h).transpose.nonneg)

-- Transposition is positive and has norm one, although even its two-by-two block amplification
-- fails to preserve positivity (use the rank-one matrix built from the diagonal vector).
example : ‖transposeMap.toLinearMap.toContinuousLinearMap‖ = 1 ∧
    ∃ B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, B.PosSemidef ∧
      ¬ (of fun (i j : Fin 2 × Fin 2) ↦ transposeMap (of fun a b ↦ B (i.1, a) (j.1, b))
        i.2 j.2).PosSemidef := by
  refine ⟨?_, ?_⟩
  · rw [positiveLinearMap_opNorm_eq_norm_one]; change ‖(1 : M)ᵀ‖ = 1; simp
  · let v (i : Fin 2 × Fin 2) : ℂ := if i.1 = i.2 then 1 else 0
    refine ⟨vecMulVec v (star v), posSemidef_vecMulVec_self_star _, ?_⟩
    intro h
    let x (i : Fin 2 × Fin 2) : ℂ := (!![0, 1; -1, 0] : M) i.1 i.2
    have bad := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1
    change 0 ≤ (star x ⬝ᵥ ((of fun (i j : Fin 2 × Fin 2) ↦
      v (i.1, j.2) * star (v (j.1, i.2))) *ᵥ x)).re at bad
    norm_num [x, v, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at bad

private noncomputable def traceMap : M →ₚ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
  PositiveLinearMap.mk₀
    ((LinearMap.toSpanSingleton ℂ (Matrix (Fin 1) (Fin 1) ℂ) 1).comp (traceLinearMap (Fin 2) ℂ ℂ))
    (fun A h ↦ by
      change 0 ≤ A.trace • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      exact (PosSemidef.one.smul (nonneg_iff_posSemidef.mp h).trace_nonneg).nonneg)

-- A nonunital map between different sizes: send a two-by-two matrix to its trace in size one.
example : ‖traceMap.toLinearMap.toContinuousLinearMap‖ = 2 := by
  rw [positiveLinearMap_opNorm_eq_norm_one]
  change ‖(1 : M).trace • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 2
  norm_num [norm_smul]

end MathlibExtTest.Analysis.Matrix.PositiveMapNorm
