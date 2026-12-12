/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

/-! # Reduced resolvent at an algebraically simple eigenvalue -/

@[expose] public section

open Matrix Module

namespace EigenpairPerturbation

/-- Let `lam` have algebraic multiplicity one for a real square matrix `A`, with right and
left eigenvectors `w` and `v` satisfying `vᵀw = 1`. Write `M = lam I - A`, `P = w vᵀ`.
Then `M + P` is invertible and `Z = (M + P)⁻¹ - P` satisfies `MZ = ZM = I - P`,
`vᵀZ = 0`, `MZM = M` and `ZMZ = Z`: it is the group inverse of `M`.

Sources: H. Caswell, *Matrix Population Models*, 2nd ed. (2001), §9.7 (spectral sensitivity);
the rank-one-shift construction and verification of the group inverse are derived here. -/
theorem reduced_resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (v w : Fin n → ℝ)
    (hs : A.charpoly.rootMultiplicity lam = 1) (hw : A *ᵥ w = lam • w)
    (hv : v ᵥ* A = lam • v) (hn : v ⬝ᵥ w = 1) :
    let M := lam • 1 - A
    let P := vecMulVec w v
    let Z := (M + P)⁻¹ - P
    IsUnit (M + P) ∧ M * Z = 1 - P ∧ Z * M = 1 - P ∧ v ᵥ* Z = 0 ∧
      M * Z * M = M ∧ Z * M * Z = Z := by
  let M := lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A
  let P := vecMulVec w v
  let B := M + P
  change IsUnit B ∧ _
  have mw : M *ᵥ w = 0 := by simp [M, sub_mulVec, smul_mulVec, hw]
  have vm : v ᵥ* M = 0 := by simp [M, vecMul_sub, vecMul_smul, hv]
  have vp : v ᵥ* P = v := by simp [P, vecMul_vecMulVec, hn]
  have mp : M * P = 0 := by simp [P, mul_vecMulVec, mw]
  have pm : P * M = 0 := by simp [P, vecMulVec_mul, vm]
  have pp : P * P = P := by simp [P, vecMulVec_mul_vecMulVec, hn]
  have vb : v ᵥ* B = v := by simp [B, vecMul_add, vm, vp]
  have w0 : w ≠ 0 := by rintro rfl; simp at hn
  let E := Module.End.eigenspace A.mulVecLin lam
  have we : w ∈ E := Module.End.mem_eigenspace_iff.mpr hw
  have rank : Module.finrank ℝ E = 1 := by
    have hle := LinearMap.finrank_eigenspace_le A.mulVecLin lam
    rw [Matrix.charpoly_mulVecLin, hs] at hle
    let u : E := ⟨w, we⟩
    have nz : u ≠ 0 := fun h => w0 (congrArg Subtype.val h)
    let _ : Nontrivial E := ⟨⟨u, 0, nz⟩⟩
    exact le_antisymm hle (Module.finrank_pos (R := ℝ) (M := E))
  have span := eq_span_singleton_of_mem_of_finrank_eq_one rank we w0
  have unit : IsUnit B := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective B.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro u hu
    have vu : v ⬝ᵥ u = 0 := by
      simpa only [dotProduct_mulVec, vb, dotProduct_zero] using congrArg (v ⬝ᵥ ·) hu
    have mu : lam • u - A *ᵥ u = 0 := by
      simpa [B, P, M, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, vu] using hu
    have ue : u ∈ E := Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp mu).symm
    rw [span] at ue
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ue
    simpa [dotProduct_smul, hn] using congrArg (· • w) vu
  have hbinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  have hinvb : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  have bp : B * P = P := by simp [B, add_mul, mp, pp]
  have pb : P * B = P := by simp [B, mul_add, pm, pp]
  have ip : B⁻¹ * P = P := by calc
    _ = B⁻¹ * (B * P) := congrArg _ bp.symm
    _ = _ := by rw [← mul_assoc, hinvb, one_mul]
  have pi' : P * B⁻¹ = P := by calc
    _ = (P * B) * B⁻¹ := congrArg (· * B⁻¹) pb.symm
    _ = _ := by rw [mul_assoc, hbinv, mul_one]
  have vi : v ᵥ* B⁻¹ = v := by calc
    _ = (v ᵥ* B) ᵥ* B⁻¹ := congrArg (· ᵥ* B⁻¹) vb.symm
    _ = _ := by rw [vecMul_vecMul, hbinv, vecMul_one]
  have mb : M = B - P := by simp [B]
  have mz : M * (B⁻¹ - P) = 1 - P := by
    rw [mul_sub, mp, sub_zero, mb, sub_mul, hbinv, pi']
  have zm : (B⁻¹ - P) * M = 1 - P := by
    rw [sub_mul, pm, sub_zero, mb, mul_sub, hinvb, ip]
  refine ⟨unit, mz, zm, ?_, ?_, ?_⟩
  · change v ᵥ* (B⁻¹ - P) = 0
    rw [vecMul_sub, vi, vp, sub_self]
  · change M * (B⁻¹ - P) * M = M
    rw [mz, sub_mul, one_mul, pm, sub_zero]
  · change (B⁻¹ - P) * M * (B⁻¹ - P) = B⁻¹ - P
    rw [zm, sub_mul, one_mul, mul_sub, pi', pp, sub_self, sub_zero]

end EigenpairPerturbation
