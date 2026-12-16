/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerDecayCertificate
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Tests for decay certificates from the Perron root of a Metzler matrix

The Metzler matrix `W = !![-3, 2; 1, -2]` has eigenvalues `-1` and `-4`, with left Perron
eigenvector `u = (1, 2)` and right Perron eigenvector `(1, 1)` for `r = -1`. The tests check the
real-part bound and its failure below `-1`, the bound `1` for `2 • W + 3 • 1`, the eigenvalue `-4`,
and the decay of `u ⬝ x(t) = 3 e^{-t}` along the solution `x(t) = e^{-t} (1, 1)` of `x' = W x`.
-/

@[expose] public section

open Real
open scoped Matrix
open MetaMathlibExt.Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerDecayCertificate

/-- An asymmetric irreducible Metzler matrix. -/
abbrev W : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 2; 1, -2]

theorem hW : ∀ i j, i ≠ j → 0 ≤ W i j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem hirr : IsSupportIrreducible W := by
  intro i j
  by_cases h : i = j
  · subst h
    exact .refl
  · refine Relation.ReflTransGen.single ⟨h, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all

theorem hu : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> norm_num

theorem huW : ![1, 2] ᵥ* W = (-1 : ℝ) • ![1, 2] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

-- Every complex eigenvalue of `W` has real part at most the Perron root `-1`.
theorem re_le : ∀ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), μ.re ≤ -1 :=
  fun _ hμ => hirr.re_le_of_mem_spectrum hW hu huW hμ

-- The bound `-1` is attained, so the real parts are not all at most `-2`.
example : ¬ ∀ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), μ.re ≤ -2 := by
  rw [hirr.forall_re_le_iff hW hu huW]
  norm_num

example : (∀ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), μ.re ≤ -1) :=
  (hirr.forall_re_le_iff hW hu huW (-1)).2 le_rfl

-- `-1` is an eigenvalue, with right eigenvector `(1, 1)`.
example : ((-1 : ℝ) : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
  refine mem_spectrum_of_mulVec_eq_smul (v := ![1, 1]) (fun h => by simpa using congrFun h 0) ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

-- `-4` is the other eigenvalue, and its real part is below the Perron root.
example : (-4 : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
  simp
  norm_num

-- After the affine change `2 • W + 3 • 1`, the real parts are at most `2 · (-1) + 3 = 1`.
example : ∀ μ ∈ spectrum ℂ (((2 : ℝ) • W + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
    (algebraMap ℝ ℂ)), μ.re ≤ 1 := by
  intro μ hμ
  have := hirr.re_le_of_mem_spectrum_smul_add hW hu huW (c := 2) (d := 3) (by norm_num) hμ
  linarith

-- `1 = 2 · (-1) + 3` is an eigenvalue of `2 • W + 3 • 1`, so the affine bound is attained.
example : ((1 : ℝ) : ℂ) ∈ spectrum ℂ (((2 : ℝ) • W + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
    (algebraMap ℝ ℂ)) := by
  refine mem_spectrum_of_mulVec_eq_smul (v := ![1, 1]) (fun h => by simpa using congrFun h 0) ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
    norm_num

/-- The solution `x(t) = e^{-t} (1, 1)` of `x' = W x`. -/
noncomputable abbrev x (t : ℝ) : Fin 2 → ℝ := ![exp (-t), exp (-t)]

theorem hx (t : ℝ) : HasDerivAt x (W *ᵥ x t) t := by
  have he : HasDerivAt (fun s => exp (-s)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hWx : W *ᵥ x t = ![-exp (-t), -exp (-t)] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hWx, hasDerivAt_pi]
  intro i
  fin_cases i <;> simpa using he

-- The left Perron combination `x₀ + 2 x₁ = 3 e^{-t}` decays at rate `1` from every `t₀`.
example (t₀ t : ℝ) (ht : t₀ ≤ t) :
    (![1, 2] : Fin 2 → ℝ) ⬝ᵥ x t ≤ exp (-(1 * (t - t₀))) * (![1, 2] : Fin 2 → ℝ) ⬝ᵥ x t₀ :=
  dotProduct_le_exp_mul_of_vecMul_eq_smul (fun i => (hu i).le) huW le_rfl
    (fun s _ => hx s) (fun s _ i => by fin_cases i <;> simp [x, (exp_pos _).le])
    (fun s _ => le_rfl) ht

-- The combination is `3 e^{-t}`, so the bound holds with equality.
example (t₀ t : ℝ) :
    (![1, 2] : Fin 2 → ℝ) ⬝ᵥ x t = exp (-(1 * (t - t₀))) * (![1, 2] : Fin 2 → ℝ) ⬝ᵥ x t₀ := by
  simp only [x, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -(t) = -(1 * (t - t₀)) + -t₀ by ring, exp_add]
  ring

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerDecayCertificate
