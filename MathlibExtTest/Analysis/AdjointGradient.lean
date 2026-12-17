/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AdjointGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for adjoint gradients

The nonlinear example applies `MetaMathlibExt.adjoint_gradient_eq` to a quadratic residual
with a nonzero adjoint correction. The linear example checks both the transposed adjoint equation
and the gradient for a nonsymmetric, parameter-dependent matrix with nonzero state and parameter
derivatives.
-/

namespace MathlibExtTest.Analysis.AdjointGradient

open MetaMathlibExt
open scoped Matrix.Norms.Elementwise

example : jacobianMatrix (fun q : Fin 1 → ℝ => fun _ : Fin 1 =>
    q 0 * q 0 + 3 * q 0) (fun _ => 1) 0 0 = 5 := by
  let f : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → (Fin 1 → ℝ) :=
    fun z _ => z.1 0 ^ 2 - z.2 0 ^ 2
  let g : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ℝ :=
    fun z => z.1 0 * z.2 0 + 3 * z.2 0
  let x : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id
  let p : Fin 1 → ℝ := fun _ => 1
  have hf : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hx : ContDiff ℝ 1 x := contDiff_id
  have hjf : jacobianMatrix (fun y => f (y, p)) (x p) = !![2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [jacobianMatrix, f, x, p, id_eq, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, one_pow, deriv_sub_const]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).deriv
  have hjg : jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) =
      !![1] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [jacobianMatrix, g, x, p]
  have hjgp : jacobianMatrix (fun q => fun _ : Fin 1 => g (x p, q)) p =
      !![4] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [jacobianMatrix, g, x, p, id_eq, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, one_mul]
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_add
      (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 3)).deriv using 1 <;> norm_num
  have hjfp : jacobianMatrix (fun q => f (x p, q)) p = !![-2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [jacobianMatrix, f, x, p, id_eq, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, one_pow]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).const_sub 1 |>.deriv
  have hfx : IsUnit (jacobianMatrix (fun y => f (y, p)) (x p)) := by
    rw [hjf]
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    norm_num [Matrix.det_fin_one]
  have ha : (jacobianMatrix (fun y => f (y, p)) (x p)).transpose.mulVec
      (fun _ => 1 / 2) = jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0 := by
    ext i
    fin_cases i
    rw [hjf, hjg]
    norm_num [Matrix.mulVec, dotProduct]
  have h := (adjoint_gradient_eq Set.univ Set.univ f g x isOpen_univ isOpen_univ
    hf.contDiffOn hg.contDiffOn hx.contDiffOn (fun _ _ => Set.mem_univ _)
    (fun _ _ => by ext; simp [f, x]) p (Set.mem_univ _) hfx (fun _ => 1 / 2) ha).1
  have hi := congrFun h 0
  norm_num [hjgp, hjfp, Matrix.vecMul, dotProduct] at hi
  exact hi

example : (!![(1 : ℝ), 1; 0, 2]).transpose.mulVec (fun _ : Fin 2 => 1) = ![1, 3] ∧
    jacobianMatrix (fun q : Fin 1 → ℝ => fun _ : Fin 1 =>
      q 0 + 3 * (q 0 + 1) + 5 * q 0) (fun _ => 1) 0 0 = 9 := by
  let f : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → (Fin 2 → ℝ) := fun z =>
    ![z.1 0 + z.2 0 * z.1 1 - (z.2 0 ^ 2 + 2 * z.2 0),
      2 * z.1 1 - (2 * z.2 0 + 2)]
  let g : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → ℝ :=
    fun z => z.1 0 + 3 * z.1 1 + 5 * z.2 0
  let x : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun q => ![q 0, q 0 + 1]
  let A : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q => !![1, q 0; 0, 2]
  let b : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun q => ![q 0 ^ 2 + 2 * q 0, 2 * q 0 + 2]
  let p : Fin 1 → ℝ := fun _ => 1
  have hf : ContDiff ℝ 1 f := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [f] <;> fun_prop
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hx : ContDiff ℝ 1 x := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [x] <;> fun_prop
  have hA : ContDiff ℝ 1 A := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [A] <;> fun_prop
  have hb : ContDiff ℝ 1 b := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [b] <;> fun_prop
  have hjf : jacobianMatrix (fun y => f (y, p)) (x p) = A p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobianMatrix, f, A, x, p, Matrix.vecHead, Matrix.vecTail]
  have hjg : jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0 =
      ![1, 3] := by
    ext j
    fin_cases j <;> simp [jacobianMatrix, g, x, p, Matrix.vecHead, Matrix.vecTail]
  have hjgp : jacobianMatrix (fun q => fun _ : Fin 1 => g (x p, q)) p =
      fun _ _ => 5 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [jacobianMatrix, g, x, p]
  have hjb : jacobianMatrix b p = fun j _ => ![4, 2] j := by
    ext j i
    fin_cases i
    fin_cases j
    · simp only [jacobianMatrix, b, p, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      convert ((((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).fun_add
        (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 2)).deriv using 1 <;> norm_num
    · simp [jacobianMatrix, b, p]
  have hDA : HasDerivAt (fun t : ℝ => A (p + t • Pi.single 0 1))
      !![0, 1; 0, 0] 0 := by
    exact hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (fun j => by
      fin_cases i <;> fin_cases j
      · simpa [A] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [A, p] using (hasDerivAt_id (0 : ℝ)).const_add 1
      · simpa [A] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [A] using hasDerivAt_const (0 : ℝ) (2 : ℝ)))
  have hDAi : ∀ i : Fin 1, deriv (fun t : ℝ => A (p + t • Pi.single i 1)) 0 =
      !![0, 1; 0, 0] := by
    intro i
    fin_cases i
    exact hDA.deriv
  have hfx : IsUnit (jacobianMatrix (fun y => f (y, p)) (x p)) := by
    rw [hjf]
    apply (Matrix.isUnit_iff_isUnit_det (A p)).mpr
    norm_num [A, p, Matrix.det_fin_two]
  have ha : (jacobianMatrix (fun y => f (y, p)) (x p)).transpose.mulVec
      (fun _ => 1) = jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0 := by
    rw [hjf, hjg]
    ext i
    fin_cases i <;> norm_num [A, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hstate : ∀ q ∈ (Set.univ : Set (Fin 1 → ℝ)), f (x q, q) = 0 := by
    intro q _
    ext i
    fin_cases i <;> simp [f, x] <;> ring
  have hlinear : ∀ z ∈ (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))),
      f z = (A z.2).mulVec z.1 - b z.2 := by
    intro z _
    ext i
    fin_cases i <;> simp [f, A, b, dotProduct, Fin.sum_univ_two]
  have h := (adjoint_gradient_eq Set.univ Set.univ f g x isOpen_univ isOpen_univ
    hf.contDiffOn hg.contDiffOn hx.contDiffOn (fun _ _ => Set.mem_univ _) hstate
    p (Set.mem_univ _) hfx (fun _ => 1) ha).2 A b hA.contDiffOn hb.contDiffOn hlinear
  refine ⟨by simpa only [hjg, A, p] using h.1, ?_⟩
  have hi := congrFun h.2 0
  simp only [hDAi, hjb, hjgp, Pi.sub_apply] at hi
  norm_num [x, p, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi
  exact hi

end MathlibExtTest.Analysis.AdjointGradient
