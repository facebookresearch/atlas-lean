/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.TwoGrid
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Galerkin coarsening for the one-dimensional Dirichlet model

With `2 * (m + 1)` fine intervals and `m + 1` coarse intervals, linear prolongation
and full weighting give `P * A_h * Q = A_H` for the second difference of `-u''`.
On each prolonged basis column the fine stencil cancels at the odd one-based nodes,
and gives half the coarse stencil at the even nodes. Full weighting contributes
another factor `1/2`, which is exactly the change from `h⁻²` to `(2h)⁻²`.

For symmetric `A` and half-transpose restriction, a transpose postsmoother gives
`Eᵀ * A = A * E`, not in general `Eᵀ = E`.
The normalized stencil identity identifies the child operator in
`Matrix.MultigridHierarchy.finer` at each eligible coarsening. Neither result is a
convergence claim.

## References

* D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*,
  2017–2018 version, Chapter 3, §3, pp. 44–47. See (3.9) and the following full-weighting
  choice, Algorithm 3.1 (p. 46) for the order `P * A * Q` and transpose postsmoothing,
  and Algorithm 3.2 (p. 47) for recursive coarsening.
  <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
-/

open scoped Matrix

namespace Matrix

@[expose] public section

/-- The unscaled tridiagonal stencil of `-u''` on `n` interior nodes with zero Dirichlet
values. The boundary values are omitted, so each endpoint row keeps only its interior
neighbor. -/
noncomputable def dirichletStencil1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i.val = j.val then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

/-- The Dirichlet second-difference matrix on `n` interior nodes at spacing `h`: the
unscaled stencil multiplied by `1 / h²`. At `h = 0` this is zero by totalization. -/
noncomputable def dirichletMatrix1D (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (h ^ 2)⁻¹ • dirichletStencil1D n

end

-- The three fine nodes in the support of coarse basis column `j`, in left-to-right order.
private def fineNode {m : ℕ} (j : Fin m) (r : Fin 3) : Fin (2 * m + 1) :=
  ⟨2 * j.val + r.val, by
    have hj := j.isLt
    have hr := r.isLt
    omega⟩

private theorem fineNode_zero_val {m : ℕ} (j : Fin m) :
    (fineNode j 0).val = 2 * j.val := rfl

private theorem fineNode_one_val {m : ℕ} (j : Fin m) :
    (fineNode j 1).val = 2 * j.val + 1 := rfl

private theorem fineNode_two_val {m : ℕ} (j : Fin m) :
    (fineNode j 2).val = 2 * j.val + 2 := rfl

private theorem sum_mul_ite_val {n : ℕ} (a : Fin n) (f : Fin n → ℝ) (c : ℝ) :
    Finset.sum Finset.univ (fun k : Fin n ↦ f k * (if k.val = a.val then c else 0)) = f a * c := by
  calc
    _ = f a * (if a.val = a.val then c else 0) := by
      apply Finset.sum_eq_single a
      · intro b _ hb
        have hval : b.val ≠ a.val := fun e ↦ hb (Fin.ext e)
        simp [hval]
      · simp
    _ = _ := by simp

-- All three contributing nodes lie in the interior, even for the first and last columns.
private theorem stencil_mul_prolongation_apply {m : ℕ} (i : Fin (2 * m + 1)) (j : Fin m) :
    (dirichletStencil1D (2 * m + 1) * linearProlongation1D m) i j =
      dirichletStencil1D (2 * m + 1) i (fineNode j 0) * (1 / 2) +
      dirichletStencil1D (2 * m + 1) i (fineNode j 1) +
      dirichletStencil1D (2 * m + 1) i (fineNode j 2) * (1 / 2) := by
  have hq (k : Fin (2 * m + 1)) : linearProlongation1D m k j =
      (if k.val = (fineNode j 0).val then (1 / 2 : ℝ) else 0) +
      (if k.val = (fineNode j 1).val then 1 else 0) +
      (if k.val = (fineNode j 2).val then 1 / 2 else 0) := by
    simp only [linearProlongation1D, fineNode_zero_val, fineNode_one_val, fineNode_two_val]
    by_cases h₁ : k.val = 2 * j.val + 1
    · have h₀ : k.val ≠ 2 * j.val := by omega
      have h₂ : k.val ≠ 2 * j.val + 2 := by omega
      norm_num [h₀, h₁, h₂]
    · by_cases h₀ : k.val = 2 * j.val
      · have h₂ : k.val ≠ 2 * j.val + 2 := by omega
        norm_num [h₀, h₁, h₂]
      · by_cases h₂ : k.val = 2 * j.val + 2 <;> norm_num [h₀, h₁, h₂]
  simp only [Matrix.mul_apply, hq, mul_add, Finset.sum_add_distrib, sum_mul_ite_val, mul_one]

-- Odd one-based nodes are midpoints, including the two next to the zero boundary values.
private theorem stencil_mul_prolongation_odd {m : ℕ} (i : Fin (2 * m + 1)) (j : Fin m)
    (hi : i.val % 2 = 0) : (dirichletStencil1D (2 * m + 1) * linearProlongation1D m) i j = 0 := by
  have hl : ¬(i.val + 1 = 2 * j.val ∨ 2 * j.val + 1 = i.val) := by omega
  have hc : i.val ≠ 2 * j.val + 1 := by omega
  have hr : ¬(i.val + 1 = 2 * j.val + 2 ∨ (2 * j.val + 2) + 1 = i.val) := by omega
  have hadj : (i.val + 1 = 2 * j.val + 1 ∨ (2 * j.val + 1) + 1 = i.val) ↔
      i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 := by omega
  rw [stencil_mul_prolongation_apply]
  simp only [dirichletStencil1D, fineNode_zero_val, fineNode_one_val, fineNode_two_val,
    hl, hc, hr, hadj, ite_false]
  by_cases h₀ : i.val = 2 * j.val
  · have h₂ : i.val ≠ 2 * j.val + 2 := by omega
    norm_num [h₀, h₂]
  · by_cases h₂ : i.val = 2 * j.val + 2 <;> norm_num [h₀, h₂]

-- At an even one-based node, the stencil is half of the coarse stencil.
private theorem stencil_mul_prolongation_center {m : ℕ} (i j : Fin m) :
    (dirichletStencil1D (2 * m + 1) * linearProlongation1D m) (fineNode i 1) j =
      (1 / 2 : ℝ) * dirichletStencil1D m i j := by
  have hl : 2 * i.val + 1 ≠ 2 * j.val := by omega
  have hr : 2 * i.val + 1 ≠ 2 * j.val + 2 := by omega
  have hc : ¬((2 * i.val + 1) + 1 = 2 * j.val + 1 ∨
      (2 * j.val + 1) + 1 = 2 * i.val + 1) := by omega
  have hleft : ((2 * i.val + 1) + 1 = 2 * j.val ∨ 2 * j.val + 1 = 2 * i.val + 1) ↔
      i.val + 1 = j.val ∨ i.val = j.val := by omega
  have hcenter : (2 * i.val + 1 = 2 * j.val + 1) ↔ i.val = j.val := by omega
  have hright : ((2 * i.val + 1) + 1 = 2 * j.val + 2 ∨
      (2 * j.val + 2) + 1 = 2 * i.val + 1) ↔ i.val = j.val ∨ j.val + 1 = i.val := by omega
  rw [stencil_mul_prolongation_apply]
  simp only [dirichletStencil1D, fineNode_zero_val, fineNode_one_val, fineNode_two_val,
    hl, hr, hc, hleft, hcenter, hright, ite_false]
  by_cases hd : i.val = j.val
  · norm_num [hd]
  · by_cases hl' : i.val + 1 = j.val
    · have hr' : j.val + 1 ≠ i.val := by omega
      norm_num [hd, hl', hr']
    · by_cases hr' : j.val + 1 = i.val <;> norm_num [hd, hl', hr']

public section

/-- Linear prolongation and full weighting coarsen the unscaled Dirichlet stencil to
one quarter of the unscaled coarse stencil. In coarse row `i`, only the fine node of
one-based rank `2 * i.val + 2` contributes to the restricted stencil column. -/
theorem fullWeighting1D_mul_dirichletStencil1D (m : ℕ) :
    fullWeighting1D m * dirichletStencil1D (2 * m + 1) * linearProlongation1D m =
      (1 / 4 : ℝ) • dirichletStencil1D m := by
  rw [Matrix.mul_assoc]
  ext i j
  let c := fineNode i 1
  calc
    _ = fullWeighting1D m i c *
        (dirichletStencil1D (2 * m + 1) * linearProlongation1D m) c j := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_single c
      · intro b _ hb
        by_cases hodd : b.val % 2 = 0
        · rw [stencil_mul_prolongation_odd _ _ hodd, mul_zero]
        · have h₁ : b.val ≠ 2 * i.val + 1 := by
            intro heq
            apply hb
            apply Fin.ext
            simpa only [c, fineNode_one_val] using heq
          have h₀ : b.val ≠ 2 * i.val := by omega
          have h₂ : b.val ≠ 2 * i.val + 2 := by omega
          have hp : fullWeighting1D m i b = 0 := by
            change (1 / 2 : ℝ) * linearProlongation1D m b i = 0
            simp [linearProlongation1D, h₀, h₁, h₂]
          rw [hp, zero_mul]
      · simp
    _ = _ := by
      have hp : fullWeighting1D m i c = (1 / 2 : ℝ) := by
        change (1 / 2 : ℝ) * linearProlongation1D m c i = 1 / 2
        simp [linearProlongation1D, c, fineNode_one_val]
      rw [hp]
      dsimp only [c]
      rw [stencil_mul_prolongation_center]
      change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * dirichletStencil1D m i j) =
        (1 / 4 : ℝ) * dirichletStencil1D m i j
      ring

/-- The Galerkin product for the Dirichlet model is the same discretization at twice
the spacing. For a unit interval take `h = 1 / (2 * (m + 1))`, as in
`Matrix.TwoGridLevel.coarseMatrix_eq_dirichletMatrix1D`. The algebra also holds at
`h = 0`: both scaled matrices then vanish. -/
theorem fullWeighting1D_mul_dirichletMatrix1D (m : ℕ) (h : ℝ) :
    fullWeighting1D m * dirichletMatrix1D (2 * m + 1) h * linearProlongation1D m =
      dirichletMatrix1D m (2 * h) := by
  have hscale : (h ^ 2)⁻¹ * (1 / 4 : ℝ) = ((2 * h) ^ 2)⁻¹ := by
    by_cases hz : h = 0
    · norm_num [hz]
    · field_simp [hz]
      ring
  simp only [dirichletMatrix1D, Matrix.mul_smul, Matrix.smul_mul,
    fullWeighting1D_mul_dirichletStencil1D, smul_smul, hscale]

namespace TwoGridLevel

/-- If `g.A` is `dirichletMatrix1D (2 * m + 1) (1 / (2 * (m + 1)))`,
`g.Q` is `linearProlongation1D m`, and `g.P` is `fullWeighting1D m`, then
`g.coarseMatrix` is the rediscretized Dirichlet matrix at spacing `1 / (m + 1)`.
For every eligible coarsening (`m ≥ 1`), this rewrites the child index of
`Matrix.MultigridHierarchy.finer`, so a hierarchy for the rediscretized matrix
can serve as its coarse argument. -/
theorem coarseMatrix_eq_dirichletMatrix1D {m : ℕ} (g : TwoGridLevel ℝ (Fin (2 * m + 1)) (Fin m))
    (hA : g.A = dirichletMatrix1D (2 * m + 1) (1 / (2 * ((m : ℝ) + 1))))
    (hQ : g.Q = linearProlongation1D m) (hP : g.P = fullWeighting1D m) :
    g.coarseMatrix = dirichletMatrix1D m (1 / ((m : ℝ) + 1)) := by
  have hH : 2 * (1 / (2 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by
    by_cases hz : (m : ℝ) + 1 = 0
    · norm_num [hz]
    · field_simp [hz]
  rw [coarseMatrix, hA, hQ, hP, fullWeighting1D_mul_dirichletMatrix1D, hH]

/-- With symmetric `A`, half-transpose restriction, and the `B`/`Bᵀ` smoother pair,
`A * E` is symmetric for the two-grid error matrix `E = g.errorMatrix`. This does
not assert symmetry of `E` itself. The identity holds for the totalized matrix
inverse; a unit coarse determinant is needed to interpret it as an exact solve. -/
theorem transpose_errorMatrix_mul {fine coarse : Type*} [Fintype fine] [Fintype coarse]
    [DecidableEq fine] [DecidableEq coarse] (g : TwoGridLevel ℝ fine coarse)
    (hA : g.Aᵀ = g.A) (hP : g.P = (1 / 2 : ℝ) • g.Qᵀ) :
    g.errorMatrixᵀ * g.A = g.A * g.errorMatrix := by
  have hcoarse : g.coarseMatrixᵀ = g.coarseMatrix := by
    simp only [coarseMatrix, hP, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_transpose, hA, Matrix.smul_mul, Matrix.mul_assoc]
  have hinv : (g.coarseMatrix⁻¹)ᵀ = g.coarseMatrix⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hcoarse]
  let K := g.Q * g.coarseMatrix⁻¹ * g.P
  have hK : Kᵀ = K := by
    simp only [K, hP, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_transpose, hinv, Matrix.mul_smul, Matrix.mul_assoc]
  let S := 1 - g.B * g.A
  let T := 1 - g.Bᵀ * g.A
  let C := 1 - K * g.A
  have commute (L : Matrix fine fine ℝ) :
      (1 - L * g.A)ᵀ * g.A = g.A * (1 - Lᵀ * g.A) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hA,
      sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
  have hS : Sᵀ * g.A = g.A * T := commute g.B
  have hT : Tᵀ * g.A = g.A * S := by
    simpa only [S, T, Matrix.transpose_transpose] using commute g.Bᵀ
  have hC : Cᵀ * g.A = g.A * C := by
    simpa only [C, hK] using commute K
  change (T * C * S)ᵀ * g.A = g.A * (T * C * S)
  calc
    _ = Sᵀ * (Cᵀ * (Tᵀ * g.A)) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Sᵀ * (Cᵀ * g.A) * S := by simp only [hT, Matrix.mul_assoc]
    _ = (Sᵀ * g.A) * C * S := by simp only [hC, Matrix.mul_assoc]
    _ = _ := by simp only [hS, Matrix.mul_assoc]

end TwoGridLevel

end

end Matrix
