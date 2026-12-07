/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-!
# Two-grid iteration

Presmoothing updates the fine iterate, and the recomputed residual is restricted to the
coarse space. The fine iterate is corrected by prolongating the coarse correction, and
the transpose smoother is applied to the remaining residual. We prove the ordered product
for the new error with an exact coarse solve, define the recursive V-cycle, and give
linear interpolation and full weighting on a one-dimensional mesh with zero endpoints.
An arbitrary smoother need not reduce the residual; no convergence estimate is asserted.

## References

* D. N. Arnold, *Lecture Notes on Numerical Analysis of Partial Differential Equations*,
  2017–2018 version, Chapter 3, §3, Algorithm 3.1, for the transpose postsmoother and
  the exact coarse correction.
  <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
* Gilbert Strang, *Computational Science and Engineering*, draft §6.3, “Multigrid
  Methods,” MIT OpenCourseWare 18.086 (Spring 2006), course resource `am63`,
  two-grid correction and V-cycles.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-- Data for one two-grid level: a fine operator, a residual smoother, and the maps that
prolongate a coarse correction and restrict a fine residual. Invertibility is a separate
hypothesis on the operators, not on the transfers individually. -/
structure TwoGridLevel (R : Type*) (fine coarse : Type*) where
  /-- Fine-grid system matrix. -/
  A : Matrix fine fine R
  /-- Approximate inverse used for presmoothing; its transpose is used for postsmoothing. -/
  B : Matrix fine fine R
  /-- Prolongation from the coarse space into the fine space. -/
  Q : Matrix fine coarse R
  /-- Restriction from the fine space into the coarse space. -/
  P : Matrix coarse fine R

namespace TwoGridLevel

variable {R fine coarse : Type*}

/-- The coarse operator is the product `P * A * Q`. -/
def coarseMatrix [Semiring R] [Fintype fine] (g : TwoGridLevel R fine coarse) :
    Matrix coarse coarse R := g.P * g.A * g.Q

/-- Update an iterate by applying `B` to its residual `f - A *ᵥ u`. -/
def smootherUpdate [Ring R] [Fintype fine] (A B : Matrix fine fine R)
    (f u : fine → R) : fine → R := u + B *ᵥ (f - A *ᵥ u)

/-- One two-grid update with a given coarse solver. Presmooth with `B`, restrict the
resulting residual with `P`, prolongate the returned coarse correction with `Q`, then
postsmooth the corrected iterate with `Bᵀ`. -/
def stepWith [Ring R] [Fintype fine] [Fintype coarse] (g : TwoGridLevel R fine coarse)
    (coarseSolve : (coarse → R) → (coarse → R)) (f u : fine → R) : fine → R :=
  let pre := smootherUpdate g.A g.B f u
  let corrected := pre + g.Q *ᵥ coarseSolve (g.P *ᵥ (f - g.A *ᵥ pre))
  smootherUpdate g.A g.Bᵀ f corrected

variable [CommRing R] [Fintype fine] [Fintype coarse] [DecidableEq fine] [DecidableEq coarse]

/-- One two-grid iteration with the coarse inverse as the solver. It is an exact coarse
solve when the coarse determinant is a unit. Otherwise the totalized matrix inverse is
zero, so the coarse correction vanishes and only the two smoothing updates remain. -/
noncomputable def step (g : TwoGridLevel R fine coarse) (f u : fine → R) : fine → R :=
  g.stepWith (fun r ↦ g.coarseMatrix⁻¹ *ᵥ r) f u

/-- The three error factors in application order (right to left): presmoother, coarse
correction, transpose postsmoother. If the coarse determinant is not a unit, the
coarse inverse is zero and the middle factor is the identity. -/
noncomputable def errorMatrix (g : TwoGridLevel R fine coarse) : Matrix fine fine R :=
  (1 - g.Bᵀ * g.A) * (1 - g.Q * g.coarseMatrix⁻¹ * g.P * g.A) * (1 - g.B * g.A)

private theorem sub_smootherUpdate_eq (A B : Matrix fine fine R) {f solution : fine → R}
    (h : A *ᵥ solution = f) (u : fine → R) :
    solution - smootherUpdate A B f u = (1 - B * A) *ᵥ (solution - u) := by
  rw [← h]
  simp only [smootherUpdate, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel

/-- For any solution of the fine system, one two-grid iteration propagates its error
by `errorMatrix`. The algebraic identity needs only the fine equation; invertibility
of the coarse matrix is needed to interpret its inverse as an exact solve. -/
theorem sub_step_eq_mulVec (g : TwoGridLevel R fine coarse) {f solution : fine → R}
    (h : g.A *ᵥ solution = f) (u : fine → R) :
    solution - g.step f u = g.errorMatrix *ᵥ (solution - u) := by
  let pre := smootherUpdate g.A g.B f u
  have hpre : solution - pre = (1 - g.B * g.A) *ᵥ (solution - u) :=
    sub_smootherUpdate_eq g.A g.B h u
  have hcorrect : solution - (pre + g.Q *ᵥ (g.coarseMatrix⁻¹ *ᵥ
      (g.P *ᵥ (f - g.A *ᵥ pre)))) =
      (1 - g.Q * g.coarseMatrix⁻¹ * g.P * g.A) *ᵥ (solution - pre) := by
    rw [← h]
    simp only [sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub]
    abel
  change solution - smootherUpdate g.A g.Bᵀ f
    (pre + g.Q *ᵥ (g.coarseMatrix⁻¹ *ᵥ (g.P *ᵥ (f - g.A *ᵥ pre)))) = _
  rw [sub_smootherUpdate_eq g.A g.Bᵀ h, hcorrect, hpre, errorMatrix,
    mulVec_mulVec, mulVec_mulVec]

omit [DecidableEq fine] in
/-- With an invertible coarse operator, exact coarse correction reproduces every
prolongated coarse error. This is the effect of the middle factor before postsmoothing. -/
theorem correction_mulVec_prolongation (g : TwoGridLevel R fine coarse)
    (hcoarse : IsUnit g.coarseMatrix.det) (v : coarse → R) :
    g.Q *ᵥ (g.coarseMatrix⁻¹ *ᵥ (g.P *ᵥ (g.A *ᵥ (g.Q *ᵥ v)))) = g.Q *ᵥ v := by
  have h : g.P *ᵥ (g.A *ᵥ (g.Q *ᵥ v)) = g.coarseMatrix *ᵥ v := by
    simp only [mulVec_mulVec, coarseMatrix, Matrix.mul_assoc]
  have hsolve : g.coarseMatrix⁻¹ *ᵥ (g.coarseMatrix *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hcoarse, one_mulVec]
  rw [h, hsolve]

/-- If the fine matrix is invertible, the error from `A⁻¹ *ᵥ f` obeys the two-grid
error-propagation formula. -/
theorem inverse_sub_step_eq_mulVec (g : TwoGridLevel R fine coarse) (hA : IsUnit g.A.det)
    (f u : fine → R) :
    g.A⁻¹ *ᵥ f - g.step f u = g.errorMatrix *ᵥ (g.A⁻¹ *ᵥ f - u) := by
  apply g.sub_step_eq_mulVec
  rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]

end TwoGridLevel

/-- A finite multigrid hierarchy indexed by its fine system matrix. A base level has
an invertible operator for an exact solve. A recursive level strictly decreases the number
of unknowns, and the next level's operator is precisely the current Galerkin product. -/
inductive MultigridHierarchy (R : Type*) [CommRing R] :
    {n : ℕ} → Matrix (Fin n) (Fin n) R → Type _
  | base {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
      MultigridHierarchy R A
  | finer {n m : ℕ} (g : TwoGridLevel R (Fin n) (Fin m)) (h : m < n)
      (coarse : MultigridHierarchy R g.coarseMatrix) : MultigridHierarchy R g.A

namespace MultigridHierarchy

variable {R : Type*} [CommRing R]

/-- One multigrid V-cycle. The coarsest system is solved exactly. At each finer level,
a recursive V-cycle initialized at zero supplies an approximate coarse correction
for the restricted residual. -/
noncomputable def vCycle : {n : ℕ} → {A : Matrix (Fin n) (Fin n) R} →
    MultigridHierarchy R A → (Fin n → R) → (Fin n → R) → (Fin n → R)
  | _, _, .base A _, f, _ => A⁻¹ *ᵥ f
  | _, _, .finer g _ coarse, f, u => g.stepWith (fun r ↦ vCycle coarse r 0) f u

/-- At the bottom of the hierarchy, applying the system matrix to the V-cycle result
recovers the right-hand side, independently of the initial iterate. -/
theorem base_mulVec_vCycle {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det)
    (f u : Fin n → R) : A *ᵥ (MultigridHierarchy.base A hA).vCycle f u = f := by
  rw [vCycle, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]

end MultigridHierarchy

/-- Linear interpolation on the one-dimensional mesh with `2 * (m + 1)` fine intervals
and `m + 1` coarse intervals. Fine index `i` denotes node `i + 1`, coarse index `j` denotes
fine node `2 * (j + 1)`. A coarse basis value is copied at that node and contributes half
at either adjacent midpoint. The zero boundary endpoints have no coarse columns. -/
noncomputable def linearProlongation1D (m : ℕ) : Matrix (Fin (2 * m + 1)) (Fin m) ℝ :=
  fun i j ↦ if i.val = 2 * j.val + 1 then 1
    else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 / 2 else 0

/-- Full weighting from the `2 * (m + 1)`-interval fine mesh to the `m + 1`-interval
coarse mesh, omitting the zero boundary endpoints. Coarse row `j` takes weights
`1/4, 1/2, 1/4` at fine indices `2 * j`, `2 * j + 1`, and `2 * j + 2`, respectively.
The restriction matrix is half the transpose of linear prolongation. -/
noncomputable def fullWeighting1D (m : ℕ) : Matrix (Fin m) (Fin (2 * m + 1)) ℝ :=
  (1 / 2 : ℝ) • (linearProlongation1D m)ᵀ

end Matrix
