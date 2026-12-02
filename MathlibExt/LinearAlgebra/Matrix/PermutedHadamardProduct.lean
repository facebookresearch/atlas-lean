/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Square matrix multiplication by permuted Hadamard products

Two shears of `d × d` matrices align the inner indices of the factors. Cyclic shifts
then select the `d` terms of every dot product in parallel. The decomposition holds
over any semiring: the factor from the first matrix stays on the left.

Source: X. Jiang, M. Kim, K. Lauter and Y. Song, *Secure Outsourced Matrix Computation
and Application to Neural Networks*, CCS 2018, §3.1, Eq. (2),
[doi:10.1145/3243734.3243837](https://doi.org/10.1145/3243734.3243837).
-/

@[expose] public section

namespace Matrix.PermutedHadamardProduct

variable {d : ℕ} [NeZero d] {R : Type*} [Semiring R]

/-- For positive `d`, the source of output position `(i,j)` under the row shear is `(i,i+j)`.
Both indices are taken modulo `d`. -/
def sigmaIndex : Equiv.Perm (Fin d × Fin d) := (Equiv.refl _).prodShear Equiv.addLeft

/-- For positive `d`, the column shear reads `(i+j,j)` at `(i,j)`, modulo `d`. -/
def tauIndex : Equiv.Perm (Fin d × Fin d) :=
  (Equiv.prodComm _ _).trans (((Equiv.refl _).prodShear Equiv.addRight).trans (Equiv.prodComm _ _))

/-- For positive `d`, shift the column read at each position by `k` modulo `d`. -/
def phiIndex (k : Fin d) : Equiv.Perm (Fin d × Fin d) :=
  (Equiv.refl _).prodCongr (Equiv.addRight k)

/-- For positive `d`, shift the row read at each position by `k` modulo `d`. -/
def psiIndex (k : Fin d) : Equiv.Perm (Fin d × Fin d) :=
  (Equiv.addRight k).prodCongr (Equiv.refl _)

/-- Pulling a square matrix over a semiring back along a permutation of its positions is a
linear equivalence. Its inverse reads along the inverse permutation. -/
def permuteMatrix (p : Equiv.Perm (Fin d × Fin d)) :
    Matrix (Fin d) (Fin d) R ≃ₗ[R] Matrix (Fin d) (Fin d) R where
  toFun A := Matrix.of fun i j => A (p (i, j)).1 (p (i, j)).2
  invFun A := Matrix.of fun i j => A (p.symm (i, j)).1 (p.symm (i, j)).2
  left_inv A := by ext i j; simp
  right_inv A := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On `d × d` matrices over a semiring, `d > 0`, the linear bijection `σ` reads `A i (i+j)`. -/
def sigmaPerm := permuteMatrix (R := R) (sigmaIndex (d := d))

/-- On `d × d` matrices over a semiring, `d > 0`, the linear bijection `τ` reads `A (i+j) j`. -/
def tauPerm := permuteMatrix (R := R) (tauIndex (d := d))

/-- On `d × d` matrices over a semiring, `d > 0`, `φ` is the linear bijection reading `A i (j+1)`.
-/
def phiShift := permuteMatrix (R := R) (phiIndex (1 : Fin d))

/-- On `d × d` matrices over a semiring, `d > 0`, `ψ` is the linear bijection reading `A (i+1) j`.
-/
def psiShift := permuteMatrix (R := R) (psiIndex (1 : Fin d))

open scoped Fin.NatCast

local notation "Sq" => Matrix (Fin d) (Fin d) R

/-- For `d > 0` and a matrix over a semiring, `σ` adds the row index to the column. -/
@[simp] theorem sigmaPerm_apply (A : Sq) (i j : Fin d) : sigmaPerm A i j = A i (i + j) := rfl

/-- For `d > 0` and a matrix over a semiring, `τ` adds the column index to the row. -/
@[simp] theorem tauPerm_apply (A : Sq) (i j : Fin d) : tauPerm A i j = A (i + j) j := rfl

/-- For `d > 0` and a matrix over a semiring, `φ` reads the next column cyclically. -/
@[simp] theorem phiShift_apply (A : Sq) (i j : Fin d) : phiShift A i j = A i (j + 1) := rfl

/-- For `d > 0` and a matrix over a semiring, `ψ` reads the next row cyclically. -/
@[simp] theorem psiShift_apply (A : Sq) (i j : Fin d) : psiShift A i j = A (i + 1) j := rfl

/-- For positive `d`, iterating `φ` on a matrix over a semiring reads `k` columns ahead. -/
@[simp] theorem phiShift_iterate_apply (k : ℕ) (A : Sq) (i j : Fin d) :
    (phiShift^[k] A) i j = A i (j + (k : Fin d)) := by
  induction k generalizing A with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply, ih, add_assoc]

/-- For positive `d`, iterating `ψ` on a matrix over a semiring reads `k` rows ahead. -/
@[simp] theorem psiShift_iterate_apply (k : ℕ) (A : Sq) (i j : Fin d) :
    (psiShift^[k] A) i j = A (i + (k : Fin d)) j := by
  induction k generalizing A with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply, ih, add_assoc]

/-- On `d × d` matrices over a semiring with `d > 0`, `d` column shifts give the identity. -/
theorem phiShift_period : (phiShift (R := R) (d := d))^[d] = id := by
  funext A i j
  simp

/-- On `d × d` matrices over a semiring with `d > 0`, `d` row shifts give the identity. -/
theorem psiShift_period : (psiShift (R := R) (d := d))^[d] = id := by
  funext A i j
  simp

/-- For positive `d`, the `k`-fold column shift on matrices over a semiring pulls back by the
position permutation adding `k` to the column. -/
theorem phiShift_iterate_eq_permuteMatrix (k : ℕ) (A : Sq) :
    phiShift^[k] A = permuteMatrix (phiIndex (k : Fin d)) A := by
  ext i j
  exact phiShift_iterate_apply k A i j

/-- For positive `d`, the `k`-fold row shift on matrices over a semiring pulls back by the
position permutation adding `k` to the row. -/
theorem psiShift_iterate_eq_permuteMatrix (k : ℕ) (A : Sq) :
    psiShift^[k] A = permuteMatrix (psiIndex (k : Fin d)) A := by
  ext i j
  exact psiShift_iterate_apply k A i j

/-- Entry `(i,j)` of the `k`-th shifted Hadamard product is
`A i (i + j + k) * B (i + j + k) j`, with indices taken modulo `d`. -/
theorem summand_apply (k : ℕ) (A B : Sq) (i j : Fin d) :
    ((phiShift^[k] (sigmaPerm A)).hadamard (psiShift^[k] (tauPerm B))) i j =
      A i (i + j + (k : Fin d)) * B (i + j + (k : Fin d)) j := by
  simp [Matrix.hadamard_apply, add_assoc, add_comm, add_left_comm]

/-- For positive `d` and square matrices over a semiring,
`A * B = ∑ k : Fin d, (φ^[k] (σ A)) ⊙ (ψ^[k] (τ B))`, where `⊙` is entrywise multiplication.
The shears are `(σ A) i j = A i (i + j)` and `(τ B) i j = B (i + j) j`; the shifts are
`(φ A) i j = A i (j + 1)` and `(ψ B) i j = B (i + 1) j`. All indices are taken modulo `d`.
This is Eq. (2) of Jiang–Kim–Lauter–Song. -/
theorem mul_eq_sum_hadamard (A B : Sq) : A * B = ∑ k : Fin d,
    (phiShift^[k.val] (sigmaPerm A)).hadamard (psiShift^[k.val] (tauPerm B)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, summand_apply, Fin.cast_val_eq_self]
  exact (Equiv.sum_comp (Equiv.addLeft (i + j)) (fun m => A i m * B m j)).symm

/-- For positive `d` over a commutative semiring, the `k`-th shifted Hadamard product is linear
in each input separately. Applying this bilinear map computes that very summand. -/
def summandBilinear {S : Type*} [CommSemiring S] (k : ℕ) :
    Matrix (Fin d) (Fin d) S →ₗ[S] Matrix (Fin d) (Fin d) S →ₗ[S] Matrix (Fin d) (Fin d) S where
  toFun A :=
    { toFun := fun B => (phiShift^[k] (sigmaPerm A)).hadamard (psiShift^[k] (tauPerm B))
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

end Matrix.PermutedHadamardProduct
