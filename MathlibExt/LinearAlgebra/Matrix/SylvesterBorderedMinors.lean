/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.BorderedDeterminant
public import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Monic

/-! # Sylvester's identity for bordered minors

The determinants are taken with the new row and column appended last. The common block need
not be invertible: adding an indeterminate to its diagonal permits cancellation over a
polynomial ring before evaluation at zero.
-/

public section
namespace Matrix
open Finset
open scoped Polynomial

variable {R : Type*} [CommRing R] {n : ℕ} {ι κ : Type*}

/-- **Matrix of singly bordered minors.** For a block matrix with rows $(A,U)$ and $(V,D)$,
entry $(i,j)$ is the determinant of the matrix obtained from $A$ by appending column $j$ of
$U$, row $i$ of $V$, and the corner entry $D_{ij}$.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electronic Journal of Combinatorics 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), read in
[arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1), §3, (3.17), p. 8. -/
@[expose] def borderedMinorMatrix (A : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) κ R)
    (V : Matrix ι (Fin n) R) (D : Matrix ι κ R) : Matrix ι κ R := of fun i j ↦
  (of fun x y : Fin (n + 1) ↦ Fin.lastCases (Fin.lastCases (D i j) (V i) y)
    (fun k ↦ Fin.lastCases (U k j) (A k) y) x).det

private lemma bordered_eq_adjugate (A : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) κ R)
    (V : Matrix ι (Fin n) R) (D : Matrix ι κ R) :
    borderedMinorMatrix A U V D = A.det • D - V * (A.adjugate * U) := by
  ext i j
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := of fun x y ↦
    Fin.lastCases (Fin.lastCases (D i j) (V i) y) (fun k ↦ Fin.lastCases (U k j) (A k) y) x
  have sub : M.submatrix Fin.castSucc Fin.castSucc = A := by ext; simp [M, submatrix_apply]
  have e := det_eq_corner_mul_det_sub_sum_adjugate M
  dsimp only at e; rw [sub] at e; change M.det = _; rw [e]
  simp only [M, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  change _ = A.det * D i j - ∑ k, V i k * ∑ l, A.adjugate k l * U l j
  simp only [mul_sum, mul_assoc, mul_comm (D i j)]

private lemma regular_identity [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) ι R) (V : Matrix ι (Fin n) R)
    (D : Matrix ι ι R) (reg : IsLeftRegular A.det) :
    (borderedMinorMatrix A U V D).det =
      A.det ^ (Fintype.card ι - 1) * (fromBlocks A U V D).det := by
  let d := A.det; let E := borderedMinorMatrix A U V D
  have cross : A * (-(A.adjugate * U)) + U * (d • (1 : Matrix ι ι R)) = 0 := by
    simp [d, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.mul_smul]
  have tri : fromBlocks A U V D * fromBlocks 1 (-(A.adjugate * U)) 0 (d • 1) =
      fromBlocks A 0 V E := by
    rw [fromBlocks_multiply, cross]
    simp [E, bordered_eq_adjugate, d, sub_eq_add_neg, add_comm]
  have dets := congrArg det tri
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_one, det_one,
    mul_one, one_mul] at dets
  have pos := Fintype.card_pos (α := ι)
  apply reg
  calc
    _ = (fromBlocks A U V D).det * d ^ (Fintype.card ι) := dets.symm
    _ = _ := by
      have power : d ^ (Fintype.card ι) = d ^ (Fintype.card ι - 1) * d := by
        rw [← pow_succ, Nat.sub_add_cancel pos]
      rw [power]; dsimp [d]; ring

private lemma map_bordered {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) κ R) (V : Matrix ι (Fin n) R)
    (D : Matrix ι κ R) : (borderedMinorMatrix A U V D).map f =
      borderedMinorMatrix (A.map f) (U.map f) (V.map f) (D.map f) := by
  ext i j; simp only [borderedMinorMatrix, map_apply, of_apply, f.map_det]; congr 1
  ext a b; refine Fin.lastCases ?_ (fun r ↦ ?_) a <;> refine Fin.lastCases ?_ (fun s ↦ ?_) b <;>
    simp [RingHom.mapMatrix_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- **Sylvester's bordered-minor determinant identity.** For a block matrix $M$ with diagonal
blocks $A$ and $D$ of sizes $n$ and $m\ge1$, let $E_{ij}$ be the determinant obtained by
bordering $A$ by row $i$ and column $j$ of the complementary blocks, with corner $D_{ij}$.
Then $\det E=(\det A)^{m-1}\det M$ over any commutative ring, without assuming $\det A$ is
invertible or regular. The common block may be empty.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electronic Journal of Combinatorics 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), read in
[arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1), §3, (3.17), p. 8.
Knuth's (3.17) gives the bordered-minor identity and attributes it to Sylvester (1851).
The formulation over arbitrary commutative rings, with no regularity assumption on $\det A$,
is proved here. Sylvester's original was not read separately. -/
theorem det_borderedMinorMatrix [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) ι R) (V : Matrix ι (Fin n) R)
    (D : Matrix ι ι R) : (borderedMinorMatrix A U V D).det =
      A.det ^ (Fintype.card ι - 1) * (fromBlocks A U V D).det := by
  let A' := (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) + A.map Polynomial.C
  let e := Polynomial.evalRingHom (0 : R)
  have pa : A'.map e = A := by ext i j; simp [A',e, Matrix.smul_apply]
  have monic : A'.det.Monic := Polynomial.leadingCoeff_det_X_one_add_C A
  have h := congrArg e (regular_identity A' (U.map Polynomial.C) (V.map Polynomial.C)
    (D.map Polynomial.C) monic.isRegular.left)
  simp only [map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, map_bordered,
    fromBlocks_map, pa] at h
  simpa [Matrix.map_map, Function.comp_def, e] using h

end Matrix
