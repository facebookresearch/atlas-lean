/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose

/-! # The unconditional Moore–Penrose product formula

In general the Moore–Penrose inverses of $A$ and $B$ cannot simply be reversed to invert $AB$.
First project $B$ onto the row space of $A$ and restrict $A$ by the column projection of $B$.
The Moore–Penrose inverses of these two corrected factors, in reverse order, always work.
-/

public section

namespace Matrix
namespace ProjectedProduct

variable {m n : Type*} [Fintype m] [Fintype n] {C : Matrix n m ℝ} {X : Matrix m n ℝ}

-- An orthogonal support for C on one side is a support for its inverse on the other side.
private lemma support_left (h : IsMoorePenroseInverse C X) {P : Matrix n n ℝ}
    (hp : P.IsSymm) (pc : P * C = C) : X * P = X := by
  have left : P * (C * X) = C * X := by rw [← Matrix.mul_assoc, pc]
  have right : C * X * P = C * X := by
    simpa only [transpose_mul P, hp.eq, h.2.2.1] using congrArg transpose left
  calc
    X * P = X * (C * X * P) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2.1]
    _ = X := by rw [right, ← Matrix.mul_assoc, h.2.1]

private lemma support_right (h : IsMoorePenroseInverse C X) {Q : Matrix m m ℝ}
    (hq : Q.IsSymm) (cq : C * Q = C) : Q * X = X := by
  have right : (X * C) * Q = X * C := by rw [Matrix.mul_assoc, cq]
  have left : Q * (X * C) = X * C := by
    simpa only [transpose_mul (X * C), hq.eq, h.2.2.2] using congrArg transpose right
  calc
    Q * X = (Q * (X * C)) * X := by rw [Matrix.mul_assoc, h.2.1]
    _ = X := by rw [left, h.2.1]

end ProjectedProduct

/-- **The Moore–Penrose inverse of a product via projected factors.**
For any compatible real rectangular matrices $A,B$, the Moore–Penrose inverse of $AB$ is
$(A^\dagger A B)^\dagger (A B B^\dagger)^\dagger$. There is no requirement that the ordinary
reverse-order law hold, or that either matrix have full rank.

Source: M. P. Karpowicz and G. Strang, *Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions*, arXiv:2602.00386v1, §3, Theorem 2, equation (5), p. 6
(https://arxiv.org/pdf/2602.00386v1). -/
theorem moorePenrose_mul_eq_projected_reverse {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).moorePenrose = (A.moorePenrose * A * B).moorePenrose *
      (A * B * B.moorePenrose).moorePenrose := by
  let U := A.moorePenrose
  let V := B.moorePenrose
  let P := U * A
  let Q := B * V
  let C := P * B
  let D := A * Q
  let X := C.moorePenrose
  let Y := D.moorePenrose
  have a := isMoorePenroseInverse_moorePenrose A
  have b := isMoorePenroseInverse_moorePenrose B
  have c := isMoorePenroseInverse_moorePenrose C
  have d := isMoorePenroseInverse_moorePenrose D
  have ap : A * P = A := by change A * (U * A) = A; rw [← Matrix.mul_assoc, a.1]
  have qb : Q * B = B := b.1
  have pc : P * C = C := by
    change (U * A) * (P * B) = U * A * B
    rw [Matrix.mul_assoc U A, ← Matrix.mul_assoc A P, ap, Matrix.mul_assoc]
  have dq : D * Q = D := by
    change A * Q * (B * V) = A * Q; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q B, qb]
  have xp : X * P = X := ProjectedProduct.support_left c a.2.2.2 pc
  have qy : Q * Y = Y := ProjectedProduct.support_right d b.2.2.1 dq
  have cv : C * V = P * Q := Matrix.mul_assoc P B V
  have ud : U * D = P * Q := (Matrix.mul_assoc U A Q).symm
  have cxq : C * X * Q = P * Q := by
    calc
      C * X * Q = C * (X * P) * Q := by rw [xp]
      _ = C * X * C * V := by simp only [C, Q, Matrix.mul_assoc]
      _ = P * Q := by rw [c.1, cv]
  have pyd : P * (Y * D) = P * Q := by
    calc
      P * (Y * D) = P * (Q * Y) * D := by rw [qy, Matrix.mul_assoc P Y D]
      _ = U * (D * Y * D) := by simp only [P, D, Matrix.mul_assoc]
      _ = P * Q := by rw [d.1, ud]
  have ac : A * C = A * B := by change A * (P * B) = A * B; rw [← Matrix.mul_assoc, ap]
  have db : D * B = A * B := by change A * Q * B = A * B; rw [Matrix.mul_assoc, qb]
  have left : (A * B) * (X * Y) = D * Y := by
    calc
      _ = A * ((C * X * Q) * Y) := by rw [← ac]; simp only [Matrix.mul_assoc, qy]
      _ = D * Y := by rw [cxq, ← Matrix.mul_assoc, ← Matrix.mul_assoc A P Q, ap]
  have right : (X * Y) * (A * B) = X * C := by
    calc
      _ = X * (P * (Y * D)) * B := by
        rw [← db, ← Matrix.mul_assoc X P, xp]; simp only [Matrix.mul_assoc]
      _ = X * C := by rw [pyd, Matrix.mul_assoc, Matrix.mul_assoc P Q, qb]
  rw [Matrix.mul_assoc A B V]
  symm; apply IsMoorePenroseInverse.eq_moorePenrose
  change IsMoorePenroseInverse (A * B) (X * Y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [left, ← db, ← Matrix.mul_assoc, d.1]
  · rw [right, ← Matrix.mul_assoc, c.2.1]
  · rw [left]; exact d.2.2.1
  · rw [right]; exact c.2.2.2

end Matrix
