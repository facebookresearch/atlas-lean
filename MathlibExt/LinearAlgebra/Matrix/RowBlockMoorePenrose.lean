/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# When the Moore–Penrose inverse splits across row blocks

For a vertical stack of real matrices, the concatenation of the two block inverses is the
inverse precisely when the blocks have orthogonal row spaces. It suffices to test the inner
inverse equation for this particular candidate. Projecting the second block away from the
row space of the first gives a new stack for which the splitting always holds.
-/

open Matrix

namespace Matrix.RowBlock

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
private abbrev stack (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) := Matrix.fromRows A B
private noncomputable def split (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) :=
  Matrix.fromCols A.moorePenrose B.moorePenrose
private noncomputable def rem [DecidableEq ν] (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) :=
  B * (1 - A.moorePenrose * A)

/- If the split pseudoinverses form an inner inverse of the stack, every row of `A`
is orthogonal to every row of `B`. -/
private theorem cross_zero_of_inner {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {A : Matrix ι ν ℝ} {B : Matrix κ ν ℝ}
    (h : stack A B * split A B * stack A B = stack A B) : A * Bᵀ = 0 := by
  rw [Matrix.mul_assoc] at h
  simp only [stack, split, fromCols_mul_fromRows, fromRows_mul] at h
  have htop := (fromRows_inj h).1
  rw [Matrix.mul_add, ← Matrix.mul_assoc A, (isMoorePenroseInverse_moorePenrose A).1] at htop
  have hzero : A * (B.moorePenrose * B) = 0 := add_eq_left.mp htop
  have hB := isMoorePenroseInverse_moorePenrose B
  have hfix : (B.moorePenrose * B) * Bᵀ = Bᵀ := by
    rw [← hB.2.2.2, ← Matrix.transpose_mul, ← Matrix.mul_assoc, hB.1]
  calc
    A * Bᵀ = A * ((B.moorePenrose * B) * Bᵀ) := congrArg (A * ·) hfix.symm
    _ = 0 := by rw [← Matrix.mul_assoc, hzero, Matrix.zero_mul]

/- If the rows of `A` are orthogonal to the rows of `B`, the Moore–Penrose inverse of
their vertical stack is the horizontal concatenation of their Moore–Penrose inverses. -/
private theorem split_of_cross_zero {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) (h : A * Bᵀ = 0) :
    (stack A B).moorePenrose = split A B := by
  have hA := isMoorePenroseInverse_moorePenrose A
  have hB := isMoorePenroseInverse_moorePenrose B
  have ht : B * Aᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose h
  have pA : Aᵀ * A.moorePenroseᵀ = A.moorePenrose * A := by
    simpa only [transpose_mul] using hA.2.2.2
  have pB : Bᵀ * B.moorePenroseᵀ = B.moorePenrose * B := by
    simpa only [transpose_mul] using hB.2.2.2
  have hAB : A * B.moorePenrose = 0 := calc
    _ = A * ((B.moorePenrose * B) * B.moorePenrose) := by rw [hB.2.1]
    _ = 0 := by
      rw [← pB]
      simp only [← Matrix.mul_assoc, h, Matrix.zero_mul]
  have hBA : B * A.moorePenrose = 0 := calc
    _ = B * ((A.moorePenrose * A) * A.moorePenrose) := by rw [hA.2.1]
    _ = 0 := by
      rw [← pA]
      simp only [← Matrix.mul_assoc, ht, Matrix.zero_mul]
  have hdiag : stack A B * split A B =
      fromBlocks (A * A.moorePenrose) 0 0 (B * B.moorePenrose) := by
    rw [stack, split, fromRows_mul_fromCols, hAB, hBA]
  symm
  apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiag, stack, fromBlocks_mul_fromRows]
    simp only [hA.1, hB.1, Matrix.zero_mul, add_zero, zero_add]
  · rw [Matrix.mul_assoc, hdiag, split, fromCols_mul_fromBlocks]
    simp only [← Matrix.mul_assoc, hA.2.1, hB.2.1, Matrix.mul_zero, add_zero, zero_add]
  · rw [hdiag, fromBlocks_transpose, hA.2.2.1, hB.2.2.1, transpose_zero, transpose_zero]
  · rw [split, stack, fromCols_mul_fromRows, transpose_add, hA.2.2.2, hB.2.2.2]

omit [Fintype κ] in
private theorem residual_cross [DecidableEq ν] (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) :
    A * (rem A B)ᵀ = 0 := by
  have h := Matrix.isMoorePenroseInverse_moorePenrose A
  have hab : A * (1 - A.moorePenrose * A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.1, sub_self]
  rw [rem, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, h.2.2.2,
    ← Matrix.mul_assoc, hab, Matrix.zero_mul]

omit [Fintype ι] in
private theorem cross_iff_range (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) :
    A * Bᵀ = 0 ↔ LinearMap.range Bᵀ.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul]
  constructor
  · rintro he
    rw [he, Matrix.mulVecLin_zero]
  · intro he
    classical
    apply Matrix.toLin'.injective
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_zero] using he

/-- **When the Moore–Penrose inverse of a vertical stack splits into block inverses.**

Stack $A$ above $B$ to form $R$ and write $S=[A^\dagger\;B^\dagger]$. Then $R^\dagger=S$
if and only if $RSR=R$, which holds if and only if $AB^T=0$. This last condition says the
row spaces are orthogonal: the image of $B^T$ is contained in the kernel of $A$. No rank
or nonzero assumption is needed on either block.

Source: P. Howlett and A. Torokhti, *Optimal approximation of a large matrix by a sum of
projected linear mappings on prescribed subspaces*, Electronic Journal of Linear Algebra 40
(2024), 585–605, [DOI](https://doi.org/10.13001/ela.2024.8645),
read in [arXiv:2412.10614v1, §4.1, Theorem 1, p. 6](https://arxiv.org/pdf/2412.10614v1#page=6).
They state the complex criterion with a range inclusion and attribute it to J. K. Baksalary
and O. M. Baksalary [2]. Their statement is over $\mathbb C$; this is its real case.
The equivalent $AB^T=0$ formulation is proved here. -/
public theorem split_iff (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) :
    let R := fromRows A B
    let S := fromCols A.moorePenrose B.moorePenrose
    (R.moorePenrose = S ↔ R * S * R = R) ∧
      (R * S * R = R ↔ A * Bᵀ = 0) ∧
      (A * Bᵀ = 0 ↔ LinearMap.range Bᵀ.mulVecLin ≤ LinearMap.ker A.mulVecLin) := by
  let R := stack A B
  let S := split A B
  have inner (h : R.moorePenrose = S) : R * S * R = R := by
    rw [← h]
    exact (isMoorePenroseInverse_moorePenrose R).1
  refine ⟨⟨inner, fun h ↦ split_of_cross_zero A B (cross_zero_of_inner h)⟩,
    ⟨cross_zero_of_inner, fun h ↦ inner (split_of_cross_zero A B h)⟩, cross_iff_range A B⟩

/-- **Orthogonalizing the second row block makes the inverse split.**

Replacing $B$ by $B'=B(I-A^\dagger A)=B-(BA^\dagger)A$ removes its component in the row
space of $A$. The pseudoinverse of the resulting vertical stack is $[A^\dagger\;(B')^\dagger]$.
It uses the inverse of the modified block, not the old $B^\dagger$.

Source: P. Howlett and A. Torokhti, *Optimal approximation of a large matrix by a sum of
projected linear mappings on prescribed subspaces*, Electronic Journal of Linear Algebra 40
(2024), 585–605, [DOI](https://doi.org/10.13001/ela.2024.8645),
read in [arXiv:2412.10614v1](https://arxiv.org/pdf/2412.10614v1#page=6), §4.1, the block
elimination immediately following Theorem 1, pp. 6–7. Their statement is over $\mathbb C$;
this is its real case. -/
public theorem orthogonalized_split [DecidableEq ν] (A : Matrix ι ν ℝ) (B : Matrix κ ν ℝ) :
    let B' := B * (1 - A.moorePenrose * A)
    B' = B - (B * A.moorePenrose) * A ∧ A * B'ᵀ = 0 ∧
      (fromRows A B').moorePenrose = fromCols A.moorePenrose B'.moorePenrose := by
  have h := residual_cross A B
  refine ⟨?_, h, split_of_cross_zero A (rem A B) h⟩
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

end Matrix.RowBlock
