/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Origin tags for paired endpoint observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents one-step walks by transition matrices.
The two-view origin-tag experiment and its identification criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OriginTaggedEndpointPencil
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Two endpoint readings with origin-specific weights.** The columns of the left
matrix and the rows of the right matrix describe the respective endpoints from each
initial site. Conditional independence gives their product with the diagonal of the
origin weights inserted between them. A common normalization of the initial weights
is not built into this unnormalized table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes transitions by a matrix. The tagged
joint endpoint experiment is defined here. -/
def tagged (A B : Matrix I I ℝ) (w : I → ℝ) := A*diagonal w*B

/-- **Distinct origin tags identify both endpoint channels.** All four candidate
channel matrices are invertible on the same finite site set, and every column of each
left channel sums to one. Agreement on the unweighted table and on one table with
known pairwise distinct origin weights forces equality of both factors. No symmetry,
positivity or distinct-eigenvalue assumption on a channel itself is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses matrix multiplication for walk evolution.
The identification from the unweighted and tagged endpoint tables is proved here. -/
theorem identify (A B P Q : (Matrix I I ℝ)ˣ) (w : I → ℝ) (sep : Function.Injective w)
    (normA : ∀ j, (∑ i, (A : Matrix I I ℝ) i j) = 1)
    (normP : ∀ j, (∑ i, (P : Matrix I I ℝ) i j) = 1) :
    ((A : Matrix I I ℝ)*B=P*Q ∧ tagged A B w=tagged P Q w) ↔ A=P ∧ B=Q := by
  constructor
  · rintro ⟨raw,marked⟩; let X : Matrix I I ℝ := ↑(A⁻¹*P)
    have left : (A : Matrix I I ℝ)*X=P := by simp [X,← mul_assoc]
    have right : (B : Matrix I I ℝ)=X*Q := by
      calc
        (B : Matrix I I ℝ)=↑(A⁻¹)*((A : Matrix I I ℝ)*B) := by simp [← mul_assoc]
        _=_ := by rw [raw]; simp [X,mul_assoc]
    have comm : diagonal w*X=X*diagonal w := by
      dsimp only [tagged] at marked; rw [right,← left] at marked
      have h : (A : Matrix I I ℝ)*(diagonal w*X)*Q=(A : Matrix I I ℝ)*(X*diagonal w)*Q := by
        simpa only [mul_assoc] using marked
      have v := congrArg (fun Z : Matrix I I ℝ ↦ Z*(↑Q⁻¹ : Matrix I I ℝ)) h
      simp only [mul_assoc,Units.mul_inv,mul_one] at v
      have z := congrArg (fun Z : Matrix I I ℝ ↦ (↑A⁻¹ : Matrix I I ℝ)*Z) v
      simpa only [← mul_assoc,Units.inv_mul,one_mul] using z
    have off i j (ne : i≠j) : X i j=0 := by
      have h := congrFun (congrFun comm i) j; rw [diagonal_mul,mul_diagonal] at h
      apply mul_left_cancel₀ (sub_ne_zero.mpr (fun e ↦ ne (sep e))); linear_combination h
    have diag : X=diagonal (fun i ↦ X i i) := by
      ext i j; by_cases h : i=j
      · subst j; simp
      · rw [off i j h,diagonal_apply_ne _ h]
    have cols j : X j j=1 := by
      have e := normP j; rw [← left] at e
      have f i : ((A : Matrix I I ℝ)*X) i j=(A : Matrix I I ℝ) i j*X j j := by
        conv_lhs => rw [diag,mul_diagonal]
      simpa only [f,← sum_mul,normA,one_mul] using e
    have ident : X=1 := by simpa only [cols,diagonal_one] using diag
    rw [ident,mul_one] at left; rw [ident,one_mul] at right
    exact ⟨Units.ext left,Units.ext right⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability.OriginTaggedEndpointPencil
