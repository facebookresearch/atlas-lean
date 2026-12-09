/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Translation-invariant matrix product operators with open boundaries

A finite spin chain uses the same four-index tensor at each site. Adjacent sites share a bond
index, and independent left and right boundary vectors close the chain. The contraction is a
complex matrix on words in the local computational basis. Positivity uses the usual matrix
positive-semidefinite predicate; it is not required by the construction. Rational tensors and
boundaries, as used in threshold problems, can be cast entrywise to complex numbers.

## References

M. Kliesch, D. Gross and J. Eisert, *Matrix-Product Operators and States: NP-Hardness and
Undecidability*, Physical Review Letters 113(16), 160503 (2014),
https://doi.org/10.1103/PhysRevLett.113.160503. See Definition 1 and Problems 2 and 3 in
arXiv:1404.4466v2.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace MathlibExt.QuantumInformation.Finite

variable {d D n : ℕ}

/-- **Translation-invariant matrix product operator with open boundaries.** On a chain of
length `n + 1`, a single tensor `M` assigns a `D × D` bond matrix to each pair of physical
indices in `Fin d`. The output is a complex matrix in the product basis, indexed by a row word
`a` and a column word `b`. Each entry sums over assignments `j : Fin (n + 2) → Fin D`.
At site `k`, use the entry of `M (a k) (b k)` at bond labels `j k.castSucc` and `j k.succ`.
Multiply the site entries by `L (j 0)` on the left and `R (j (Fin.last (n + 1)))` on the right,
without conjugating either boundary vector.
If `D = 0` the sum is empty, and if `d = 0` there are no basis words. No normalization or
positivity is imposed.

Source: Kliesch, Gross and Eisert, arXiv:1404.4466v2, Definition 1. -/
noncomputable def openBoundaryMPO (n : ℕ) (L : Fin D → ℂ)
    (M : Fin d → Fin d → Matrix (Fin D) (Fin D) ℂ) (R : Fin D → ℂ) :
    Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ :=
  Matrix.of fun a b ↦ ∑ j : Fin (n + 2) → Fin D,
    L (j 0) * (∏ k : Fin (n + 1), M (a k) (b k) (j k.castSucc) (j k.succ)) *
      R (j (Fin.last (n + 1)))

/-- **Entry of an open-boundary matrix product operator.** At row word `a` and column word `b`
of length `n + 1`, the entry sums the product of site entries and the two boundary coefficients
over all assignments of the `n + 2` bond labels. -/
theorem openBoundaryMPO_apply (n : ℕ) (L : Fin D → ℂ)
    (M : Fin d → Fin d → Matrix (Fin D) (Fin D) ℂ) (R : Fin D → ℂ)
    (a b : Fin (n + 1) → Fin d) :
    openBoundaryMPO n L M R a b = ∑ j : Fin (n + 2) → Fin D,
      L (j 0) * (∏ k : Fin (n + 1), M (a k) (b k) (j k.castSucc) (j k.succ)) *
        R (j (Fin.last (n + 1))) := rfl

private theorem mulVec_list_prod_apply (A : Fin n → Matrix (Fin D) (Fin D) ℂ) (R : Fin D → ℂ)
    (i : Fin D) :
    ((List.ofFn A).prod *ᵥ R) i = ∑ j : Fin n → Fin D,
      (∏ k : Fin n, A k (Fin.cons (α := fun _ ↦ Fin D) i j k.castSucc) (j k)) *
        R (Fin.cons (α := fun _ ↦ Fin D) i j (Fin.last n)) := by
  induction n generalizing i with
  | zero => simp [Matrix.one_mulVec]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    change ∑ x, A 0 i x * (((List.ofFn (fun k ↦ A k.succ)).prod *ᵥ R) x) = _
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin D)) _ _ ?_
    rintro ⟨x, j⟩
    simp [Fin.prod_univ_succ, Fin.castSucc_succ, mul_assoc]

/-- **Entries via an ordered bond-matrix product.** For row and column words `a` and `b`,
contract the product of the slices `M (a k) (b k)`, in increasing site order, against `L` on the
left and `R` on the right. The dot product with `L` is bilinear, not conjugate-linear. -/
theorem openBoundaryMPO_apply_eq_dotProduct (L : Fin D → ℂ)
    (M : Fin d → Fin d → Matrix (Fin D) (Fin D) ℂ)
    (R : Fin D → ℂ) (a b : Fin (n + 1) → Fin d) :
    openBoundaryMPO n L M R a b = L ⬝ᵥ ((List.ofFn fun k ↦ M (a k) (b k)).prod *ᵥ R) := by
  simp only [openBoundaryMPO_apply, dotProduct, mulVec_list_prod_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin D)).symm _ _ ?_
  intro j
  simp only [Fin.consEquiv_symm_apply, Fin.cons_self_tail, Fin.tail, mul_assoc]

/-- **Diagonal local matrices give a diagonal open-boundary MPO.** If `M a b` vanishes for
`a ≠ b`, the physical matrix is diagonal. Its entry at a basis word `w` is the ordered product
of the bond matrices `M (w k) (w k)`, contracted with the two boundary vectors without
conjugation. -/
theorem openBoundaryMPO_eq_diagonal (L : Fin D → ℂ)
    (M : Fin d → Fin d → Matrix (Fin D) (Fin D) ℂ) (R : Fin D → ℂ)
    (hM : ∀ a b, a ≠ b → M a b = 0) :
    openBoundaryMPO n L M R =
      Matrix.diagonal (fun w ↦ L ⬝ᵥ ((List.ofFn fun k ↦ M (w k) (w k)).prod *ᵥ R)) := by
  ext a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq, openBoundaryMPO_apply_eq_dotProduct]
  · rw [Matrix.diagonal_apply_ne _ hab]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra! h
      exact hab (funext h)
    rw [openBoundaryMPO_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero : M (a k) (b k) (j k.castSucc) (j k.succ) = 0 := by
      rw [hM _ _ hk, Matrix.zero_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero, mul_zero, zero_mul]

end MathlibExt.QuantumInformation.Finite
