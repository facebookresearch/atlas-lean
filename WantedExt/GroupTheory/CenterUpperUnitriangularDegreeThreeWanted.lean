/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The center of the upper unitriangular group in degree three

Over a field `k`, the `3 × 3` upper triangular matrices with `1`s on the diagonal
form a group `U`. Its center consists of the matrices `!![1, 0, z; 0, 1, 0; 0, 0, 1]`,
the quotient by the center is abelian, and `U` has nilpotency class two.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace MathlibExt.GroupTheory.CenterUpperUnitriangularDegreeThreeWanted

/-!
Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
v4.01 (2025), Chapter 6, Example 6.12(b), p. 93 (center and quotient stated without
a separate proof); the paragraph before Example 6.12 gives the class-two terminology.

`U` is `upperUnitriangular3 k`, the subgroup of `GL (Fin 3) k` of upper triangular
matrices with `1`s on the diagonal. "Quotient is abelian" is commutativity of
multiplication on the quotient type; "nilpotency class two" is
`Group.nilpotencyClass = 2` with `Group.IsNilpotent`.
-/

theorem upperUnitriangular3_one_mem (k : Type*) [Field k] :
    (1 : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular ∧
      ∀ i, (1 : Matrix (Fin 3) (Fin 3) k) i i = 1 := by
  exact ⟨Matrix.blockTriangular_one, fun i => by simp⟩

theorem upperUnitriangular3_mul_mem (k : Type*) [Field k]
    {a b : GL (Fin 3) k}
    (ha : (a : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular ∧
      ∀ i, (a : Matrix (Fin 3) (Fin 3) k) i i = 1)
    (hb : (b : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular ∧
      ∀ i, (b : Matrix (Fin 3) (Fin 3) k) i i = 1) :
    ((a * b : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular ∧
      ∀ i, ((a * b : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) i i = 1 := by
  obtain ⟨hAtri, hAdiag⟩ := ha
  obtain ⟨hBtri, hBdiag⟩ := hb
  have htri : ((a * b : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular := by
    have h := Matrix.BlockTriangular.mul hAtri hBtri
    simpa [Units.val_mul] using h
  refine ⟨htri, fun i => ?_⟩
  have hmul : ((a * b : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
      (a : Matrix (Fin 3) (Fin 3) k) * (b : Matrix (Fin 3) (Fin 3) k) := Units.val_mul a b
  rw [hmul, Matrix.mul_apply]
  calc
    _ = (a : Matrix (Fin 3) (Fin 3) k) i i * (b : Matrix (Fin 3) (Fin 3) k) i i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hji | hij
        · rw [hAtri (i := i) (j := j) hji, zero_mul]
        · rw [hBtri (i := j) (j := i) hij, mul_zero]
      · exact fun hi => (hi (Finset.mem_univ i)).elim
    _ = 1 := by rw [hAdiag i, hBdiag i, one_mul]

theorem upperUnitriangular3_inv_mem (k : Type*) [Field k] {a : GL (Fin 3) k}
    (ha : (a : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular ∧
      ∀ i, (a : Matrix (Fin 3) (Fin 3) k) i i = 1) :
    ((a⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular ∧
      ∀ i, ((a⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) i i = 1 := by
  obtain ⟨hMtri, hMdiag⟩ := ha
  set M : Matrix (Fin 3) (Fin 3) k := (a : Matrix (Fin 3) (Fin 3) k) with hMdef
  set N : Matrix (Fin 3) (Fin 3) k := ((a⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) with hNdef
  have hInv : Invertible M := (Units.isUnit a).invertible
  have hN_eq : N = M⁻¹ := by
    rw [hNdef, hMdef]
    exact Matrix.GeneralLinearGroup.coe_inv a
  have hMinv_tri : M⁻¹.BlockTriangular (id : Fin 3 → Fin 3) :=
    @Matrix.blockTriangular_inv_of_blockTriangular _ _ _ _ _ _ _ _ _ hInv hMtri
  have hN_tri : N.IsUpperTriangular := by
    rw [hN_eq]
    exact hMinv_tri
  have hMul : M * N = 1 := by
    have hAA : a * a⁻¹ = 1 := mul_inv_cancel a
    have hcoe := congrArg (fun g : GL (Fin 3) k => (g : Matrix (Fin 3) (Fin 3) k)) hAA
    rw [Units.val_mul, Units.val_one] at hcoe
    rw [← hMdef, ← hNdef] at hcoe
    exact hcoe
  refine ⟨hN_tri, fun i => ?_⟩
  have hdiag : (M * N) i i = (1 : Matrix (Fin 3) (Fin 3) k) i i := by rw [hMul]
  rw [Matrix.mul_apply] at hdiag
  have hsum : (∑ j, M i j * N j i) = M i i * N i i := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hji | hij
      · rw [hMtri (i := i) (j := j) hji, zero_mul]
      · rw [hN_tri (i := j) (j := i) hij, mul_zero]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  rw [hsum] at hdiag
  rw [hMdiag i, one_mul] at hdiag
  have h1 : (1 : Matrix (Fin 3) (Fin 3) k) i i = 1 := by simp
  rw [h1] at hdiag
  exact hdiag

def upperUnitriangular3 (k : Type*) [Field k] : Subgroup (GL (Fin 3) k) :=
  let U : Submonoid (GL (Fin 3) k) :=
    { carrier := { A | (A : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular ∧
        ∀ i, (A : Matrix (Fin 3) (Fin 3) k) i i = 1 }
      one_mem' := upperUnitriangular3_one_mem k
      mul_mem' := upperUnitriangular3_mul_mem k }
  { U with inv_mem' := upperUnitriangular3_inv_mem k }

/-- **The center of the upper unitriangular group in degree three.** Over a field `k`,
let `U` be the `3 × 3` upper triangular matrices with `1`s on the diagonal. Its center
consists exactly of the matrices `!![1, 0, z; 0, 1, 0; 0, 0, 1]` for `z ∈ k`; the
quotient of `U` by its center is abelian, and `U` has nilpotency class two.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
v4.01 (2025), Chapter 6, Example 6.12(b), p. 93. -/
public theorem_wanted center_upper_unitriangular_degree_three (k : Type*) [Field k] :
  (∀ A : upperUnitriangular3 k, A ∈ Subgroup.center (upperUnitriangular3 k) ↔
    ∃ z : k, (((A : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
      !![1, 0, z; 0, 1, 0; 0, 0, 1])) ∧
  (∀ a b : ((upperUnitriangular3 k) ⧸ Subgroup.center (upperUnitriangular3 k)), a * b = b * a) ∧
  (Group.IsNilpotent (upperUnitriangular3 k) ∧
    Group.nilpotencyClass (upperUnitriangular3 k) = 2)

end MathlibExt.GroupTheory.CenterUpperUnitriangularDegreeThreeWanted
