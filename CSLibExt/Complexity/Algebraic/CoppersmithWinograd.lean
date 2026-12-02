/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent

/-!
# The Coppersmith–Winograd tensor

For a field and a positive integer `q`, the tensor on three copies of the coordinate space
indexed by `Fin (q + 2)` has three diagonal blocks and three singleton blocks. Restricting the
coefficients to each block gives a matrix multiplication tensor after the indicated relabeling.

## References

* Don Coppersmith and Shmuel Winograd, *Matrix Multiplication via Arithmetic Progressions*,
  Journal of Symbolic Computation 9 (1990), 251–280, §7, equation (10), p. 262.
-/

public section

namespace Cslib.Complexity.Algebraic

open MatrixMultiplicationExponent
open scoped TensorProduct

private abbrev basis {F : Type*} [Field F] {d : ℕ} (i : Fin d) : Fin d → F :=
  Pi.single i 1

/-- **The Coppersmith–Winograd tensor.** Let $F$ be a field and $q$ a positive integer. Use
standard basis indices $0,1,\dots,q+1$ in each of the three copies of $F^{q+2}$. Then
$\mathrm{CW}_q$ is
$$\sum_{i=1}^q (x_0y_iz_i+x_iy_0z_i+x_iy_iz_0)+x_0y_0z_{q+1}+x_0y_{q+1}z_0+x_{q+1}y_0z_0,$$
where juxtaposition denotes a pure tensor. See Coppersmith and Winograd, §7, equation (10). -/
noncomputable def coppersmithWinogradTensor (F : Type*) [Field F] (q : ℕ) (_hq : 0 < q) :
    TrilinearTensor F (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)) :=
  (∑ i : Fin q,
    (((basis 0 ⊗ₜ[F] basis i.castSucc.succ) ⊗ₜ[F] basis i.castSucc.succ) +
    ((basis i.castSucc.succ ⊗ₜ[F] basis 0) ⊗ₜ[F] basis i.castSucc.succ) +
    ((basis i.castSucc.succ ⊗ₜ[F] basis i.castSucc.succ) ⊗ₜ[F] basis 0))) +
  ((basis 0 ⊗ₜ[F] basis 0) ⊗ₜ[F] basis (Fin.last (q + 1))) +
  ((basis 0 ⊗ₜ[F] basis (Fin.last (q + 1))) ⊗ₜ[F] basis 0) +
  ((basis (Fin.last (q + 1)) ⊗ₜ[F] basis 0) ⊗ₜ[F] basis 0)

private theorem sum_middle (F : Type*) [Field F] {q : ℕ} (b c : Fin (q + 2)) :
    (∑ i : Fin q, (basis i.castSucc.succ b : F) * basis i.castSucc.succ c) =
      if b = c ∧ 0 < b.val ∧ b.val ≤ q then 1 else 0 := by
  classical
  by_cases hb : 0 < b.val ∧ b.val ≤ q
  · let j : Fin q := ⟨b.val - 1, by omega⟩
    have hj : j.castSucc.succ = b := Fin.ext (by simp [j]; omega)
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_apply, hj, hb, eq_comm]
    · intro i _ hij
      have hi : i.castSucc.succ ≠ b := by
        rw [← hj]
        exact fun h ↦ hij (Fin.castSucc_injective _ (Fin.succ_injective _ h))
      simp [Pi.single_apply, Ne.symm hi]
    · simp
  · rw [ite_eq_right (fun h ↦ hb h.2)]
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.castSucc.succ ≠ b := by
      intro he
      apply hb
      rw [← he]
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp [Pi.single_apply, Ne.symm hi]

/-- **Coefficients of the Coppersmith–Winograd tensor.** For a field $F$ and a positive integer
$q$, each of the three middle blocks has coefficient $1$ at matching middle indices and $0$ at
distinct middle indices. The three singleton blocks have coefficient $1$. All remaining
coefficients are $0$. The six indicator terms below index disjoint blocks, using ranges
$\{0\}$, $\{1,\ldots,q\}$ and $\{q+1\}$. -/
theorem coppersmithWinogradTensor_coefficients (F : Type*) [Field F] {q : ℕ} (hq : 0 < q)
    (a b c : Fin (q + 2)) :
    trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) a b c =
      (if a = 0 ∧ b = c ∧ 0 < b.val ∧ b.val ≤ q then 1 else 0) +
      (if b = 0 ∧ a = c ∧ 0 < a.val ∧ a.val ≤ q then 1 else 0) +
      (if c = 0 ∧ a = b ∧ 0 < a.val ∧ a.val ≤ q then 1 else 0) +
      (if a = 0 ∧ b = 0 ∧ c = Fin.last (q + 1) then 1 else 0) +
      (if a = 0 ∧ b = Fin.last (q + 1) ∧ c = 0 then 1 else 0) +
      (if a = Fin.last (q + 1) ∧ b = 0 ∧ c = 0 then 1 else 0) := by
  classical
  simp only [coppersmithWinogradTensor, map_sum, map_add, Pi.add_apply, Finset.sum_apply,
    trilinearTensorCoefficients_tmul, Finset.sum_add_distrib]
  have h₁ := sum_middle F b c
  have h₂ := sum_middle F a c
  have h₃ := sum_middle F a b
  simp_rw [mul_right_comm (basis _ a) (basis 0 b) (basis _ c), mul_assoc (basis 0 a),
    ← Finset.mul_sum, ← Finset.sum_mul, h₁, h₂, h₃]
  simp only [basis, Pi.single_apply, ite_zero_mul_ite_zero, one_mul,
    and_assoc, and_left_comm, and_comm]
  simp only [show c = 0 ∧ a = 0 ↔ a = 0 ∧ c = 0 from and_comm,
    show c = 0 ∧ b = 0 ↔ b = 0 ∧ c = 0 from and_comm]

/-- **The six matrix multiplication constituents of the Coppersmith–Winograd tensor.**
For a field $F$ and a positive integer $q$, the restrictions in block order $(0,1,1)$, $(1,0,1)$
and $(1,1,0)$ are the coefficient tensors for dimensions $(1,1,q)$, $(q,1,1)$ and $(1,q,1)$,
respectively. In block order $(0,0,2)$, $(0,2,0)$ and $(2,0,0)$, all three restrictions are the
$(1,1,1)$ coefficient tensor. Here the coordinate $j \in \mathrm{Fin}\,q$ is relabeled by $j+1$
in block $1$, and the unique coordinates in blocks $0$ and $2$ are relabeled by $0$ and $q+1$,
respectively. -/
theorem coppersmithWinogradTensor_constituents (F : Type*) [Field F] (q : ℕ) (hq : 0 < q) :
    (let T := trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq)
     (∀ j k : Fin q, T 0 j.castSucc.succ k.castSucc.succ =
        matrixMultiplicationTensor F 1 1 q (0, 0) (0, j) (k, 0)) ∧
     (∀ j k : Fin q, T j.castSucc.succ 0 k.castSucc.succ =
        matrixMultiplicationTensor F q 1 1 (j, 0) (0, 0) (0, k)) ∧
     (∀ j k : Fin q, T j.castSucc.succ k.castSucc.succ 0 =
        matrixMultiplicationTensor F 1 q 1 (0, j) (k, 0) (0, 0)) ∧
     T 0 0 (Fin.last (q + 1)) = matrixMultiplicationTensor F 1 1 1 (0, 0) (0, 0) (0, 0) ∧
     T 0 (Fin.last (q + 1)) 0 = matrixMultiplicationTensor F 1 1 1 (0, 0) (0, 0) (0, 0) ∧
     T (Fin.last (q + 1)) 0 0 = matrixMultiplicationTensor F 1 1 1 (0, 0) (0, 0) (0, 0)) := by
  have hmid (j : Fin q) : (j.castSucc.succ : Fin (q + 2)).val ≤ q := j.isLt
  have hlast (j : Fin q) : j.castSucc.succ ≠ Fin.last (q + 1) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := hmid j
    simp at hv
    omega
  have hzero : (0 : Fin (q + 2)) ≠ Fin.last (q + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  refine ⟨fun j k ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_, ?_, ?_, ?_⟩ <;>
      simp [coppersmithWinogradTensor_coefficients, matrixMultiplicationTensor, hlast, hzero,
      Fin.succ_ne_zero, eq_comm]

end Cslib.Complexity.Algebraic
