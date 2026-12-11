/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector

/-!
# Shemesh's criterion for a common eigenvector

Two complex square matrices need not commute to have a common eigenvector. Test whether there
is a nonzero vector on which every pair of their powers of orders $1$ through $n-1$ commutes.
Cayley–Hamilton extends the test to all powers. The resulting solution space is invariant under
both matrices, and their restrictions to it commute.

## Main results

* `Matrix.shemeshSubspace`: the finite intersection of commutator kernels.
* `Matrix.exists_common_eigenvector_iff_shemeshSubspace_ne_bot`: the common-eigenvector test.
-/

public section

namespace Matrix

open Polynomial Module

variable {n : ℕ}

/-- **Shemesh subspace.** For two complex $n\times n$ matrices $A,B$, intersect the kernels of
$A^k B^\ell-B^\ell A^k$ for $1\le k,\ell<n$. An empty intersection is the whole space.

Source: A. Jamiołkowski and G. Pastuszak, *Generalized Shemesh criterion, common invariant
subspaces and irreducible completely positive superoperators*, Linear Multilinear Algebra 63
(2015), 314–325, [DOI](https://doi.org/10.1080/03081087.2013.865734); read in
[arXiv:1306.0083v1](https://arxiv.org/pdf/1306.0083v1), Theorem 1.1, p. 3, attributing the
subspace and criterion to Shemesh. -/
@[expose] def shemeshSubspace (A B : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ k : Fin (n - 1), ⨅ l : Fin (n - 1), LinearMap.ker
    (A ^ (k.val + 1) * B ^ (l.val + 1) - B ^ (l.val + 1) * A ^ (k.val + 1)).mulVecLin

private theorem mem_shemesh (A B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    v ∈ A.shemeshSubspace B ↔ ∀ k l : Fin (n - 1),
      A ^ (k.val + 1) *ᵥ (B ^ (l.val + 1) *ᵥ v) = B ^ (l.val + 1) *ᵥ (A ^ (k.val + 1) *ᵥ v) := by
  simp only [shemeshSubspace, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply,
    sub_mulVec, sub_eq_zero, ← mulVec_mulVec]

-- Every power lies in any linear subspace containing the first n powers, by reduction
-- of X^k modulo the characteristic polynomial (including when the remainder is zero).
private theorem high_power_mem (A : Matrix (Fin n) (Fin n) ℂ) (hn : 0 < n)
    (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (hw : ∀ i < n, A ^ i ∈ W) (k : ℕ) :
    A ^ k ∈ W := by
  have hd : A.charpoly.natDegree = n := by simp
  have h1 : A.charpoly ≠ 1 := by intro h; rw [h, natDegree_one] at hd; omega
  rw [A.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range' (by
    simpa only [hd] using (X ^ k : ℂ[X]).natDegree_modByMonic_lt A.charpoly_monic h1 :
      (X ^ k %ₘ A.charpoly).natDegree < n)]
  exact W.sum_mem fun i hi ↦ W.smul_mem _ (hw _ (Finset.mem_range.mp hi))

-- Fix a vector and one operator. The matrices commuting with it on that vector form a
-- linear subspace of the matrix space (not in general a subalgebra).
private def commuteAt (D : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {M | M *ᵥ (D *ᵥ v) = D *ᵥ (M *ᵥ v)}
  zero_mem' := by simp
  add_mem' := fun {M N} hM hN ↦ by
    change M *ᵥ _ = _ at hM; change N *ᵥ _ = _ at hN
    change (M+N) *ᵥ _ = _; simp only [add_mulVec, mulVec_add, hM, hN]
  smul_mem' := fun c M hM ↦ by
    change M *ᵥ _ = _ at hM
    change (c • M) *ᵥ _ = _; simp only [smul_mulVec, mulVec_smul, hM]

private theorem all_powers (A B : Matrix (Fin n) (Fin n) ℂ) (hn : 0 < n) (v : Fin n → ℂ)
    (hv : v ∈ A.shemeshSubspace B) (k l : ℕ) :
    A ^ k *ᵥ (B ^ l *ᵥ v) = B ^ l *ᵥ (A ^ k *ᵥ v) := by
  have small (i j : ℕ) (hi : i < n) (hj : j < n) :
      A ^ i *ᵥ (B ^ j *ᵥ v) = B ^ j *ᵥ (A ^ i *ᵥ v) := by
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j => exact (mem_shemesh A B v).mp hv ⟨i, by omega⟩ ⟨j, by omega⟩
  have left (j : ℕ) (hj : j < n) : A ^ k ∈ commuteAt (B ^ j) v :=
    high_power_mem A hn _ (fun i hi ↦ small i j hi hj) k
  exact Eq.symm (high_power_mem B hn (commuteAt (A ^ k) v) (fun j hj ↦
    (show A ^ k *ᵥ (B ^ j *ᵥ v) = _ from left j hj).symm) l)

private theorem common_on_subspace (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : A.shemeshSubspace B ≠ ⊥) :
    ∃ (v : Fin n → ℂ) (a b : ℂ), v ≠ 0 ∧ A *ᵥ v = a • v ∧ B *ᵥ v = b • v := by
  let W := A.shemeshSubspace B
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr h
  have hn : 0 < n := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    exact h (Subsingleton.elim _ _)
  have hA : ∀ v ∈ W, A.mulVecLin v ∈ W := by
    intro v hv
    apply (mem_shemesh A B _).mpr; intro k l
    have h1 := all_powers A B hn v hv 1 (l.val+1)
    rw [pow_one] at h1
    change A ^ (k.val+1) *ᵥ (B ^ (l.val+1) *ᵥ (A *ᵥ v)) =
      B ^ (l.val+1) *ᵥ (A ^ (k.val+1) *ᵥ (A *ᵥ v))
    rw [← h1]
    simpa only [pow_succ A (k.val+1), ← mulVec_mulVec] using
      all_powers A B hn v hv (k.val+1+1) (l.val+1)
  have hB : ∀ v ∈ W, B.mulVecLin v ∈ W := by
    intro v hv; apply (mem_shemesh A B _).mpr; intro k l
    have h1 := all_powers A B hn v hv (k.val+1) 1
    rw [pow_one] at h1
    change A ^ (k.val+1) *ᵥ (B ^ (l.val+1) *ᵥ (B *ᵥ v)) =
      B ^ (l.val+1) *ᵥ (A ^ (k.val+1) *ᵥ (B *ᵥ v))
    rw [h1]
    simpa only [pow_succ B (l.val+1), ← mulVec_mulVec] using
      all_powers A B hn v hv (k.val+1) (l.val+1+1)
  let S : End ℂ W := A.mulVecLin.restrict hA
  let T : End ℂ W := B.mulVecLin.restrict hB
  have hc : Commute S T := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change A *ᵥ (B *ᵥ (x : Fin n → ℂ)) = B *ᵥ (A *ᵥ (x : Fin n → ℂ))
    simpa only [pow_one] using all_powers A B hn x x.property 1 1
  let U (j : Bool) := if j then T else S
  have hu (i j) : Commute (U i) (U j) := by
    cases i <;> cases j <;> first | exact Commute.refl _ | exact hc | exact hc.symm
  obtain ⟨c, x, hx, he⟩ := Module.End.exists_common_eigenvector_of_commute U hu
  exact ⟨x, c false, c true, fun h0 ↦ hx (Subtype.ext h0),
    congrArg Subtype.val (he false), congrArg Subtype.val (he true)⟩

/-- **Shemesh's common-eigenvector criterion.** Two complex square matrices $A,B$ of order $n$
have a common nonzero eigenvector if and only if the intersection of the kernels of
$A^kB^\ell-B^\ell A^k$ over $1\le k,\ell\le n-1$ is nonzero. No commutation of $A$ and $B$
on the whole space is required.

Source: stated in A. Jamiołkowski and G. Pastuszak, *Generalized Shemesh criterion, common
invariant subspaces and irreducible completely positive superoperators*, Linear Multilinear
Algebra 63 (2015), 314–325, [DOI](https://doi.org/10.1080/03081087.2013.865734); read in
[arXiv:1306.0083v1](https://arxiv.org/pdf/1306.0083v1), Theorem 1.1, p. 3, attributed there
to D. Shemesh, Theorem 3.1 of their reference [15]. -/
theorem exists_common_eigenvector_iff_shemeshSubspace_ne_bot (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ (v : Fin n → ℂ) (a b : ℂ), v ≠ 0 ∧ A *ᵥ v = a • v ∧ B *ᵥ v = b • v) ↔
      A.shemeshSubspace B ≠ ⊥ := by
  constructor
  · rintro ⟨v, a, b, hv, ha, hb⟩
    have power (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hm : M *ᵥ v = c • v) (k : ℕ) :
        M ^ k *ᵥ v = c ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, hm, mulVec_smul, ih, smul_smul, pow_succ];
                     rw [mul_comm]
    have hm : v ∈ A.shemeshSubspace B := by
      apply (mem_shemesh A B _).mpr; intro k l
      rw [power B b hb, power A a ha, mulVec_smul, mulVec_smul, power A a ha, power B b hb,
        smul_comm]
    intro h; rw [h, Submodule.mem_bot] at hm; exact hv hm
  · exact common_on_subspace A B

end Matrix
