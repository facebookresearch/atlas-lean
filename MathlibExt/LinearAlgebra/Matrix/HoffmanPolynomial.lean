/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Linarith

/-!
# The Hoffman polynomial criterion for nonnegative matrices

If a polynomial in $A$ equals the all-ones matrix $J$, off-diagonal entries give positive
paths and $AJ=JA$ forces the common row and column sum. Conversely, write $c$ for this sum.
A maximum principle shows that the real $c$-eigenvectors are constant. Adding $J$ to $A$ then
removes the eigenvalue $c$. The characteristic polynomial of $A+J$, evaluated at $A$, gives
a nonzero multiple of $J$. This construction does not require diagonalizability or primitivity.
-/

@[expose] public section

open Finset Polynomial

namespace Matrix
namespace HoffmanPolynomial

variable {n : ℕ}

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev ones (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun _ _ ↦ 1)

private lemma pow_entry {A : M n} (i j : Fin n) (k : ℕ) :
    ((A.map (algebraMap ℝ ℂ)) ^ k) i j = (((A ^ k) i j : ℝ) : ℂ) := by
  exact congrFun (congrFun (map_pow (Complex.ofRealHom.mapMatrix (m := Fin n)) A k).symm i) j

private lemma necessary {A : M n} (hn : 2 ≤ n) (ha : ∀ i j, 0 ≤ A i j) (p : ℂ[X])
    (hp : aeval (A.map (algebraMap ℝ ℂ)) p = ones n ℂ) :
    A.IsIrreducible ∧ ∃ c : ℝ, ∀ i, (∑ j, A i j) = c ∧ (∑ j, A j i) = c := by
  classical
  let B := A.map (algebraMap ℝ ℂ)
  change aeval B p = _ at hp
  have hreach (i j : Fin n) (hij : i ≠ j) : ∃ k > 0, 0 < (A ^ k) i j := by
    by_contra! h
    have hz (k : ℕ) : (B ^ k) i j = 0 := by
      cases k with
      | zero => simp [Matrix.one_apply_ne hij]
      | succ k =>
        rw [show (B ^ (k + 1)) i j = _ from pow_entry i j (k + 1),
          le_antisymm (h _ (by omega)) (Matrix.pow_apply_nonneg ha _ _ _)]
        simp
    have hij' := congrFun (congrFun hp i) j
    rw [aeval_eq_sum_range] at hij'
    simp [Matrix.sum_apply, Matrix.smul_apply, hz, ones] at hij'
  have hir : A.IsIrreducible := by
    apply (isIrreducible_iff_exists_pow_pos ha).mpr
    intro i j
    by_cases h : i = j
    · subst j
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨k, hk⟩ := exists_ne i
      obtain ⟨a, ha', hai⟩ := hreach i k hk.symm
      obtain ⟨b, hb, hbi⟩ := hreach k i hk
      refine ⟨a + b, by omega, ?_⟩
      rw [pow_add, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hai hbi) (single_le_sum (fun l _ ↦ mul_nonneg
        (Matrix.pow_apply_nonneg ha a i l) (Matrix.pow_apply_nonneg ha b l i)) (mem_univ k))
    · exact hreach i j h
  have comm : B * ones n ℂ = ones n ℂ * B := by
    rw [← hp]
    simpa using ((Commute.all (X : ℂ[X]) p).map (aeval B)).eq
  have hs (i j : Fin n) : (∑ k, A i k) = (∑ k, A k j) := by
    have h := congrFun (congrFun comm i) j
    simpa [B, ones, Matrix.mul_apply, ← Complex.ofReal_sum] using h
  let z : Fin n := ⟨0, by omega⟩
  exact ⟨hir, ∑ k, A k z, fun i ↦ ⟨hs i z, (hs z i).symm.trans (hs z z)⟩⟩

-- In a row with maximal coordinate, every reachable coordinate has the same value.
private lemma eigen_constant {A : M n} (ha : A.IsIrreducible) {c : ℝ}
    (hr : ∀ i, (∑ j, A i j) = c) {x : Fin n → ℝ} (he : A *ᵥ x = c • x) (hn : 0 < n) :
    ∃ t : ℝ, ∀ i, x i = t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, him⟩ := exists_max_image univ x univ_nonempty
  have pow_eig {y : Fin n → ℝ} (hy : A *ᵥ y = c • y) (k : ℕ) : (A ^ k) *ᵥ y = c ^ k • y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hy, mulVec_smul, ih, smul_smul, pow_succ']
  have hrow : A *ᵥ (fun _ ↦ 1) = c • (fun _ ↦ 1 : Fin n → ℝ) := by
    ext l; simp [mulVec, dotProduct, hr]
  refine ⟨x i, fun j ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := (isIrreducible_iff_exists_pow_pos ha.nonneg).mp ha i j
  let f := fun l ↦ (A ^ k) i l * (x i - x l)
  have hz : ∑ l, f l = 0 := by
    have h1 := congrFun (pow_eig hrow k) i
    have h2 := congrFun (pow_eig he k) i
    simp [mulVec, dotProduct] at h1 h2
    simp only [f, mul_sub, sum_sub_distrib, ← Finset.sum_mul, h1, h2, sub_self]
  have hpos := single_le_sum (s := univ) (f := f) (fun l _ ↦ mul_nonneg
    (Matrix.pow_apply_nonneg ha.nonneg _ _ _) (sub_nonneg.mpr (him l (mem_univ l)))) (mem_univ j)
  rw [hz] at hpos
  dsimp [f] at hpos
  nlinarith [him j (mem_univ j)]

private lemma sufficient_real {A : M n} (hn : 0 < n) (ha : A.IsIrreducible) {c : ℝ}
    (hr : ∀ i, (∑ j, A i j) = c) (hc : ∀ j, (∑ i, A i j) = c) :
    ∃ p : ℝ[X], aeval A p = ones n ℝ := by
  classical
  let S := A + ones n ℝ
  let F := S.toLin'
  let q := F.charpoly
  have jact (x : Fin n → ℝ) : ones n ℝ *ᵥ x = fun _ ↦ ∑ j, x j := by
    ext; simp [ones, mulVec, dotProduct]
  have row : A *ᵥ (fun _ ↦ (1 : ℝ)) = c • (fun _ ↦ 1) := by ext; simp [mulVec, dotProduct, hr]
  have hqc : q.eval c ≠ 0 := by
    intro he
    have hval := (Module.End.hasEigenvalue_iff_isRoot_charpoly F c).mpr he
    obtain ⟨x, hx⟩ := hval.exists_hasEigenvector
    obtain ⟨hmem, hne⟩ := hx
    have hfx := Module.End.mem_eigenspace_iff.mp hmem
    change (A + ones n ℝ) *ᵥ x = c • x at hfx
    rw [add_mulVec, jact] at hfx
    have hsum : ∑ i, (A *ᵥ x) i = c * (∑ i, x i) := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      simp only [← Finset.sum_mul, hc, ← Finset.mul_sum]
    have h := congrArg (fun v : Fin n → ℝ ↦ ∑ i, v i) hfx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum, ← Finset.mul_sum] at h
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hz : ∑ j, x j = 0 :=
      (mul_eq_zero.mp (by linarith : (n : ℝ) * (∑ j, x j) = 0)).resolve_left hn'
    have hax : A *ᵥ x = c • x := by
      rw [hz] at hfx
      change A *ᵥ x + 0 = _ at hfx
      simpa using hfx
    obtain ⟨t, ht⟩ := eigen_constant ha hr hax hn
    simp only [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have ht0 := (mul_eq_zero.mp hz).resolve_left hn'
    exact hne (by ext i; rw [ht, ht0]; rfl)
  have hjA : ones n ℝ * A = c • ones n ℝ := by ext i j; simp [ones, Matrix.mul_apply, hc]
  have hAj : A * ones n ℝ = c • ones n ℝ := by ext i j; simp [ones, Matrix.mul_apply, hr]
  have hjj : ones n ℝ * ones n ℝ = (n : ℝ) • ones n ℝ := by ext i j; simp [ones, Matrix.mul_apply]
  have hpowj (k : ℕ) : A ^ k * ones n ℝ = c ^ k • ones n ℝ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hAj, Matrix.mul_smul, ih, smul_smul, pow_succ']
  have hpow (k : ℕ) : ∃ t : ℝ, S ^ k = A ^ k + t • ones n ℝ := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨c ^ k + t * c + t * n, ?_⟩
      rw [pow_succ, pow_succ, ht]
      dsimp only [S]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
        hjA, hjj, hpowj]
      simp only [smul_smul, add_smul]; abel
  choose t ht using hpow
  have hdiff : aeval S q = aeval A q + (∑ i ∈ range (q.natDegree + 1), q.coeff i * t i) •
      ones n ℝ := by
    simp only [aeval_eq_sum_range, ht, smul_add, smul_smul, sum_add_distrib, Finset.sum_smul]
  have hzero : aeval S q = 0 := by
    apply (Matrix.toLinAlgEquiv' : M n ≃ₐ[ℝ] _).injective
    rw [map_zero, ← aeval_algHom_apply]
    exact F.aeval_self_charpoly
  let b := -(∑ i ∈ range (q.natDegree + 1), q.coeff i * t i)
  have hab : aeval A q = b • ones n ℝ := by
    rw [hzero] at hdiff
    dsimp [b]
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hdiff.symm
  have hb : b ≠ 0 := by
    intro hb
    have hz : aeval A q = 0 := by simp [hab, hb]
    have hqv := Module.End.aeval_apply_of_mem_apply_eq_smul (f := A.toLin') (p := q) row
    have lin : aeval A.toLin' q = 0 := by
      change aeval (Matrix.toLinAlgEquiv' A) q = 0
      rw [aeval_algHom_apply, hz, map_zero]
    rw [lin] at hqv
    have h := congrFun hqv (⟨0, hn⟩ : Fin n)
    simp at h
    exact hqc h.symm
  exact ⟨C b⁻¹ * q, by
    rw [map_mul, aeval_C, ← Algebra.smul_def, hab, smul_smul, inv_mul_cancel₀ hb, one_smul]⟩

private lemma lift_poly {A : M n} (p : ℝ[X]) (hp : aeval A p = ones n ℝ) :
    aeval (A.map (algebraMap ℝ ℂ)) (p.map (algebraMap ℝ ℂ)) = ones n ℂ := by
  let ψ : M n →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have he : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).comp Complex.ofRealHom =
      ψ.comp (algebraMap ℝ (M n)) := by
    ext a i j; by_cases h : i = j <;> simp [ψ, h, Algebra.algebraMap_eq_smul_one]
  change aeval (ψ A) (p.map Complex.ofRealHom) = _
  rw [← map_aeval_eq_aeval_map he, hp]; ext i j; simp [ψ, ones]

end HoffmanPolynomial

open HoffmanPolynomial in
/-- **Hoffman's polynomial criterion for nonnegative matrices.**
For a nonnegative real matrix $A$ of order $n\ge 2$, the all-ones matrix is a complex polynomial
in $A$ if and only if $A$ is irreducible and every row sum and column sum has the same value.
Irreducibility means strong connectivity of the directed graph of positive entries.

Source: stated in G. Monzillo and S. Penjić, *On Hoffman polynomials of $\lambda$-doubly
stochastic irreducible matrices and commutative association schemes*, unpublished preprint,
arXiv:2403.00652v1, Theorem 1.1, pp. 3–4 (https://arxiv.org/pdf/2403.00652v1#page=3).
They credit A. J. Hoffman with the undirected graph criterion and Hoffman and M. H. McAndrew
with its directed analogue, and note that one direction also follows from Y. Wu and A. Deng,
Theorem 2.2. Those three papers were not read. The Lean proof establishes the equivalence;
it does not assert the preprint's least-degree formula. -/
theorem exists_aeval_eq_ones_iff_irreducible_of_nonneg {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, 0 ≤ A i j) :
    (∃ p : ℂ[X], aeval (A.map (algebraMap ℝ ℂ)) p = Matrix.of (fun _ _ ↦ (1 : ℂ))) ↔
      A.IsIrreducible ∧ ∃ c : ℝ, ∀ i, (∑ j, A i j) = c ∧ (∑ j, A j i) = c := by
  constructor
  · rintro ⟨p, hp⟩
    exact necessary hn ha p hp
  · rintro ⟨hir, c, h⟩
    obtain ⟨p, hp⟩ := sufficient_real (by omega) hir (fun i ↦ (h i).1) (fun j ↦ (h j).2)
    exact ⟨p.map (algebraMap ℝ ℂ), lift_poly p hp⟩

end Matrix
