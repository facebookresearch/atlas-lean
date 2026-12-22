/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Combinatorics/AlternatingSignMatrix.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `alternating_sign_matrix_count` (manifest
`manifests/problems/alternating_sign_matrix_count.toml`, rev 1, submitted by Kim Morrison).
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License"). You may obtain a copy at
https://www.apache.org/licenses/LICENSE-2.0. The adapted portions are distributed on an "AS IS"
basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations. lean-eval ships no NOTICE file.

The adapted portion is the statement of `alternating_sign_matrix_count`. ATLAS placed this
declaration in the namespace below, recorded the theorem as a wanted statement, and subsequently
moved the declaration to this module and supplied the proof.
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import MathlibExt.Combinatorics.AlternatingSignMatrix.IzerginKorepin
public import MathlibExt.Combinatorics.AlternatingSignMatrix.Okada
public import MathlibExt.Combinatorics.AlternatingSignMatrix.RobbinsProduct

/-!
# The alternating sign matrix theorem

The number of `n × n` alternating sign matrices is the Robbins product
`∏_{k<n} (3k+1)! / (n+k)!` (Zeilberger 1996, Kuperberg 1996).

The proof follows Kuperberg: at a primitive cube root of unity `q`, every alternating sign
matrix has the same six-vertex weight at the homogeneous point, so the partition function with
domain-wall boundary conditions counts them. The Izergin–Korepin determinant, rewritten as an
alternant with exponents `0, 1, 3, 4, …` (Okada), is evaluated at the homogeneous point by
principal specialization.

The specialization `x i = t ^ i`, `y j = t ^ (n + j)` turns both the Vandermonde factors and the
alternant into difference products of powers of `t`. Working over the field of rational
functions `RatFunc ℂ` with `t = X`, the identity descends to `ℂ[X]`, where the common factor
`(X - 1) ^ (N (N - 1) / 2)` cancels and evaluation at `1` gives the count up to sign. The sign is
fixed by positivity.

## References

* D. Zeilberger, *Proof of the alternating sign matrix conjecture*, Electron. J. Combin. 3 (1996),
  no. 2, R13.
* G. Kuperberg, *Another proof of the alternating-sign matrix conjecture*, Int. Math. Res. Not.
  1996, no. 3, 139–150.
* A. G. Izergin, *Partition function of the six-vertex model in a finite volume*, Sov. Phys. Dokl.
  32 (1987), 878–879.
* V. E. Korepin, *Calculation of norms of Bethe wave functions*, Comm. Math. Phys. 86 (1982),
  391–418.
* S. Okada, *Enumeration of symmetry classes of alternating sign matrices and characters of
  classical groups*, J. Algebraic Combin. 23 (2006), 43–69.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AlternatingSignMatrix

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix
open Matrix Polynomial
open scoped BigOperators

/-! ### Signs -/

private theorem asmSign_mul {R : Type*} [Ring R] {s t : R} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) : s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp

private theorem asmSign_mul_self {R : Type*} [Ring R] {s : R} (hs : s = 1 ∨ s = -1) :
    s * s = 1 := by
  rcases hs with rfl | rfl <;> simp

private theorem asmSign_prod {R : Type*} [CommRing R] {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, f i = 1 ∨ f i = -1) : ∏ i ∈ s, f i = 1 ∨ ∏ i ∈ s, f i = -1 :=
  Finset.prod_induction _ (fun r : R => r = 1 ∨ r = -1) (fun _ _ => asmSign_mul) (Or.inl rfl) h

/-- A double product of negated terms is a sign times the double product of the terms. -/
private theorem asm_prod_prod_neg {R : Type*} [CommRing R] {ι κ : Type*} (s : Finset ι)
    (S : ι → Finset κ) (f : ι → κ → R) :
    ∃ c : R, (c = 1 ∨ c = -1) ∧
      ∏ i ∈ s, ∏ j ∈ S i, (-f i j) = c * ∏ i ∈ s, ∏ j ∈ S i, f i j :=
  ⟨∏ i ∈ s, (-1) ^ (S i).card, asmSign_prod fun _ _ => neg_one_pow_eq_or R _, by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_neg ..⟩

/-! ### Difference products over `Fin (n + n)` -/

private theorem asm_prod_Ioi_eq_ite {R : Type*} [CommMonoid R] {N : ℕ}
    (F : Fin N → Fin N → R) :
    ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, F a b =
      ∏ a : Fin N, ∏ b : Fin N, if a < b then F a b else 1 := by
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext b
  simp

/-- Splitting the pairs `a < b` of `Fin (n + n)` into the two halves. -/
private theorem asm_prod_Ioi_add {R : Type*} [CommMonoid R] (n : ℕ)
    (F : Fin (n + n) → Fin (n + n) → R) :
    ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a, F a b =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, F (Fin.castAdd n i) (Fin.castAdd n j)) *
        (∏ i : Fin n, ∏ k : Fin n, F (Fin.castAdd n i) (Fin.natAdd n k)) *
        ∏ j : Fin n, ∏ l ∈ Finset.Ioi j, F (Fin.natAdd n j) (Fin.natAdd n l) := by
  have h1 : ∀ i k : Fin n, (Fin.castAdd n i < Fin.natAdd n k) := fun i k => by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    have := i.isLt
    omega
  have h2 : ∀ i k : Fin n, ¬ (Fin.natAdd n k < Fin.castAdd n i) := fun i k => by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    have := i.isLt
    omega
  have h3 : ∀ i j : Fin n, (Fin.castAdd n i < Fin.castAdd n j ↔ i < j) := fun i j => by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
  have h4 : ∀ i j : Fin n, (Fin.natAdd n i < Fin.natAdd n j ↔ i < j) := fun i j => by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
    omega
  simp only [asm_prod_Ioi_eq_ite, Fin.prod_univ_add, h1, h2, h3, h4, ite_true, ite_false,
    Finset.prod_const_one, mul_one, mul_assoc, Finset.prod_mul_distrib]

/-- The Vandermonde factors of the Izergin–Korepin formula together with the mixed product
`∏ (x i - y k)` form, up to sign, the difference product of the concatenated parameters. -/
private theorem asm_prod_vandermonde_split {K : Type*} [CommRing K] {n : ℕ}
    (z : Fin (n + n) → K) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((z (Fin.castAdd n i) - z (Fin.castAdd n j)) *
            (z (Fin.natAdd n j) - z (Fin.natAdd n i)))) *
        ∏ i : Fin n, ∏ k : Fin n, (z (Fin.castAdd n i) - z (Fin.natAdd n k)) =
      s * ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a, (z b - z a) := by
  obtain ⟨s1, hs1, h1⟩ := asm_prod_prod_neg Finset.univ (fun i : Fin n => Finset.Ioi i)
    (fun i j => z (Fin.castAdd n j) - z (Fin.castAdd n i))
  obtain ⟨s2, hs2, h2⟩ := asm_prod_prod_neg Finset.univ
    (fun _ : Fin n => (Finset.univ : Finset (Fin n)))
    (fun i k => z (Fin.natAdd n k) - z (Fin.castAdd n i))
  simp only [neg_sub] at h1 h2
  refine ⟨s1 * s2, asmSign_mul hs1 hs2, ?_⟩
  rw [Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1, h2,
    asm_prod_Ioi_add n fun a b => z b - z a]
  ring

/-! ### The Izergin–Korepin determinant at a cube root of unity -/

/-- At `q + q⁻¹ = -1` the Izergin–Korepin entries become products of `x² + x y + y²`. -/
private theorem asm_ik_cube_root {K : Type*} [Field K] (q qinv : K)
    (hq : q * qinv = 1) (hω : q + qinv = -1) {n : ℕ} (x y : Fin n → K) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ partitionFn q qinv x y *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (y j - y i)) =
      s * ((q ^ 2 - qinv ^ 2) ^ n * ∏ i, x i) *
        (Matrix.of fun i j : Fin n =>
          ∏ k ∈ Finset.univ.erase j, (x i ^ 2 + x i * y k + y k ^ 2)).det := by
  have h2 : q ^ 2 + qinv ^ 2 = -1 := by linear_combination (q + qinv - 1) * hω - 2 * hq
  have hfac : ∀ a b : K,
      (q * a - qinv * b) * (q * b - qinv * a) = -(a ^ 2 + a * b + b ^ 2) := fun a b => by
    linear_combination a * b * h2 - (a ^ 2 + b ^ 2) * hq
  have hM : (Matrix.of fun i j : Fin n =>
      ∏ k ∈ Finset.univ.erase j, ((q * x i - qinv * y k) * (q * y k - qinv * x i))) =
      Matrix.of fun i j => (-1) ^ (Finset.univ.erase j).card *
        ∏ k ∈ Finset.univ.erase j, (x i ^ 2 + x i * y k + y k ^ 2) := by
    ext i j
    simp only [Matrix.of_apply, hfac, Finset.prod_neg]
  refine ⟨∏ j : Fin n, (-1) ^ (Finset.univ.erase j).card,
    asmSign_prod fun _ _ => neg_one_pow_eq_or K _, ?_⟩
  have hrow := Matrix.det_mul_row (fun j : Fin n => (-1 : K) ^ (Finset.univ.erase j).card)
    (Matrix.of fun i j : Fin n => ∏ k ∈ Finset.univ.erase j, (x i ^ 2 + x i * y k + y k ^ 2))
  simp only [Matrix.of_apply] at hrow
  rw [partitionFn_mul_vandermonde q qinv hq x y, hM, hrow]
  ring

/-- Okada's matrix is the matrix of `asm_ik_cube_root` with row `i` scaled by
`∏ k, (x i - y k)`. -/
private theorem asm_det_okada_eq {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K) :
    (Matrix.of fun i j : Fin n =>
        (x i - y j) * ∏ k ∈ Finset.univ.erase j, (x i ^ 3 - y k ^ 3)).det =
      (∏ i, ∏ k, (x i - y k)) *
        (Matrix.of fun i j : Fin n =>
          ∏ k ∈ Finset.univ.erase j, (x i ^ 2 + x i * y k + y k ^ 2)).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => x i - y k) (Finset.mem_univ j), mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by ring

/-! ### Principal specialization of the alternant -/

private theorem asm_robbinsExponent_two_mul (m : ℕ) : robbinsExponent (2 * m) = 3 * m := by
  unfold robbinsExponent
  omega

private theorem asm_robbinsExponent_two_mul_add_one (m : ℕ) :
    robbinsExponent (2 * m + 1) = 3 * m + 1 := by
  unfold robbinsExponent
  omega

private theorem asm_strictMono_robbinsExponent (n : ℕ) :
    StrictMono fun a : Fin (n + n) => robbinsExponent (a : ℕ) := by
  have h : StrictMono robbinsExponent := strictMono_nat_of_lt_succ fun k => by
    unfold robbinsExponent
    omega
  exact h.comp Fin.val_strictMono

/-- The column bijection `inl m ↦ 2 m`, `inr m ↦ 2 m + 1`. -/
private noncomputable def asmColEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  Equiv.ofBijective
    (Sum.elim (fun m : Fin n => ⟨2 * m, by have := m.isLt; omega⟩)
      (fun m : Fin n => ⟨2 * m + 1, by have := m.isLt; omega⟩)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    rintro (a | a) (b | b) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        Fin.ext_iff, reduceCtorEq] at h ⊢ <;> omega)

/-- At `x i = t ^ i`, `y j = t ^ (n + j)` the alternant is, up to sign, the difference product
of the powers `t ^ robbinsExponent a`. -/
private theorem asm_det_alternant_spec {K : Type*} [Field K] (n : ℕ) (t : K) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧
      (Matrix.fromBlocks (Matrix.of fun (i m : Fin n) => (t ^ (i : ℕ)) ^ (3 * (m : ℕ)))
          (Matrix.of fun (i m : Fin n) => (t ^ (i : ℕ)) ^ (3 * (m : ℕ) + 1))
          (Matrix.of fun (j m : Fin n) => (t ^ (n + (j : ℕ))) ^ (3 * (m : ℕ)))
          (Matrix.of fun (j m : Fin n) => (t ^ (n + (j : ℕ))) ^ (3 * (m : ℕ) + 1))).det =
        s * ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a,
          (t ^ robbinsExponent (b : ℕ) - t ^ robbinsExponent (a : ℕ)) := by
  have hA : Matrix.fromBlocks (Matrix.of fun (i m : Fin n) => (t ^ (i : ℕ)) ^ (3 * (m : ℕ)))
      (Matrix.of fun (i m : Fin n) => (t ^ (i : ℕ)) ^ (3 * (m : ℕ) + 1))
      (Matrix.of fun (j m : Fin n) => (t ^ (n + (j : ℕ))) ^ (3 * (m : ℕ)))
      (Matrix.of fun (j m : Fin n) => (t ^ (n + (j : ℕ))) ^ (3 * (m : ℕ) + 1)) =
      ((Matrix.vandermonde fun b : Fin (n + n) => t ^ robbinsExponent (b : ℕ))ᵀ).submatrix
        finSumFinEquiv (asmColEquiv n) := by
    ext (i | j) (m | m) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, asmColEquiv,
        Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd,
        asm_robbinsExponent_two_mul, asm_robbinsExponent_two_mul_add_one] <;>
      ring
  set B := (Matrix.vandermonde fun b : Fin (n + n) => t ^ robbinsExponent (b : ℕ))ᵀ with hB
  have hsub : B.submatrix finSumFinEquiv (asmColEquiv n) =
      (B.submatrix ((asmColEquiv n).symm.trans finSumFinEquiv) id).submatrix
        (asmColEquiv n) (asmColEquiv n) := by
    ext r c
    simp
  refine ⟨((Equiv.Perm.sign ((asmColEquiv n).symm.trans finSumFinEquiv) : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign ((asmColEquiv n).symm.trans finSumFinEquiv))
      with h | h <;> simp [h]
  · rw [hA, hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute, hB,
      Matrix.det_transpose, Matrix.det_vandermonde]

/-! ### The specialized identity over a field -/

/-- Izergin–Korepin and Okada at `x i = t ^ i`, `y j = t ^ (n + j)`, for `q` a primitive cube
root of unity. -/
private theorem asm_key_identity {K : Type*} [Field K] (q qinv : K)
    (hq : q * qinv = 1) (hω : q + qinv = -1) (n : ℕ) (t : K) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧
      partitionFn q qinv (fun i : Fin n => t ^ (i : ℕ)) (fun j : Fin n => t ^ (n + (j : ℕ))) *
          ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a, (t ^ (b : ℕ) - t ^ (a : ℕ)) =
        s * ((q ^ 2 - qinv ^ 2) ^ n * ∏ i : Fin n, t ^ (i : ℕ)) *
          ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a,
            (t ^ robbinsExponent (b : ℕ) - t ^ robbinsExponent (a : ℕ)) := by
  obtain ⟨s1, hs1, e1⟩ := asm_ik_cube_root q qinv hq hω (fun i : Fin n => t ^ (i : ℕ))
    (fun j : Fin n => t ^ (n + (j : ℕ)))
  have e2 := asm_det_okada_eq (fun i : Fin n => t ^ (i : ℕ)) (fun j : Fin n => t ^ (n + (j : ℕ)))
  obtain ⟨ε, hε, e3⟩ := det_fromBlocks_pow_three (fun i : Fin n => t ^ (i : ℕ))
    (fun j : Fin n => t ^ (n + (j : ℕ)))
  obtain ⟨s3, hs3, e4⟩ := asm_det_alternant_spec n t
  obtain ⟨s2, hs2, e5⟩ := asm_prod_vandermonde_split (fun a : Fin (n + n) => t ^ (a : ℕ))
  simp only [Fin.val_castAdd, Fin.val_natAdd] at e5
  beta_reduce at e1 e2 e3
  refine ⟨s1 * s2 * ε * s3, asmSign_mul (asmSign_mul (asmSign_mul hs1 hs2) hε) hs3, ?_⟩
  have q2 := asmSign_mul_self hs2
  have qε := asmSign_mul_self hε
  set Z := partitionFn q qinv (fun i : Fin n => t ^ (i : ℕ)) (fun j : Fin n => t ^ (n + (j : ℕ)))
  set G := (q ^ 2 - qinv ^ 2) ^ n * ∏ i : Fin n, t ^ (i : ℕ)
  set Did := ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a, (t ^ (b : ℕ) - t ^ (a : ℕ))
  set R' := ∏ i : Fin n, ∏ k : Fin n, (t ^ (i : ℕ) - t ^ (n + (k : ℕ)))
  set dO := (Matrix.of fun i j : Fin n => (t ^ (i : ℕ) - t ^ (n + (j : ℕ))) *
    ∏ k ∈ Finset.univ.erase j, ((t ^ (i : ℕ)) ^ 3 - (t ^ (n + (k : ℕ))) ^ 3)).det
  linear_combination (-Z * Did) * q2 - s2 * Z * e5 + s2 * R' * e1 - s2 * s1 * G * e2 +
    s2 * s1 * G * ε * e4 - s2 * s1 * G * ε * e3 - s2 * s1 * G * dO * qε

/-! ### Descent to polynomials and evaluation at `1` -/

private theorem asm_poly_identity (n : ℕ) (ω : ℂ) (hq : ω * ω ^ 2 = 1) (hω : ω + ω ^ 2 = -1) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      partitionFn (C ω) (C (ω ^ 2)) (fun i : Fin n => (X : ℂ[X]) ^ (i : ℕ))
          (fun j : Fin n => (X : ℂ[X]) ^ (n + (j : ℕ))) *
          ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a, ((X : ℂ[X]) ^ (b : ℕ) - X ^ (a : ℕ)) =
        C c * ((C ω ^ 2 - C (ω ^ 2) ^ 2) ^ n * ∏ i : Fin n, (X : ℂ[X]) ^ (i : ℕ)) *
          ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a,
            ((X : ℂ[X]) ^ robbinsExponent (b : ℕ) - X ^ robbinsExponent (a : ℕ)) := by
  obtain ⟨s, hs, h⟩ := asm_key_identity (algebraMap ℂ[X] (RatFunc ℂ) (C ω))
    (algebraMap ℂ[X] (RatFunc ℂ) (C (ω ^ 2)))
    (by rw [← map_mul, ← C_mul, hq, C_1, map_one])
    (by rw [← map_add, ← C_add, hω, C_neg, C_1, map_neg, map_one]) n
    (algebraMap ℂ[X] (RatFunc ℂ) X)
  rcases hs with rfl | rfl
  · refine ⟨1, Or.inl rfl, RatFunc.algebraMap_injective ℂ ?_⟩
    simpa only [map_mul, map_prod, map_sub, map_pow, map_partitionFn, map_one, C_1,
      one_mul] using h
  · refine ⟨-1, Or.inr rfl, RatFunc.algebraMap_injective ℂ ?_⟩
    simpa only [map_mul, map_prod, map_sub, map_pow, map_partitionFn, map_one, map_neg, C_1,
      C_neg, neg_mul, one_mul] using h

private theorem asm_cancel_eval {A B D1 D2 g1 g2 : ℂ[X]} {M : ℕ} (h : A * D1 = B * D2)
    (h1 : D1 = (X - 1) ^ M * g1) (h2 : D2 = (X - 1) ^ M * g2) :
    A.eval 1 * g1.eval 1 = B.eval 1 * g2.eval 1 := by
  subst h1 h2
  have hX : ((X : ℂ[X]) - 1) ^ M ≠ 0 := pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℂ))
  have : A * g1 = B * g2 := mul_left_cancel₀ hX (by linear_combination h)
  have := congrArg (Polynomial.eval 1) this
  rwa [eval_mul, eval_mul] at this

private theorem asm_eval_partitionFn (n : ℕ) (ω : ℂ) :
    (partitionFn (C ω) (C (ω ^ 2)) (fun i : Fin n => (X : ℂ[X]) ^ (i : ℕ))
      (fun j : Fin n => (X : ℂ[X]) ^ (n + (j : ℕ)))).eval 1 =
      partitionFn ω (ω ^ 2) (fun _ : Fin n => (1 : ℂ)) (fun _ => 1) := by
  have := map_partitionFn (Polynomial.evalRingHom (1 : ℂ)) (C ω) (C (ω ^ 2))
    (fun i : Fin n => (X : ℂ[X]) ^ (i : ℕ)) (fun j : Fin n => (X : ℂ[X]) ^ (n + (j : ℕ)))
  simpa using this

private theorem asm_prod_Ioi_fin_congr {R : Type*} [CommMonoid R] {N M : ℕ} (h : N = M)
    (f : ℕ → ℕ → R) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j = ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, f i j := by
  subst h
  rfl

private theorem asm_sq_eq (n : ℕ) : n ^ 2 = n + 2 * (n * (n - 1) / 2) := by
  rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

/-- The number of alternating sign matrices equals the Robbins product up to sign. -/
private theorem asm_card_eq_sign_mul (n : ℕ) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      (Fintype.card (ASMatrix n) : ℂ) = c * (robbinsProduct n : ℂ) := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hprim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hω3 : ω ^ 3 = 1 := hprim.pow_eq_one
  have h1 : ω ^ 2 + ω + 1 = 0 := by
    have hne : ω - 1 ≠ 0 := sub_ne_zero.mpr (hprim.ne_one (by norm_num))
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp this).resolve_left hne
  have hq : ω * ω ^ 2 = 1 := by linear_combination hω3
  have hω : ω + ω ^ 2 = -1 := by linear_combination h1
  obtain ⟨c, hc, hpoly⟩ := asm_poly_identity n ω hq hω
  obtain ⟨g1, hg1, hg1e⟩ := prod_X_pow_sub_X_pow (K := ℂ) (fun a : Fin (n + n) => (a : ℕ))
    Fin.val_strictMono
  obtain ⟨g2, hg2, hg2e⟩ := prod_X_pow_sub_X_pow (K := ℂ)
    (fun a : Fin (n + n) => robbinsExponent (a : ℕ)) (asm_strictMono_robbinsExponent n)
  have h := asm_cancel_eval hpoly hg1 hg2
  rw [hg1e, hg2e, asm_eval_partitionFn, partitionFn_one_one ω (ω ^ 2) hω n] at h
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_prod, eval_X, one_pow,
    Finset.prod_const_one, mul_one] at h
  -- the Robbins product identity, over `ℂ` and `Fin (n + n)`
  have hR := congrArg (fun r : ℚ => (r : ℂ)) (prod_robbinsExponent_sub n)
  simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat] at hR
  rw [asm_prod_Ioi_fin_congr (two_mul n) (fun i j : ℕ => ((robbinsExponent j : ℂ) -
      (robbinsExponent i : ℂ))),
    asm_prod_Ioi_fin_congr (two_mul n) (fun i j : ℕ => ((j : ℂ) - (i : ℂ)))] at hR
  set P := ∏ a : Fin (n + n), ∏ b ∈ Finset.Ioi a, (((b : ℕ) : ℂ) - ((a : ℕ) : ℂ)) with hPdef
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    rw [Finset.mem_Ioi] at hb
    exact sub_ne_zero.mpr (by exact_mod_cast Fin.val_injective.ne (ne_of_gt hb))
  rw [hR] at h
  have hγ : ω ^ 2 - (ω ^ 2) ^ 2 = -(ω - ω ^ 2) := by linear_combination (-ω) * hω3
  have ha2 : (ω - ω ^ 2) ^ 2 = -3 := by linear_combination (ω - 2) * hω3 + h1
  have ha : ω - ω ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at ha2
    norm_num at ha2
  set M' := n * (n - 1) / 2
  rw [hγ, neg_pow (ω - ω ^ 2), asm_sq_eq n, pow_add, pow_mul, ha2, neg_pow (3 : ℂ)] at h
  have hu : (-1) ^ n * (ω - ω ^ 2) ^ n * 3 ^ M' * P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ha))
      (pow_ne_zero _ (by norm_num))) hP
  have hcard : (-1) ^ M' * (Fintype.card (ASMatrix n) : ℂ) = c * (robbinsProduct n : ℂ) :=
    mul_right_cancel₀ hu (by linear_combination h)
  have hsq : ((-1 : ℂ) ^ M') * (-1) ^ M' = 1 := asmSign_mul_self (neg_one_pow_eq_or ℂ M')
  refine ⟨c * (-1) ^ M', asmSign_mul hc (neg_one_pow_eq_or ℂ M'), ?_⟩
  linear_combination (-1 : ℂ) ^ M' * hcard - (Fintype.card (ASMatrix n) : ℂ) * hsq

end MathlibExt.Combinatorics.AlternatingSignMatrix

namespace MathlibExt.Combinatorics.AlternatingSignMatrixWanted
namespace Combinatorics.AlternatingSignMatrix

open MathlibExt.Combinatorics.AlternatingSignMatrix

set_option linter.dupNamespace false in
/-- **Alternating sign matrix theorem.** For every natural number $n$, the number of
$n \times n$ alternating sign matrices equals the Robbins product
$\prod_{k=0}^{n-1} \frac{(3k+1)!}{(n+k)!}$.

Source: D. Zeilberger, *Proof of the alternating sign matrix conjecture*, Electron. J. Combin. 3
(1996), no. 2, R13; G. Kuperberg, *Another proof of the alternating-sign matrix conjecture*,
Int. Math. Res. Not. 1996, no. 3, 139–150. Knill, §168. Via leanprover/lean-eval@38361be,
problem `alternating_sign_matrix_count`. -/
theorem alternating_sign_matrix_count (n : ℕ) :
    (Nat.card (ASMatrix n) : ℚ) = robbinsProduct n := by
  have hRpos : 0 < robbinsProduct n := by
    unfold robbinsProduct
    exact Finset.prod_pos fun k _ =>
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  obtain ⟨c, hc, h⟩ := asm_card_eq_sign_mul n
  rw [Nat.card_eq_fintype_card]
  rw [← Rat.cast_natCast (α := ℂ)] at h
  rcases hc with rfl | rfl
  · rw [one_mul] at h
    exact Rat.cast_injective h
  · rw [neg_one_mul, ← Rat.cast_neg] at h
    have := Rat.cast_injective h
    have hnn : (0 : ℚ) ≤ (Fintype.card (ASMatrix n) : ℚ) := Nat.cast_nonneg _
    linarith

end Combinatorics.AlternatingSignMatrix

end MathlibExt.Combinatorics.AlternatingSignMatrixWanted
