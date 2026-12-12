/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The theorem statement is restated from Axiomatic-AI/AxQM, commit
2ccf167efca86eb5164f1df8cedb72b84626b479, `AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`.
Copyright (c) 2026 Axiomatic AI. Authors: Winston Yin, Frank Koppens.
Licensed under the Apache License, Version 2.0: https://www.apache.org/licenses/LICENSE-2.0.
See `WantedExt/Sources/AxQM.md` and the original compatibility module for the attribution notice.
The ATLAS restatement is preserved; the proof below is new.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-! # Uhlmann's theorem on Hermitian majorization -/

open Matrix

namespace MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

universe u w

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {𝕜 : Type w} [RCLike 𝕜]

private noncomputable abbrev realDiag (v : n → ℝ) : Matrix n n 𝕜 :=
  diagonal (RCLike.ofReal ∘ v)

private abbrev conjugate (U M : Matrix n n 𝕜) : Matrix n n 𝕜 := U * M * star U

private lemma conjugate_mul (U V M : Matrix n n 𝕜) :
    conjugate (U * V) M = conjugate U (conjugate V M) := by
  simp only [conjugate, star_mul, Matrix.mul_assoc]

private lemma conjugate_sum_smul {ι : Type*} [Fintype ι] (U : Matrix n n 𝕜)
    (p : ι → ℝ) (M : ι → Matrix n n 𝕜) :
    conjugate U (∑ j, p j • M j) = ∑ j, p j • conjugate U (M j) := by
  simp only [conjugate, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma unitary_star {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    star U ∈ unitaryGroup n 𝕜 := by
  rw [mem_unitaryGroup_iff, star_star]
  exact mem_unitaryGroup_iff'.mp hU

private lemma cancel_conjugation {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (M : Matrix n n 𝕜) : conjugate (star U) (conjugate U M) = M := by
  rw [← conjugate_mul, mem_unitaryGroup_iff'.mp hU]
  simp [conjugate]

private lemma realDiag_sum_smul {ι : Type*} [Fintype ι] (p : ι → ℝ) (v : ι → n → ℝ) :
    (realDiag (∑ a, p a • v a) : Matrix n n 𝕜) = ∑ a, p a • realDiag (v a) := by
  have hcast (z : ι → ℝ) : ((∑ a, p a * z a : ℝ) : 𝕜) = ∑ a, p a • (z a : 𝕜) := by
    change algebraMap ℝ 𝕜 (∑ a, p a * z a) = _
    simp only [map_sum, map_mul, Algebra.smul_def]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [realDiag, diagonal_apply_eq, Function.comp_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply] using
      hcast (fun a => v a i)
  · simp [realDiag, diagonal_apply, hij, Matrix.sum_apply, Matrix.smul_apply]

private lemma perm_entry (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix 𝕜 i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

private lemma perm_conjugate_diag (σ : Equiv.Perm n) (v : n → ℝ) :
    conjugate (σ.permMatrix 𝕜) (realDiag v) = realDiag (v ∘ σ) := by
  ext i j
  change (σ.permMatrix 𝕜 * realDiag v * star (σ.permMatrix 𝕜)) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, perm_entry]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst j
      simp [realDiag]
    · have hσ : σ j ≠ σ i := fun h => hij (σ.injective h.symm)
      simp [realDiag, diagonal_apply, hij, hσ]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private lemma perm_unitary (σ : Equiv.Perm n) : σ.permMatrix 𝕜 ∈ unitaryGroup n 𝕜 := by
  rw [mem_unitaryGroup_iff]
  simpa only [realDiag, Function.comp_apply, RCLike.ofReal_one, diagonal_one, conjugate,
    Matrix.mul_one] using (perm_conjugate_diag (𝕜 := 𝕜) σ (fun _ => 1))

private noncomputable abbrev squaredEntries (U : Matrix n n 𝕜) : Matrix n n ℝ :=
  Matrix.of fun i j => ‖U i j‖ ^ 2

private lemma re_mul_star (z : 𝕜) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_re] <;> norm_cast

-- Read the diagonal of `U * U*` and `U* * U` for the two sums, as in ATLAS's
-- Hoffman–Wielandt proof, here over an arbitrary `RCLike` field.
private lemma squaredEntries_mem {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    squaredEntries U ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  have hreOne : RCLike.re (1 : 𝕜) = 1 := by
    rw [← RCLike.ofReal_one, RCLike.ofReal_re]
  refine ⟨fun i j => sq_nonneg ‖U i j‖, ?_, ?_⟩
  · intro i
    have h := congrArg (fun M : Matrix n n 𝕜 => RCLike.re (M i i))
      (mem_unitaryGroup_iff.mp hU)
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, map_sum, hreOne,
      re_mul_star, squaredEntries, Matrix.of_apply] using h
  · intro j
    have h := congrArg (fun M : Matrix n n 𝕜 => RCLike.re (M j j))
      (mem_unitaryGroup_iff'.mp hU)
    have hre (z : 𝕜) : RCLike.re (star z * z) = ‖z‖ ^ 2 :=
      (congrArg RCLike.re (mul_comm (star z) z)).trans (re_mul_star z)
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, map_sum, hreOne,
      hre, squaredEntries, Matrix.of_apply] using h

private lemma diagonal_of_conjugate (U : Matrix n n 𝕜) (v : n → ℝ) (i : n) :
    RCLike.re (conjugate U (realDiag v) i i) = (squaredEntries U *ᵥ v) i := by
  change RCLike.re ((U * realDiag v * star U) i i) = ∑ j, ‖U i j‖ ^ 2 * v j
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply,
    mul_comm (U i j), mul_assoc, RCLike.re_ofReal_mul, re_mul_star, mul_comm]

private lemma mix_mem_doublyStochastic {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) (D : ι → Matrix n n ℝ)
    (hD : ∀ j, D j ∈ doublyStochastic ℝ n) : (∑ j, p j • D j) ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  have hentry (i k : n) : (∑ j, p j • D j) i k = ∑ j, p j * D j i k := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun i k => ?_, fun i => ?_, fun k => ?_⟩
  · rw [hentry]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (nonneg_of_mem_doublyStochastic (hD j))
  · simp_rw [hentry]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun j => sum_row_of_mem_doublyStochastic (hD j) i, mul_one]
    exact hsum
  · simp_rw [hentry]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun j => sum_col_of_mem_doublyStochastic (hD j) k, mul_one]
    exact hsum

@[expose] public section

/-- **Uhlmann's majorization theorem** (Nielsen and Chuang, Theorem 12.13). Let `H` and `K` be
Hermitian matrices on the same finite index type `n` with decidable equality, over `RCLike`
scalars (for example `ℝ` or `ℂ`). Their eigenvalues are real and listed with multiplicities. The
eigenvalues of `H` are majorized by those of `K` if and only if `H` is a finite convex combination
of unitary conjugates of `K`, `H = ∑ⱼ pⱼ Uⱼ K Uⱼ†`, with `pⱼ ≥ 0` and `∑ⱼ pⱼ = 1`.

Majorization here means equal total eigenvalue sums and, for every subset of indices of `H`, a
subset of the same size for `K` with at least as large an eigenvalue sum. This is AxQM's `Majorize`
condition; no ordering of the eigenvalue lists is required. Neither positivity nor trace one is
assumed, and the index type may be empty.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 12.13; restated
from Axiomatic AI's AxQM `Matrix.IsHermitian.majorize_iff_exists_sum_smul_unitary_conj`
(`AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`, Axiomatic-AI/AxQM@2ccf167,
Apache-2.0). -/
public theorem majorize_iff_exists_sum_smul_unitary_conj {𝕜 : Type w} [RCLike 𝕜]
    {H K : Matrix n n 𝕜} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((∑ i, hH.eigenvalues i = ∑ i, hK.eigenvalues i) ∧
      ∀ s : Finset n, ∃ t : Finset n, t.card = s.card ∧
        ∑ i ∈ s, hH.eigenvalues i ≤ ∑ i ∈ t, hK.eigenvalues i) ↔
      ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix n n 𝕜),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup n 𝕜) ∧
          H = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  classical
  let A : Matrix n n 𝕜 := hH.eigenvectorUnitary
  let B : Matrix n n 𝕜 := hK.eigenvectorUnitary
  let x := hH.eigenvalues
  let y := hK.eigenvalues
  have hA : A ∈ unitaryGroup n 𝕜 := hH.eigenvectorUnitary.property
  have hB : B ∈ unitaryGroup n 𝕜 := hK.eigenvectorUnitary.property
  have hH' : H = conjugate A (realDiag x) := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hK' : K = conjugate B (realDiag y) := by
    conv_lhs => rw [hK.spectral_theorem]
    rfl
  constructor
  · intro h
    obtain ⟨p, hp, hp₁, hx⟩ := majorize_iff_exists_sum_perm.mp h
    have hx' : x = ∑ σ : Equiv.Perm n, p σ • (y ∘ σ) := by
      simpa only [Matrix.permMatrix_mulVec] using hx
    let e := (Fintype.equivFin (Equiv.Perm n)).symm
    let W (σ : Equiv.Perm n) : Matrix n n 𝕜 := A * σ.permMatrix 𝕜 * star B
    have hW (σ : Equiv.Perm n) : W σ ∈ unitaryGroup n 𝕜 :=
      (unitaryGroup n 𝕜).mul_mem ((unitaryGroup n 𝕜).mul_mem hA (perm_unitary σ)) (unitary_star hB)
    have hterm (σ : Equiv.Perm n) : conjugate (W σ) K = conjugate A (realDiag (y ∘ σ)) := by
      rw [hK']
      simp only [W, conjugate_mul, cancel_conjugation hB, perm_conjugate_diag]
    refine ⟨_, p ∘ e, W ∘ e, fun j => hp (e j), (Equiv.sum_comp e p).trans hp₁,
      fun j => hW (e j), ?_⟩
    simp only [Function.comp_apply, ← Matrix.star_eq_conjTranspose]
    change H = ∑ j, p (e j) • conjugate (W (e j)) K
    rw [Equiv.sum_comp e (fun σ => p σ • conjugate (W σ) K), hH']
    simp_rw [hterm]
    rw [← conjugate_sum_smul, ← realDiag_sum_smul, ← hx']
  · rintro ⟨k, p, U, hp, hp₁, hU, h⟩
    simp only [← Matrix.star_eq_conjTranspose] at h
    change H = ∑ j, p j • conjugate (U j) K at h
    let W (j : Fin k) := star A * U j * B
    have hW (j : Fin k) : W j ∈ unitaryGroup n 𝕜 :=
      (unitaryGroup n 𝕜).mul_mem ((unitaryGroup n 𝕜).mul_mem (unitary_star hA) (hU j)) hB
    have hM : realDiag x = ∑ j, p j • conjugate (W j) (realDiag y) := by
      calc
        _ = conjugate (star A) H := by rw [hH', cancel_conjugation hA]
        _ = _ := by rw [h, conjugate_sum_smul, hK']; simp only [W, conjugate_mul]
    let D := ∑ j, p j • squaredEntries (W j)
    have hD : D ∈ doublyStochastic ℝ n :=
      mix_mem_doublyStochastic p hp hp₁ _ fun j => squaredEntries_mem (hW j)
    have hx : x = D *ᵥ y := by
      funext i
      have hi := congrArg (fun M : Matrix n n 𝕜 => RCLike.re (M i i)) hM
      simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, RCLike.smul_re] at hi
      simp_rw [diagonal_of_conjugate] at hi
      simpa only [realDiag, diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_re,
        D, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using hi
    obtain ⟨w, hw, hw₁, hmix⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
    apply (majorize_iff_exists_sum_perm (x := x) (y := y)).mpr
    refine ⟨w, hw, hw₁, ?_⟩
    rw [hx, ← hmix, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]

end

end MathlibExt.LinearAlgebra.Matrix.MajorizationWanted
