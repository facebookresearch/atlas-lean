/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UhlmannMajorization
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def K : M₂ := !![2, 0; 0, 0]
private noncomputable def W : M₂ := !![0, Complex.I; Complex.I, 0]

private theorem kHermitian : K.IsHermitian := by
  change Kᴴ = K
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K, Matrix.conjTranspose_apply]

private theorem oneHermitian : (1 : M₂).IsHermitian := by
  change (1 : M₂)ᴴ = 1
  exact Matrix.conjTranspose_one

-- The imaginary phase matters: the transpose without conjugation would give `-1` here.
private theorem wUnitary : W ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.star_def] <;>
      ring_nf <;> norm_num [Complex.I_sq]

private theorem conjugateK : W * K * Wᴴ = !![0, 0; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W, K, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def] <;> ring_nf <;> norm_num [Complex.I_sq]

-- Mixing the spectrum `(2, 0)` with its phase-swapped copy gives `(1, 1)`.
private theorem identityMix :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → M₂),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup (Fin 2) ℂ) ∧
      (1 : M₂) = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  refine ⟨2, fun _ => 1 / 2, ![1, W], fun _ => by norm_num,
    by norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact (unitaryGroup (Fin 2) ℂ).one_mem
    · exact wUnitary
  · rw [Fin.sum_univ_two]
    change (1 : M₂) = (1 / 2 : ℝ) • (1 * K * (1 : M₂)ᴴ) + (1 / 2 : ℝ) • (W * K * Wᴴ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, conjugateK]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, Matrix.add_apply, Matrix.smul_apply, Algebra.smul_def]

example (s : Finset (Fin 2)) :
    ∃ t : Finset (Fin 2), t.card = s.card ∧
      ∑ i ∈ s, oneHermitian.eigenvalues i ≤ ∑ i ∈ t, kHermitian.eigenvalues i :=
  ((majorize_iff_exists_sum_smul_unitary_conj oneHermitian kHermitian).mpr identityMix).2 s

-- Scale `diag(2, 0)` by `25/2` so both spectra are integral while the squared
-- unitary entries are still `9/25` and `16/25`. Both spectra are simple.
private noncomputable abbrev fracDiag (a b : ℝ) : M₂ :=
  diagonal fun i : Fin 2 => ((![a, b] : Fin 2 → ℝ) i : ℂ)

private theorem fracDiagHermitian (a b : ℝ) : (fracDiag a b).IsHermitian := by
  change (fracDiag a b)ᴴ = fracDiag a b
  ext i j
  by_cases hij : i = j
  · subst j
    simp [fracDiag, Matrix.conjTranspose_apply, Complex.star_def]
  · simp [fracDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]

private noncomputable def fracU : M₂ :=
  !![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I;
    (4 / 5 : ℂ) * Complex.I, (3 / 5 : ℂ)]

private theorem fracUnitary : fracU ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fracU, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.star_def] <;>
      ring_nf <;> norm_num [Complex.I_sq]

private theorem fracUnitaryAdj : fracUᴴ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  change star fracU * star (star fracU) = 1
  rw [star_star]
  exact mem_unitaryGroup_iff'.mp fracUnitary

private theorem fracConjugate :
    fracU * fracDiag 25 0 * fracUᴴ = !![9, -12 * Complex.I; 12 * Complex.I, 16] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fracU, fracDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def] <;> ring_nf <;> norm_num [Complex.I_sq]

private theorem fracConjugateAdj :
    fracUᴴ * fracDiag 25 0 * (fracUᴴ)ᴴ = !![9, 12 * Complex.I; -12 * Complex.I, 16] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fracU, fracDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def] <;> ring_nf <;> norm_num [Complex.I_sq]

private abbrev FractionalMixture : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (V : Fin k → M₂),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, V j ∈ unitaryGroup (Fin 2) ℂ) ∧
    fracDiag 9 16 = ∑ j, p j • (V j * fracDiag 25 0 * (V j)ᴴ)

private theorem fractionalMixture : FractionalMixture := by
  refine ⟨2, fun _ => 1 / 2, ![fracU, fracUᴴ], fun _ => by norm_num,
    by norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact fracUnitary
    · exact fracUnitaryAdj
  · rw [Fin.sum_univ_two]
    change fracDiag 9 16 =
      (1 / 2 : ℝ) • (fracU * fracDiag 25 0 * fracUᴴ) +
        (1 / 2 : ℝ) • (fracUᴴ * fracDiag 25 0 * (fracUᴴ)ᴴ)
    rw [fracConjugate, fracConjugateAdj]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [fracDiag, Algebra.smul_def] <;> ring

private abbrev FractionalMajorization : Prop :=
  (∑ i, (fracDiagHermitian 9 16).eigenvalues i = ∑ i, (fracDiagHermitian 25 0).eigenvalues i) ∧
    ∀ s : Finset (Fin 2), ∃ t : Finset (Fin 2), t.card = s.card ∧
      ∑ i ∈ s, (fracDiagHermitian 9 16).eigenvalues i ≤
        ∑ i ∈ t, (fracDiagHermitian 25 0).eigenvalues i

-- This checks both parts of the reverse implication, including equality of the totals.
example : FractionalMajorization :=
  (majorize_iff_exists_sum_smul_unitary_conj (fracDiagHermitian 9 16)
    (fracDiagHermitian 25 0)).mpr fractionalMixture

private theorem fracDiag_eigenvalue_iff (a b x : ℝ) :
    (∃ i, (fracDiagHermitian a b).eigenvalues i = x) ↔ x = a ∨ x = b := by
  have hroot : (x : ℂ) ∈ (fracDiag a b).charpoly.roots ↔ x = a ∨ x = b := by
    rw [Polynomial.mem_roots ((fracDiag a b).charpoly_monic.ne_zero)]
    simp [fracDiag, Matrix.charpoly_diagonal, Fin.prod_univ_two, Polynomial.IsRoot.def,
      sub_eq_zero]
  rw [← hroot, (fracDiagHermitian a b).roots_charpoly_eq_eigenvalues]
  constructor
  · rintro ⟨i, rfl⟩
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  · intro hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hx
    change ((fracDiagHermitian a b).eigenvalues i : ℂ) = (x : ℂ) at hi
    exact ⟨i, by simpa using congrArg Complex.re hi⟩

private theorem fracDiag_eigenvalue_sum (a b : ℝ) :
    ∑ i, (fracDiagHermitian a b).eigenvalues i = a + b := by
  have h := congrArg RCLike.re (fracDiagHermitian a b).trace_eq_sum_eigenvalues
  simpa [fracDiag, Matrix.trace_diagonal, Fin.sum_univ_two, map_sum, RCLike.ofReal_re] using h.symm

-- Prove majorization without using either implication of Uhlmann's theorem or
-- any convention for the order in which the two eigenvalues are listed.
private theorem fractionalMajorization : FractionalMajorization := by
  have htotal :
      ∑ i, (fracDiagHermitian 9 16).eigenvalues i = ∑ i, (fracDiagHermitian 25 0).eigenvalues i := by
    rw [fracDiag_eigenvalue_sum, fracDiag_eigenvalue_sum]
    norm_num
  refine ⟨htotal, fun s => ?_⟩
  have hcard : s.card ≤ 2 := by simpa using s.card_le_univ
  have hs : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hs with hs | hs | hs
  · obtain rfl := Finset.card_eq_zero.mp hs
    exact ⟨∅, rfl, le_rfl⟩
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    obtain ⟨j, hj⟩ := (fracDiag_eigenvalue_iff 25 0 25).mpr (Or.inl rfl)
    refine ⟨{j}, by simp, ?_⟩
    rw [Finset.sum_singleton, Finset.sum_singleton, hj]
    rcases (fracDiag_eigenvalue_iff 9 16 _).mp ⟨i, rfl⟩ with hi | hi <;> rw [hi] <;> norm_num
  · obtain rfl := s.eq_univ_of_card (by simpa using hs)
    exact ⟨Finset.univ, rfl, htotal.le⟩

example : FractionalMixture :=
  (majorize_iff_exists_sum_smul_unitary_conj (fracDiagHermitian 9 16)
    (fracDiagHermitian 25 0)).mp fractionalMajorization

-- The forward statement allows an empty matrix index: the finite mixture still has total one.
example (H K : Matrix (Fin 0) (Fin 0) ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix (Fin 0) (Fin 0) ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup (Fin 0) ℝ) ∧
        H = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  apply (majorize_iff_exists_sum_smul_unitary_conj hH hK).mp
  refine ⟨by simp, fun s => ⟨s, rfl, ?_⟩⟩
  have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
  simp [hs]
