/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Eigenspace.MulComm
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius

/-!
# Block anti-diagonal nonnegative matrices

For an `m × n` matrix `L` and an `n × m` matrix `M`, the block anti-diagonal matrix
`fromBlocks 0 L M 0 = [[0, L], [M, 0]]` on `m ⊕ n` is the adjacency matrix of a bipartite directed
graph: an edge goes from `i : m` to `j : n` when `L i j > 0`, and from `j : n` to `i : m` when
`M j i > 0`. Its square is the block diagonal matrix `[[L M, 0], [0, M L]]`.

## Main results

* `Matrix.isIrreducible_fromBlocks_zero₁₁_zero₂₂_iff`: for nonnegative `L` and `M`,
  `[[0, L], [M, 0]]` is irreducible iff `L M` and `M L` are irreducible and every row of `L` and
  of `M` has a positive entry.
* `Matrix.spectralRadius_mul_comm`: for complex matrices `A` (`m × n`) and `B` (`n × m`),
  `ρ(A B) = ρ(B A)`.
* `Matrix.spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq`: `ρ([[0, A], [B, 0]])² = ρ(A B)` for complex
  `A` and `B`.
* `Matrix.exists_pos_eigenvector_mul_of_isIrreducible_fromBlocks_zero₁₁_zero₂₂`: if
  `[[0, L], [M, 0]]` is irreducible, then `L M` and `M L` have entrywise positive right and left
  eigenvectors for the eigenvalue `ρ([[0, L], [M, 0]])²`.

The auxiliary lemmas `Matrix.exists_pos_mulVec_pos_iff` and `Matrix.forall_pos_mulVec_pos_iff` say
that for nonnegative `L`, `L v` is entrywise positive for some entrywise positive `v` iff it is for
every such `v`, iff every row of `L` has a positive entry.

Here `ρ` is the spectral radius `spectralRadius ℂ`, the largest modulus of a complex eigenvalue, and
a real matrix is read as a complex one through `Matrix.map (algebraMap ℝ ℂ)`, as in
`MathlibExt.LinearAlgebra.Matrix.MMatrix`. Irreducibility is Mathlib's `Matrix.IsIrreducible`:
nonnegative entries and, for every pair of indices `i, j` (`i = j` included), a path of positive
length from `i` to `j` along positive entries.

## References

* A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group models for
  vector-borne diseases*, arXiv:1409.1470 (2014), Proposition 2.1, which states the irreducibility
  criterion, the spectral identity and the positive eigenvectors for square `L` and `M`; published
  in J. Math. Anal. Appl. 441 (2016) 723–743.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Powers -/

section Powers

variable [DecidableEq m] [DecidableEq n] {α : Type*} [Semiring α]

-- The even powers of `[[0, L], [M, 0]]` are block diagonal.
private theorem fromBlocks_zero₁₁_zero₂₂_pow_two_mul (L : Matrix m n α) (M : Matrix n m α) (k : ℕ) :
    fromBlocks 0 L M 0 ^ (2 * k) = fromBlocks ((L * M) ^ k) 0 0 ((M * L) ^ k) := by
  rw [pow_mul, sq, fromBlocks_multiply]
  simp [fromBlocks_diagonal_pow]

-- The odd powers of `[[0, L], [M, 0]]` are block anti-diagonal.
private theorem fromBlocks_zero₁₁_zero₂₂_pow_two_mul_add_one (L : Matrix m n α) (M : Matrix n m α)
    (k : ℕ) :
    fromBlocks 0 L M 0 ^ (2 * k + 1) =
      fromBlocks 0 (L * (M * L) ^ k) (M * (L * M) ^ k) 0 := by
  rw [pow_succ', fromBlocks_zero₁₁_zero₂₂_pow_two_mul, fromBlocks_multiply]
  simp

end Powers

/-! ### Irreducibility -/

section Irreducible

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Fintype m] [IsStrictOrderedRing R] in
-- Every row of an irreducible matrix has a positive entry: the first edge of a path of positive
-- length from the row's index to itself.
private theorem exists_pos_of_isIrreducible' {A : Matrix m m R} (hA : A.IsIrreducible) (i : m) :
    ∃ j, 0 < A i j := by
  let : Quiver m := Aᵀ.toQuiver
  obtain ⟨p, hp⟩ := hA.transpose.connected i i
  obtain ⟨c, p', e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons (p := p)).1 hp.ne'
  exact ⟨c, e.down⟩

omit [Fintype m] in
-- For nonnegative `L` and entrywise positive `v`, `(L v)_i > 0` iff row `i` of `L` has a
-- positive entry.
private theorem mulVec_apply_pos_iff {L : Matrix m n R} (hL : ∀ i j, 0 ≤ L i j) {v : n → R}
    (hv : ∀ j, 0 < v j) (i : m) : 0 < (L *ᵥ v) i ↔ ∃ j, 0 < L i j := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_pos_iff_of_nonneg fun j _ => mul_nonneg (hL i j) (hv j).le]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun j => mul_pos_iff_of_pos_right (hv j)

omit [Fintype m] in
-- For a nonnegative matrix `L`, some entrywise positive vector `v` has `L v` entrywise positive
-- iff every row of `L` has a positive entry.
theorem exists_pos_mulVec_pos_iff {L : Matrix m n R} (hL : ∀ i j, 0 ≤ L i j) :
    (∃ v : n → R, (∀ j, 0 < v j) ∧ ∀ i, 0 < (L *ᵥ v) i) ↔ ∀ i, ∃ j, 0 < L i j := by
  constructor
  · rintro ⟨v, hv, hLv⟩ i
    exact (mulVec_apply_pos_iff hL hv i).1 (hLv i)
  · intro h
    exact ⟨fun _ => 1, fun _ => one_pos, fun i => (mulVec_apply_pos_iff hL (fun _ => one_pos) i).2
      (h i)⟩

omit [Fintype m] in
-- For a nonnegative matrix `L`, every entrywise positive vector `v` has `L v` entrywise positive
-- iff every row of `L` has a positive entry.
theorem forall_pos_mulVec_pos_iff {L : Matrix m n R} (hL : ∀ i j, 0 ≤ L i j) :
    (∀ v : n → R, (∀ j, 0 < v j) → ∀ i, 0 < (L *ᵥ v) i) ↔ ∀ i, ∃ j, 0 < L i j := by
  constructor
  · intro h i
    exact (mulVec_apply_pos_iff hL (fun _ => one_pos) i).1 (h _ (fun _ => one_pos) i)
  · intro h v hv i
    exact (mulVec_apply_pos_iff hL hv i).2 (h i)

omit [Fintype m] in
-- The product of nonnegative matrices is nonnegative.
private theorem mul_apply_nonneg {L : Matrix m n R} {M : Matrix n m R} (hL : ∀ i j, 0 ≤ L i j)
    (hM : ∀ i j, 0 ≤ M i j) (i i' : m) : 0 ≤ (L * M) i i' :=
  Finset.sum_nonneg fun l _ => mul_nonneg (hL i l) (hM l i')

omit [Fintype m] in
-- If `L i j₀ > 0` and `N j₀ j > 0` for a nonnegative `L` and `N`, then `(L N) i j > 0`.
private theorem mul_apply_pos {L : Matrix m n R} {N : Matrix n n R} (hL : ∀ i j, 0 ≤ L i j)
    (hN : ∀ i j, 0 ≤ N i j) {i : m} {j₀ j : n} (h₁ : 0 < L i j₀) (h₂ : 0 < N j₀ j) :
    0 < (L * N) i j :=
  (mul_pos h₁ h₂).trans_le (Finset.single_le_sum (f := fun l => L i l * N l j)
    (fun l _ => mul_nonneg (hL i l) (hN l j)) (Finset.mem_univ j₀))

/-- **Irreducibility of a block anti-diagonal nonnegative matrix.** Let `m` and `n` be finite index
sets, and let `L` be an `m × n` and `M` an `n × m` matrix with nonnegative entries in a linearly
ordered ring such as `ℝ`. Then the matrix `[[0, L], [M, 0]]` on `m ⊕ n` is irreducible iff the
products `L M` and `M L` are irreducible and every row of `L` and every row of `M` has a positive
entry. Irreducibility is Mathlib's `Matrix.IsIrreducible`: nonnegative entries and, for all
indices `i, j` (`i = j` included), a path of positive length from `i` to `j` along positive
entries. For square `L` and `M` this is the irreducibility criterion of Iggidr, Sallet and Souza
(arXiv:1409.1470, Proposition 2.1), stated there with `L v` and `M v` entrywise positive for some
entrywise positive vector `v`. -/
theorem isIrreducible_fromBlocks_zero₁₁_zero₂₂_iff {L : Matrix m n R} {M : Matrix n m R}
    (hL : ∀ i j, 0 ≤ L i j) (hM : ∀ i j, 0 ≤ M i j) :
    (fromBlocks 0 L M 0).IsIrreducible ↔
      (L * M).IsIrreducible ∧ (M * L).IsIrreducible ∧ (∀ i, ∃ j, 0 < L i j) ∧
        ∀ j, ∃ i, 0 < M j i := by
  classical
  have hB : ∀ p q, 0 ≤ fromBlocks 0 L M 0 p q := by
    rintro (i | j) (i' | j') <;> simp [hL, hM]
  have hLM := mul_apply_nonneg hL hM
  have hML := mul_apply_nonneg hM hL
  constructor
  · intro h
    have hpow := (isIrreducible_iff_exists_pow_pos hB).1 h
    refine ⟨(isIrreducible_iff_exists_pow_pos hLM).2 fun i i' => ?_,
      (isIrreducible_iff_exists_pow_pos hML).2 fun j j' => ?_, fun i => ?_, fun j => ?_⟩
    · obtain ⟨k, hk, hpos⟩ := hpow (Sum.inl i) (Sum.inl i')
      obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' k
      · rw [fromBlocks_zero₁₁_zero₂₂_pow_two_mul, fromBlocks_apply₁₁] at hpos
        exact ⟨a, by omega, hpos⟩
      · rw [fromBlocks_zero₁₁_zero₂₂_pow_two_mul_add_one, fromBlocks_apply₁₁] at hpos
        exact absurd hpos (lt_irrefl 0)
    · obtain ⟨k, hk, hpos⟩ := hpow (Sum.inr j) (Sum.inr j')
      obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' k
      · rw [fromBlocks_zero₁₁_zero₂₂_pow_two_mul, fromBlocks_apply₂₂] at hpos
        exact ⟨a, by omega, hpos⟩
      · rw [fromBlocks_zero₁₁_zero₂₂_pow_two_mul_add_one, fromBlocks_apply₂₂] at hpos
        exact absurd hpos (lt_irrefl 0)
    · obtain ⟨q, hq⟩ := exists_pos_of_isIrreducible' h (Sum.inl i)
      rcases q with i' | j
      · exact absurd hq (by simp)
      · exact ⟨j, by simpa using hq⟩
    · obtain ⟨q, hq⟩ := exists_pos_of_isIrreducible' h (Sum.inr j)
      rcases q with i | j'
      · exact ⟨i, by simpa using hq⟩
      · exact absurd hq (by simp)
  · rintro ⟨hLMi, hMLi, hLrow, hMrow⟩
    have hLMp := (isIrreducible_iff_exists_pow_pos hLM).1 hLMi
    have hMLp := (isIrreducible_iff_exists_pow_pos hML).1 hMLi
    refine (isIrreducible_iff_exists_pow_pos hB).2 ?_
    rintro (i | j) (i' | j')
    · obtain ⟨a, ha, hpos⟩ := hLMp i i'
      refine ⟨2 * a, by omega, ?_⟩
      rwa [fromBlocks_zero₁₁_zero₂₂_pow_two_mul, fromBlocks_apply₁₁]
    · obtain ⟨j₀, hj₀⟩ := hLrow i
      obtain ⟨a, -, hpos⟩ := hMLp j₀ j'
      refine ⟨2 * a + 1, by omega, ?_⟩
      rw [fromBlocks_zero₁₁_zero₂₂_pow_two_mul_add_one, fromBlocks_apply₁₂]
      exact mul_apply_pos hL (pow_apply_nonneg hML a) hj₀ hpos
    · obtain ⟨i₀, hi₀⟩ := hMrow j
      obtain ⟨a, -, hpos⟩ := hLMp i₀ i'
      refine ⟨2 * a + 1, by omega, ?_⟩
      rw [fromBlocks_zero₁₁_zero₂₂_pow_two_mul_add_one, fromBlocks_apply₂₁]
      exact mul_apply_pos hM (pow_apply_nonneg hLM a) hi₀ hpos
    · obtain ⟨a, ha, hpos⟩ := hMLp j j'
      refine ⟨2 * a, by omega, ?_⟩
      rwa [fromBlocks_zero₁₁_zero₂₂_pow_two_mul, fromBlocks_apply₂₂]

end Irreducible

/-! ### Spectral radius -/

section SpectralRadius

-- `A B` and `B A` have the same nonzero eigenvalues
-- (`MathlibExt.LinearAlgebra.Eigenspace.MulComm.Matrix.hasEigenvalue_mul_iff`), so the same
-- quasispectrum.
private theorem quasispectrum_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    quasispectrum ℂ (A * B) = quasispectrum ℂ (B * A) := by
  classical
  have key : ∀ μ : ℂ, μ ≠ 0 → (μ ∈ spectrum ℂ (A * B) ↔ μ ∈ spectrum ℂ (B * A)) := by
    intro μ hμ
    rw [← spectrum_toLin', ← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum,
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact MathlibExt.LinearAlgebra.Eigenspace.MulComm.Matrix.hasEigenvalue_mul_iff A B hμ
  ext μ
  rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, Set.mem_union,
    Set.mem_union, Set.mem_singleton_iff]
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [key μ hμ]

/-- **Equal spectral radii of the products AB and BA.** Let `m` and `n` be finite index sets, `A`
an `m × n` and `B` an `n × m` complex matrix. The square matrices `A B` and `B A` have the same
spectral radius, the largest modulus of a complex eigenvalue (`0` for an empty matrix): they have
the same nonzero eigenvalues. -/
theorem spectralRadius_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    spectralRadius ℂ (A * B) = spectralRadius ℂ (B * A) := by
  unfold spectralRadius
  rw [quasispectrum_mul_comm]

/-- **Spectral radius of a block anti-diagonal matrix.** Let `m` and `n` be finite index sets, `A`
an `m × n` and `B` an `n × m` complex matrix. The spectral radius `ρ` (the largest modulus of a
complex eigenvalue, `0` for an empty matrix) of `[[0, A], [B, 0]]` on `m ⊕ n` satisfies
`ρ([[0, A], [B, 0]])² = ρ(A B)`. Iggidr, Sallet and Souza (arXiv:1409.1470, Proposition 2.1) state
it for square nonnegative `A` and `B` with `[[0, A], [B, 0]]` irreducible. -/
theorem spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    spectralRadius ℂ (fromBlocks 0 A B 0) ^ 2 = spectralRadius ℂ (A * B) := by
  classical
  have hsq : fromBlocks 0 A B 0 ^ 2 = fromBlocks (A * B) 0 0 (B * A) := by
    simpa using fromBlocks_zero₁₁_zero₂₂_pow_two_mul A B 1
  have hσ : spectrum ℂ (fromBlocks 0 A B 0 ^ 2) = spectrum ℂ (A * B) ∪ spectrum ℂ (B * A) := by
    ext μ
    rw [hsq, Set.mem_union, mem_spectrum_iff_isRoot_charpoly, charpoly_fromBlocks_zero₁₂,
      mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  have h1 : spectralRadius ℂ (fromBlocks 0 A B 0) ^ 2 =
      spectralRadius ℂ (fromBlocks 0 A B 0 ^ 2) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      spectrum.map_pow_of_pos _ two_pos, ENNReal.iSup₂_pow_of_ne_zero _ two_ne_zero, iSup_image]
    simp [ENNReal.coe_pow]
  rw [h1, spectralRadius_eq_of_unital, hσ, iSup_union, ← spectralRadius_eq_of_unital,
    ← spectralRadius_eq_of_unital, ← spectralRadius_mul_comm, sup_idem]

end SpectralRadius

/-! ### Positive eigenvectors -/

section Eigenvector

-- The spectral radius of a nonnegative matrix with a Perron–Frobenius pair `(r, v)`, as
-- `Matrix.IsIrreducible.perron_frobenius` gives it, is `r`.
private theorem spectralRadius_eq_of_perron [DecidableEq m] [Nonempty m] {K : Matrix m m ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {r : ℝ} {v : m → ℝ} (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (hKv : K *ᵥ v = r • v)
    (hbound : ∀ μ : ℂ, (μ • (1 : Matrix m m ℂ) - K.map Complex.ofReal).det = 0 → ‖μ‖ ≤ r) :
    spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) = ENNReal.ofReal r := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
    rcases hμ with hμ | rfl
    · rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Algebra.algebraMap_eq_smul_one] at hμ
      have h1 : ‖μ‖₊ ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.le, coe_nnNorm]
        exact hbound μ hμ
      exact ENNReal.coe_le_coe.2 h1
    · simp
  · exact le_spectralRadius_of_smul_le_mulVec hK (fun i => (hv i).le)
      (fun h0 => (hv (Classical.arbitrary m)).ne' (by simp [h0])) hr.le hKv.ge

-- If `[[0, L], [M, 0]]` is irreducible with spectral radius `ρ`, then `L M` and `M L` have
-- entrywise positive right eigenvectors for `ρ²`: the two halves of its Perron vector.
private theorem exists_pos_eigenvector_mul_right {L : Matrix m n ℝ} {M : Matrix n m ℝ}
    (h : (fromBlocks 0 L M 0).IsIrreducible) :
    (∃ x : m → ℝ, (∀ i, 0 < x i) ∧ (L * M) *ᵥ x =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • x) ∧
    ∃ y : n → ℝ, (∀ j, 0 < y j) ∧ (M * L) *ᵥ y =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • y := by
  classical
  rcases isEmpty_or_nonempty (m ⊕ n) with hE | hN
  · exact ⟨⟨fun _ => 1, fun _ => one_pos, funext fun i => isEmptyElim (Sum.inl i : m ⊕ n)⟩,
      ⟨fun _ => 1, fun _ => one_pos, funext fun j => isEmptyElim (Sum.inr j : m ⊕ n)⟩⟩
  obtain ⟨r, w, hr, hw, hBw, hbound⟩ := h.perron_frobenius
  rw [spectralRadius_eq_of_perron h.nonneg hr hw hBw hbound, ENNReal.toReal_ofReal hr.le]
  rw [fromBlocks_mulVec] at hBw
  have hu : L *ᵥ (w ∘ Sum.inr) = r • (w ∘ Sum.inl) := by
    funext i
    simpa using congrFun hBw (Sum.inl i)
  have hv : M *ᵥ (w ∘ Sum.inl) = r • (w ∘ Sum.inr) := by
    funext j
    simpa using congrFun hBw (Sum.inr j)
  refine ⟨⟨w ∘ Sum.inl, fun i => hw _, ?_⟩, ⟨w ∘ Sum.inr, fun j => hw _, ?_⟩⟩
  · rw [← mulVec_mulVec, hv, mulVec_smul, hu, smul_smul, sq]
  · rw [← mulVec_mulVec, hu, mulVec_smul, hv, smul_smul, sq]

/-- **Positive eigenvectors of the block products of a block anti-diagonal matrix.** Let `m` and
`n` be finite index sets, `L` an `m × n` and `M` an `n × m` real matrix such that
`[[0, L], [M, 0]]` on `m ⊕ n` is irreducible (Mathlib's `Matrix.IsIrreducible`: nonnegative
entries and, for all indices `i, j`, `i = j` included, a path of positive length from `i` to `j`
along positive entries). Let `ρ` be the spectral radius of `[[0, L], [M, 0]]`, the largest modulus
of a complex eigenvalue (`0` for an empty matrix), a finite nonnegative real number. Then there are
vectors `x, y : m → ℝ` with all entries positive such that `(L M) x = ρ² x` and
`yᵀ (L M) = ρ² yᵀ`, and likewise vectors indexed by `n` for `M L`. For square `L` and `M` this is
the last claim of Proposition 2.1 of Iggidr, Sallet and Souza (arXiv:1409.1470). -/
theorem exists_pos_eigenvector_mul_of_isIrreducible_fromBlocks_zero₁₁_zero₂₂ {L : Matrix m n ℝ}
    {M : Matrix n m ℝ} (h : (fromBlocks 0 L M 0).IsIrreducible) :
    (∃ x : m → ℝ, (∀ i, 0 < x i) ∧ (L * M) *ᵥ x =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • x) ∧
    (∃ y : m → ℝ, (∀ i, 0 < y i) ∧ y ᵥ* (L * M) =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • y) ∧
    (∃ x : n → ℝ, (∀ j, 0 < x j) ∧ (M * L) *ᵥ x =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • x) ∧
    ∃ y : n → ℝ, (∀ j, 0 < y j) ∧ y ᵥ* (M * L) =
      (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • y := by
  classical
  have hT : fromBlocks 0 Mᵀ Lᵀ 0 = (fromBlocks 0 L M 0)ᵀ := by
    rw [fromBlocks_transpose, transpose_zero, transpose_zero]
  have hρ : spectralRadius ℂ ((fromBlocks 0 Mᵀ Lᵀ 0).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ)) := by
    rw [hT, transpose_map, spectralRadius_transpose]
  obtain ⟨⟨x, hx, hLMx⟩, ⟨y, hy, hMLy⟩⟩ := exists_pos_eigenvector_mul_right h
  obtain ⟨⟨x', hx', hLMx'⟩, ⟨y', hy', hMLy'⟩⟩ :=
    exists_pos_eigenvector_mul_right (L := Mᵀ) (M := Lᵀ) (by rw [hT]; exact h.transpose)
  rw [hρ, ← transpose_mul, mulVec_transpose] at hLMx' hMLy'
  exact ⟨⟨x, hx, hLMx⟩, ⟨x', hx', hLMx'⟩, ⟨y, hy, hMLy⟩, ⟨y', hy', hMLy'⟩⟩

end Eigenvector

end Matrix
