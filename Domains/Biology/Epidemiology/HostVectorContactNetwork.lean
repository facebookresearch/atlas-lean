/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Irreducibility of the bipartite host–vector contact network

In a multigroup vector-borne disease model with `n` host groups and `n` vector groups, indexed by
a finite set `ι`, a nonnegative matrix `L` records the infection of hosts by vectors (`L i j > 0`
when vectors of group `j` infect hosts of group `i`) and a nonnegative matrix `M` the infection of
vectors by hosts. The host–vector contact network is the directed graph of the block matrix
`𝓜 = [[0, L], [M, 0]]` on the host and vector nodes `ι ⊕ ι`, with an edge from node `p` to node
`q` when `𝓜 p q > 0` (Iggidr, Sallet and Souza, Definition 2.1). Irreducibility of `𝓜`, in the
sense of Mathlib's `Matrix.IsIrreducible`, says that the network is strongly connected: for all
nodes `p, q`, `p = q` included, there is a path of positive length from `p` to `q`.

## Main result

* `contactNetwork_irreducibility`: for nonnegative `L` and `M` with `n ≥ 1`, `𝓜` is irreducible
  iff `L M` and `M L` are irreducible and `L v`, `M v` are entrywise positive for some entrywise
  positive `v`; that condition holds for some such `v` iff for every such `v`, iff no row of `L`
  or of `M` vanishes; when `𝓜` is irreducible, `ρ(𝓜)² = ρ(L M) = ρ(M L)` and `L M` and `M L`
  have entrywise positive right and left eigenvectors for the eigenvalue `ρ(𝓜)²`
  (Proposition 2.1); and, by the examples of Remark 2.3, irreducibility of `L` or `M` alone
  neither implies nor follows from that of `𝓜`: `[[0, C], [C, 0]]` for `C = [[0, 1], [1, 0]]`
  splits into two disjoint host–vector cycles.

The proofs apply the general results of `MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal` to
`m = n = ι`. Irreducibility is Mathlib's `Matrix.IsIrreducible`, and `ρ` is the spectral radius
`spectralRadius ℂ` of a real matrix read as a complex one, as there.

## References

* A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group models for
  vector-borne diseases*, arXiv:1409.1470 (2014), Section 2.3: Definition 2.1, Proposition 2.1
  and Remark 2.3. Published in J. Math. Anal. Appl. 441 (2016) 723–743.
-/

@[expose] public section

open Matrix

namespace Domains.Biology.Epidemiology.HostVectorContactNetwork

variable {ι : Type*} [Fintype ι]

/-! ### The examples of Remark 2.3 -/

-- A `2 × 2` matrix with all entries positive is primitive, hence irreducible.
private theorem isIrreducible_of_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 < A i j) :
    A.IsIrreducible :=
  IsPrimitive.isIrreducible ⟨fun i j => (hA i j).le, 1, one_pos, by simpa using hA⟩

-- `C = [[0, 1], [1, 0]]` is irreducible.
private theorem isIrreducible_C : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := by
  have hC : ∀ i j, 0 ≤ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  rw [isIrreducible_iff_exists_pow_pos hC]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, two_pos, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨2, two_pos, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

-- `[[0, C], [C, 0]]` is reducible: `C C = 1`, and the `2 × 2` identity matrix is reducible.
private theorem not_isIrreducible_fromBlocks_C :
    ¬ (fromBlocks 0 !![0, 1; 1, 0] !![0, 1; 1, 0] 0 :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).IsIrreducible := by
  have hC : ∀ i j, 0 ≤ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hCC : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  intro h
  have h1 := ((isIrreducible_fromBlocks_zero₁₁_zero₂₂_iff hC hC).1 h).1
  rw [hCC] at h1
  obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_pow_pos h1.nonneg).1 h1 0 1
  simp at hk

-- The positive entries of `[[0, C], [C, 0]]` are exactly those of the two disjoint host–vector
-- cycles `h₀ → v₁ → h₀` and `h₁ → v₀ → h₁`, where `hᵢ = Sum.inl i` and `vⱼ = Sum.inr j`.
private theorem pos_fromBlocks_C_iff (p q : Fin 2 ⊕ Fin 2) :
    0 < (fromBlocks 0 !![0, 1; 1, 0] !![0, 1; 1, 0] 0 :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) p q ↔
      (p = Sum.inl 0 ∧ q = Sum.inr 1) ∨ (p = Sum.inr 1 ∧ q = Sum.inl 0) ∨
        (p = Sum.inl 1 ∧ q = Sum.inr 0) ∨ (p = Sum.inr 0 ∧ q = Sum.inl 1) := by
  rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;> simp

-- `D = [[1, 0], [1, 1]]` is reducible: every power of `D` is lower triangular.
private theorem not_isIrreducible_D :
    ¬ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := by
  have hD : ∀ k : ℕ, ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 1 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
  intro h
  obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_pow_pos h.nonneg).1 h 0 1
  rw [hD k] at hk
  exact lt_irrefl 0 hk

-- `Dᵀ` is reducible too, as irreducibility is invariant under transposition.
private theorem not_isIrreducible_D_transpose :
    ¬ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.IsIrreducible := by
  rw [isIrreducible_transpose_iff]
  exact not_isIrreducible_D

-- `[[0, Dᵀ], [D, 0]]` is irreducible: `Dᵀ D = [[2, 1], [1, 1]]` and `D Dᵀ = [[1, 1], [1, 2]]` are
-- positive, and no row of `D` or `Dᵀ` vanishes.
private theorem isIrreducible_fromBlocks_D :
    (fromBlocks 0 !![1, 0; 1, 1]ᵀ !![1, 0; 1, 1] 0 :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).IsIrreducible := by
  have hD : ∀ i j, 0 ≤ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hDT : ∀ i j, 0 ≤ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ i j := fun i j => hD j i
  refine (isIrreducible_fromBlocks_zero₁₁_zero₂₂_iff hDT hD).2 ⟨isIrreducible_of_pos fun i j => ?_,
    isIrreducible_of_pos fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · exact ⟨1, by fin_cases i <;> simp⟩
  · exact ⟨0, by fin_cases i <;> simp⟩

/-! ### The proposition -/

-- For nonnegative `L` and entrywise positive `v`, `(L v)_i > 0` iff row `i` of `L` has a
-- positive entry.
private theorem mulVec_apply_pos_iff {L : Matrix ι ι ℝ} (hL : ∀ i j, 0 ≤ L i j) {v : ι → ℝ}
    (hv : ∀ j, 0 < v j) (i : ι) : 0 < (L *ᵥ v) i ↔ ∃ j, 0 < L i j := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_pos_iff_of_nonneg fun j _ => mul_nonneg (hL i j) (hv j).le]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun j => mul_pos_iff_of_pos_right (hv j)

omit [Fintype ι] in
-- For a nonnegative matrix, a row has a positive entry iff it does not vanish.
private theorem exists_pos_iff_ne_zero {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : ι) :
    (∃ j, 0 < A i j) ↔ A i ≠ 0 := by
  refine ⟨fun ⟨j, hj⟩ h0 => hj.ne' (congrFun h0 j), fun h => ?_⟩
  by_contra hcon
  push Not at hcon
  exact h (funext fun j => le_antisymm (hcon j) (hA i j))

/-- **Irreducibility of the bipartite host–vector contact network.** Let `ι` index `n ≥ 1` host
groups and as many vector groups, let `L` and `M` be real `ι × ι` matrices with nonnegative
entries (`L` records the infection of hosts by vectors, `M` that of vectors by hosts), and let
`𝓜 = [[0, L], [M, 0]]` on the host nodes `hᵢ = Sum.inl i` and vector nodes `vᵢ = Sum.inr i`
(`i : ι`), whose directed graph, with an edge from `p` to `q` when `𝓜 p q > 0`, is the host–vector
contact network. A matrix is irreducible in the sense of Mathlib's `Matrix.IsIrreducible`: its
entries are nonnegative and for all indices `p, q` (`p = q` included) there is a path of positive
length from `p` to `q` along positive entries. The spectral radius `ρ` of a real matrix is the
largest modulus of its complex eigenvalues, a finite nonnegative real number. Then:

1. `𝓜` is irreducible iff both `L M` and `M L` are irreducible and there is a vector `v` with all
   entries positive such that `L v` and `M v` have all entries positive;
2. such a `v` exists iff every vector `v` with all entries positive has `L v` and `M v` with all
   entries positive, iff no row of `L` or of `M` vanishes;
3. if `𝓜` is irreducible, then `ρ(𝓜)² = ρ(L M) = ρ(M L)`, and each of `L M` and `M L` has a right
   and a left eigenvector with all entries positive for the eigenvalue `ρ(𝓜)²`;
4. for `C = [[0, 1], [1, 0]]` and `D = [[1, 0], [1, 1]]` (indexed by `Fin 2`), `C` is irreducible
   but `[[0, C], [C, 0]]` is not: its positive entries are exactly those from `h₀` to `v₁`, `v₁` to
   `h₀`, `h₁` to `v₀` and `v₀` to `h₁`, so its network splits into the two disjoint host–vector
   cycles `h₀ → v₁ → h₀` and `h₁ → v₀ → h₁`; while neither `D` nor `Dᵀ` is irreducible but
   `[[0, Dᵀ], [D, 0]]` is. So irreducibility of `L` or `M` alone neither implies nor follows from
   that of `𝓜`.

Source: A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group models for
vector-borne diseases*, arXiv:1409.1470 (2014), Section 2.3: the contact network is Definition 2.1,
items 1 and 3 and the equivalence of some and every `v` in item 2 are Proposition 2.1, and the
claims of item 4 that `C` and `[[0, Dᵀ], [D, 0]]` are irreducible and `D` and `[[0, C], [C, 0]]`
are not are Remark 2.3; published in J. Math. Anal. Appl. 441 (2016) 723–743. -/
theorem contactNetwork_irreducibility [Nonempty ι] {L M : Matrix ι ι ℝ}
    (hL : ∀ i j, 0 ≤ L i j) (hM : ∀ i j, 0 ≤ M i j) :
    ((fromBlocks 0 L M 0).IsIrreducible ↔
        ((L * M).IsIrreducible ∧ (M * L).IsIrreducible) ∧
          ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < (L *ᵥ v) i) ∧ ∀ i, 0 < (M *ᵥ v) i) ∧
    ((∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < (L *ᵥ v) i) ∧ ∀ i, 0 < (M *ᵥ v) i) ↔
        ∀ v : ι → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < (L *ᵥ v) i) ∧ ∀ i, 0 < (M *ᵥ v) i) ∧
    ((∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < (L *ᵥ v) i) ∧ ∀ i, 0 < (M *ᵥ v) i) ↔
        (∀ i, L i ≠ 0) ∧ ∀ i, M i ≠ 0) ∧
    ((fromBlocks 0 L M 0).IsIrreducible →
      spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ)) ^ 2 =
          spectralRadius ℂ ((L * M).map (algebraMap ℝ ℂ)) ∧
        spectralRadius ℂ ((L * M).map (algebraMap ℝ ℂ)) =
          spectralRadius ℂ ((M * L).map (algebraMap ℝ ℂ)) ∧
        (∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ (L * M) *ᵥ x =
          (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • x) ∧
        (∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ y ᵥ* (L * M) =
          (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • y) ∧
        (∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ (M * L) *ᵥ x =
          (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • x) ∧
        ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ y ᵥ* (M * L) =
          (spectralRadius ℂ ((fromBlocks 0 L M 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • y) ∧
    ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible ∧
      ¬ (fromBlocks 0 !![0, 1; 1, 0] !![0, 1; 1, 0] 0 :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).IsIrreducible ∧
      ∀ p q, 0 < (fromBlocks 0 !![0, 1; 1, 0] !![0, 1; 1, 0] 0 :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) p q ↔
        (p = Sum.inl 0 ∧ q = Sum.inr 1) ∨ (p = Sum.inr 1 ∧ q = Sum.inl 0) ∨
          (p = Sum.inl 1 ∧ q = Sum.inr 0) ∨ (p = Sum.inr 0 ∧ q = Sum.inl 1)) ∧
    (¬ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible ∧
      ¬ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.IsIrreducible ∧
      (fromBlocks 0 !![1, 0; 1, 1]ᵀ !![1, 0; 1, 1] 0 :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).IsIrreducible) := by
  have hone : ∀ j : ι, (0 : ℝ) < (fun _ => 1 : ι → ℝ) j := fun _ => one_pos
  have hrows : (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < (L *ᵥ v) i) ∧ ∀ i, 0 < (M *ᵥ v) i) ↔
      (∀ i, ∃ j, 0 < L i j) ∧ ∀ i, ∃ j, 0 < M i j := by
    constructor
    · rintro ⟨v, hv, hLv, hMv⟩
      exact ⟨fun i => (mulVec_apply_pos_iff hL hv i).1 (hLv i),
        fun i => (mulVec_apply_pos_iff hM hv i).1 (hMv i)⟩
    · rintro ⟨hLr, hMr⟩
      exact ⟨fun _ => 1, hone, fun i => (mulVec_apply_pos_iff hL hone i).2 (hLr i),
        fun i => (mulVec_apply_pos_iff hM hone i).2 (hMr i)⟩
  have hevery : (∀ v : ι → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < (L *ᵥ v) i) ∧ ∀ i, 0 < (M *ᵥ v) i) ↔
      (∀ i, ∃ j, 0 < L i j) ∧ ∀ i, ∃ j, 0 < M i j := by
    constructor
    · intro h
      exact ⟨fun i => (mulVec_apply_pos_iff hL hone i).1 ((h _ hone).1 i),
        fun i => (mulVec_apply_pos_iff hM hone i).1 ((h _ hone).2 i)⟩
    · rintro ⟨hLr, hMr⟩ v hv
      exact ⟨fun i => (mulVec_apply_pos_iff hL hv i).2 (hLr i),
        fun i => (mulVec_apply_pos_iff hM hv i).2 (hMr i)⟩
  refine ⟨?_, by rw [hrows, hevery], ?_, fun h => ?_, ⟨isIrreducible_C,
    not_isIrreducible_fromBlocks_C, pos_fromBlocks_C_iff⟩, ⟨not_isIrreducible_D,
    not_isIrreducible_D_transpose, isIrreducible_fromBlocks_D⟩⟩
  · rw [isIrreducible_fromBlocks_zero₁₁_zero₂₂_iff hL hM, hrows, and_assoc]
  · rw [hrows, forall_congr' (exists_pos_iff_ne_zero hL), forall_congr' (exists_pos_iff_ne_zero hM)]
  · refine ⟨?_, ?_, exists_pos_eigenvector_mul_of_isIrreducible_fromBlocks_zero₁₁_zero₂₂ h⟩
    · rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_mul]
      exact spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq _ _
    · rw [Matrix.map_mul, Matrix.map_mul, spectralRadius_mul_comm]

end Domains.Biology.Epidemiology.HostVectorContactNetwork
