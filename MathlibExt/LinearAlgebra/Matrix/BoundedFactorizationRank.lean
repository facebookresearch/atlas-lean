/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Factorization rank with bounded row norms

For a real matrix `B` with rows indexed by `m` and columns indexed by `n` and a real number `β`,
`B.boundedFactorizationRank β` is the least `k : ℕ` such that `B = U Vᵀ` for some real matrices
`U` (rows indexed by `m`) and `V` (rows indexed by `n`) with `k` columns whose rows satisfy
`‖u_i‖₂ ‖v_j‖₂ ≤ β` for all `i` and `j`, and `⊤` when no such factorization exists. The
Euclidean norm of a row `U i` is that of `WithLp.toLp 2 (U i)` in `EuclideanSpace ℝ (Fin k)`.

## Main definitions

* `Matrix.boundedFactorizationRank B β`: the rank `rank(B, β) ∈ ℕ∞` of factorizations of `B`
  with rows of norm product at most `β`.

## Main results

* `Matrix.abs_le_of_boundedFactorizationRank_ne_top`: a matrix with a factorization of this kind
  has entries `|B i j| ≤ β`, as `B i j` is the inner product of `u_i` and `v_j`.
* `Matrix.boundedFactorizationRank_eq_top_of_lt_abs`: so `rank(B, β) = ⊤` when some entry has
  `β < |B i j|`.
* `Matrix.boundedFactorizationRank_two_one`: the `1 × 1` matrix `[2]` has `rank([2], 1) = ⊤`.

The rank is at least the rank of `B` (`Matrix.rank_le_boundedFactorizationRank`, for finitely
many columns), it decreases as `β` grows (`Matrix.boundedFactorizationRank_anti`), the zero
matrix has rank `0` for every `β ≥ 0` (`Matrix.boundedFactorizationRank_zero`) and is the only
matrix of rank `0` (`Matrix.eq_zero_of_boundedFactorizationRank_eq_zero`), and a finite rank is
attained by some factorization (`Matrix.exists_of_boundedFactorizationRank_ne_top`).

## References

W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual
Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*,
Conference on Learning Theory (COLT 2019), PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2,
the paragraph before Definition 5, which defines `rank(B, β)` for square matrices.
-/

@[expose] public section

namespace Matrix

variable {m n : Type*}

/-- **Factorization rank of a real matrix with bounded row norms.** Let $m$ and $n$ be index
types, $B$ a real matrix with rows indexed by $m$ and columns indexed by $n$, and
$\beta \in \mathbb{R}$. The rank $\operatorname{rank}(B, \beta) \in \mathbb{N} \cup \{\infty\}$
is the least $k \in \mathbb{N}$ for which there are real matrices $U$, with rows $u_i$ indexed by
$i \in m$, and $V$, with rows $v_j$ indexed by $j \in n$, both with $k$ columns, such that
$$
B = U V^{\mathsf T} \quad \text{and} \quad \lVert u_i \rVert_2 \, \lVert v_j \rVert_2 \le \beta
\ \text{for all } i \in m,\ j \in n,
$$
with $\lVert \cdot \rVert_2$ the Euclidean norm of $\mathbb{R}^k$; it is $\infty$ when no $k$
admits such a factorization.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2, which defines it for
square matrices as the smallest such integer and leaves the case with no factorization
implicit. -/
noncomputable def boundedFactorizationRank (B : Matrix m n ℝ) (β : ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ (U : Matrix m (Fin k) ℝ) (V : Matrix n (Fin k) ℝ), B = U * Vᵀ ∧
    ∀ i j, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ ≤ β), (k : ℕ∞)

variable {B : Matrix m n ℝ} {β : ℝ}

-- Every factorization of the admissible kind bounds the rank by its number of columns.
theorem boundedFactorizationRank_le {k : ℕ} (U : Matrix m (Fin k) ℝ) (V : Matrix n (Fin k) ℝ)
    (hB : B = U * Vᵀ) (hUV : ∀ i j, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ ≤ β) :
    B.boundedFactorizationRank β ≤ k :=
  iInf₂_le k ⟨U, V, hB, hUV⟩

-- The rank is `⊤` exactly when no factorization of the admissible kind exists.
theorem boundedFactorizationRank_eq_top_iff :
    B.boundedFactorizationRank β = ⊤ ↔ ∀ (k : ℕ) (U : Matrix m (Fin k) ℝ)
      (V : Matrix n (Fin k) ℝ), B = U * Vᵀ →
        ∃ i j, β < ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ := by
  simp only [boundedFactorizationRank, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_exists,
    not_and, not_forall, not_le]

-- A finite rank is attained: some factorization of the admissible kind has that many columns.
theorem exists_of_boundedFactorizationRank_ne_top (h : B.boundedFactorizationRank β ≠ ⊤) :
    ∃ k : ℕ, B.boundedFactorizationRank β = k ∧ ∃ (U : Matrix m (Fin k) ℝ)
      (V : Matrix n (Fin k) ℝ), B = U * Vᵀ ∧
        ∀ i j, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ ≤ β := by
  set S : Set ℕ := {k | ∃ (U : Matrix m (Fin k) ℝ) (V : Matrix n (Fin k) ℝ), B = U * Vᵀ ∧
    ∀ i j, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ ≤ β} with hS
  have hne : S.Nonempty := by
    by_contra hS'
    rw [Set.not_nonempty_iff_eq_empty] at hS'
    apply h
    simp only [boundedFactorizationRank]
    refine iInf₂_eq_top.mpr fun k hk => ?_
    exact absurd (show k ∈ S from hk) (by simp [hS'])
  have hrank : B.boundedFactorizationRank β = ((sInf S : ℕ) : ℕ∞) :=
    (ENat.natCast_sInf hne).symm
  exact ⟨sInf S, hrank, Nat.sInf_mem hne⟩

/-- **Entries of a matrix with a bounded-norm factorization are bounded.** Let $B$ be a real matrix
with rows indexed by $m$ and columns indexed by $n$, and $\beta \in \mathbb{R}$. If
$\operatorname{rank}(B, \beta) < \infty$, so that $B = U V^{\mathsf T}$ with
$\lVert u_i \rVert_2 \lVert v_j \rVert_2 \le \beta$ for all rows, then
$$
|B_{ij}| = |u_i^{\mathsf T} v_j| \le \lVert u_i \rVert_2 \, \lVert v_j \rVert_2 \le \beta
$$
for all $i \in m$ and $j \in n$, by the Cauchy–Schwarz inequality.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2 (the definition of
$\operatorname{rank}(B, \beta)$); derived here. -/
theorem abs_le_of_boundedFactorizationRank_ne_top (h : B.boundedFactorizationRank β ≠ ⊤)
    (i : m) (j : n) : |B i j| ≤ β := by
  obtain ⟨k, -, U, V, hB, hUV⟩ := exists_of_boundedFactorizationRank_ne_top h
  have hinner : B i j = inner ℝ (WithLp.toLp 2 (U i) : EuclideanSpace ℝ (Fin k))
      (WithLp.toLp 2 (V j)) := by
    rw [hB, PiLp.inner_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Real.inner_apply]
  rw [hinner]
  exact (abs_real_inner_le_norm _ _).trans (hUV i j)

/-- **Bounded-norm factorization rank is infinite above an entry.** Let $B$ be a real matrix with
rows indexed by $m$ and columns indexed by $n$, and $\beta \in \mathbb{R}$. If
$\beta < |B_{ij}|$ for some $i \in m$ and $j \in n$, then $B$ has no factorization
$B = U V^{\mathsf T}$ with $\lVert u_i \rVert_2 \lVert v_j \rVert_2 \le \beta$ for all rows, and
$\operatorname{rank}(B, \beta) = \infty$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2 (the definition of
$\operatorname{rank}(B, \beta)$); derived here. -/
theorem boundedFactorizationRank_eq_top_of_lt_abs {i : m} {j : n} (hij : β < |B i j|) :
    B.boundedFactorizationRank β = ⊤ := by
  by_contra h
  exact (abs_le_of_boundedFactorizationRank_ne_top h i j).not_gt hij

/-- **The matrix with the single entry 2 has no factorization with row-norm products at most 1.**
The $1 \times 1$ real matrix $B = [2]$ satisfies $\operatorname{rank}(B, 1) = \infty$: a
factorization $B = U V^{\mathsf T}$ would give
$2 = |u_1^{\mathsf T} v_1| \le \lVert u_1 \rVert_2 \lVert v_1 \rVert_2 \le 1$.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in
Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free
Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2 (the definition of
$\operatorname{rank}(B, \beta)$); derived here. -/
theorem boundedFactorizationRank_two_one : boundedFactorizationRank !![(2 : ℝ)] 1 = ⊤ :=
  boundedFactorizationRank_eq_top_of_lt_abs (i := 0) (j := 0) (by norm_num)

-- For `β ≥ 0` the zero matrix has the factorization with no columns, so its rank is `0`.
theorem boundedFactorizationRank_zero (hβ : 0 ≤ β) :
    (0 : Matrix m n ℝ).boundedFactorizationRank β = 0 := by
  refine le_antisymm ?_ zero_le
  have h := boundedFactorizationRank_le (B := (0 : Matrix m n ℝ)) (β := β)
    (0 : Matrix m (Fin 0) ℝ) (0 : Matrix n (Fin 0) ℝ) (by simp) fun i j => by
      have h1 : (0 : Matrix m (Fin 0) ℝ) i = 0 := rfl
      have h2 : (0 : Matrix n (Fin 0) ℝ) j = 0 := rfl
      rw [h1, h2, WithLp.toLp_zero, norm_zero, zero_mul]
      exact hβ
  simpa using h

-- A matrix of rank `0` is zero: it is the product of two matrices with no columns.
theorem eq_zero_of_boundedFactorizationRank_eq_zero (h : B.boundedFactorizationRank β = 0) :
    B = 0 := by
  obtain ⟨k, hk, U, V, hB, -⟩ := exists_of_boundedFactorizationRank_ne_top (h ▸ ENat.zero_ne_top)
  rw [h] at hk
  have hk0 : k = 0 := by exact_mod_cast hk.symm
  subst hk0
  rw [hB]
  ext i j
  simp [Matrix.mul_apply]

-- A larger bound `β'` admits more factorizations, so the rank can only decrease.
theorem boundedFactorizationRank_anti {β' : ℝ} (h : β ≤ β') :
    B.boundedFactorizationRank β' ≤ B.boundedFactorizationRank β := by
  refine le_iInf₂ fun k ⟨U, V, hB, hUV⟩ => ?_
  exact boundedFactorizationRank_le U V hB fun i j => (hUV i j).trans h

-- A factorization `B = U Vᵀ` with `k` columns gives `rank B ≤ rank U ≤ k`.
theorem rank_le_boundedFactorizationRank [Fintype n] (B : Matrix m n ℝ) (β : ℝ) :
    (B.rank : ℕ∞) ≤ B.boundedFactorizationRank β := by
  refine le_iInf₂ fun k ⟨U, V, hB, _⟩ => ?_
  have h1 : B.rank ≤ k := by
    rw [hB]
    exact (rank_mul_le_left U Vᵀ).trans ((rank_le_card_width U).trans_eq (Fintype.card_fin k))
  exact_mod_cast h1

end Matrix
