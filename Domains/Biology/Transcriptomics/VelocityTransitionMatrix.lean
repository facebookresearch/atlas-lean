/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Velocity-directed cell transition matrix

CellRank turns RNA velocity into a Markov chain on cells (Lange et al. 2022). The cells `i : ι`
have expression profiles `x i` and RNA velocity vectors `v i` in `γ → ℝ`, for a finite set `γ` of
genes, and `A` is the adjacency matrix of a symmetric `k`-nearest-neighbour graph on the cells,
with neighbour sets `N(i) = {j | 0 < A i j}`. With `c i j` the Pearson correlation of `v i` with
the state-change vector `x j - x i`, an inverse temperature `σ` and a weight `lam` (the source's
`λ`), the transition matrix is `P = (1 - lam) P_v + lam P_s`, where
`(P_v)_ij = exp (σ c_ij) / ∑_{l ∈ N(i)} exp (σ c_il)` for `j ∈ N(i)` and `0` otherwise, and
`(P_s)_ij = A_ij / ∑_l A_il` is the row-normalized adjacency.

## Main definitions

* `transitionMatrix x v A σ lam`: the matrix `P`. Its auxiliary definitions are
  `transitionMatrix.pearson` (the Pearson correlation), `transitionMatrix.velocityKernel A c σ`
  (`P_v`, for any matrix `c` of correlations) and `transitionMatrix.similarityKernel A` (`P_s`).

## Main results

* `transitionMatrix_rowStochastic_and_support`: for `A ≥ 0` in which every cell has a neighbour
  and `0 ≤ lam ≤ 1`, `P` is row-stochastic, and `0 < P i j` iff `0 < A i j`.
* `transitionMatrix_isIrreducible_iff_connected_and_closed_classes`: if moreover `A` is symmetric,
  then for a nonempty set of cells `P` is irreducible iff the graph is connected, and each connected
  component of the graph is a closed communicating class of `P`.
* `velocityKernel_monotone_and_limits`: for a neighbour `j` of `i`, `(P_v)_ij` is strictly
  increasing in `c_ij` when `i` has at least two neighbours and `σ > 0`, equals `1` when `j` is
  the only neighbour of `i`, and, as `σ → ∞` and as `σ → 0⁺`, tends to its value under the uniform
  distribution on the neighbours of maximal correlation and on all the neighbours respectively.

## Implementation notes

The definitions are total. When `v i` and `x j - x i` are nonconstant, `c i j` is their Pearson
correlation; when one of them is constant, the Pearson correlation is undefined, and the formula
reads `0 / 0`, which is `0` in Lean. None of the results depends on the correlations: they hold
for all `x` and `v`, and those on `P_v` for every matrix of correlations. Irreducibility is
Mathlib's `Matrix.IsIrreducible`, and a communicating class is described through the positive
entries of the powers of `P`, the `k`-step transition probabilities.

Cells and genes live in one universe `u`: the auxiliary definitions of a `where` clause take every
universe parameter of their declaration, and a separate universe for the genes would be left
undetermined in statements about `velocityKernel` and `similarityKernel`.

## References

* M. Lange, V. Bergen, M. Klein, et al., *CellRank for directed single-cell fate mapping*,
  Nature Methods 19 (2022) 159–170, Methods, <https://doi.org/10.1038/s41592-021-01346-6>.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.VelocityTransitionMatrix

open Finset Filter Matrix Topology

universe u

variable {ι γ : Type u} [Fintype ι] [Fintype γ]

/-- **Velocity-directed cell transition matrix.** For cells `i : ι` with expression profiles `x i`
and RNA velocity vectors `v i` in `γ → ℝ`, the adjacency matrix `A` of the nearest-neighbour graph
on the cells, an inverse temperature `σ` and a weight `lam`, it is the matrix
`P = (1 - lam) • velocityKernel A c σ + lam • similarityKernel A`. Here
`c i j = pearson (v i) (x j - x i)` is the Pearson correlation of `v i` with the state-change vector
`x j - x i`, which is `0` when one of the two vectors is constant; `velocityKernel A c σ` has
`(i, j)` entry `exp (σ * c i j) / ∑ l with 0 < A i l, exp (σ * c i l)` when `0 < A i j`, and `0`
otherwise; and `similarityKernel A`, the row-normalized adjacency matrix, has `(i, j)` entry
`A i j / ∑ l, A i l`. In CellRank, `A ≥ 0` is symmetric with a neighbour for every cell, `σ > 0`
and `lam ∈ [0, 1]`; the definition takes any real data.

Source: M. Lange, V. Bergen, M. Klein, et al., "CellRank for directed single-cell fate mapping",
Nature Methods 19 (2022) 159–170, Methods, "Directing the KNN graph based on RNA velocity",
"Transforming correlations into transition probabilities" and "Emphasizing transcriptomic
similarity", https://doi.org/10.1038/s41592-021-01346-6. -/
noncomputable def transitionMatrix (x v : ι → γ → ℝ) (A : Matrix ι ι ℝ) (σ lam : ℝ) :
    Matrix ι ι ℝ :=
  (1 - lam) • velocityKernel A (of fun i j => pearson (v i) (x j - x i)) σ +
    lam • similarityKernel A
where
  /-- The Pearson correlation of `a b : γ → ℝ`: with `a'` and `b'` the vectors minus their means
  over `γ`, it is `(∑ g, a' g * b' g) / √((∑ g, a' g ^ 2) * ∑ g, b' g ^ 2)`, the cosine of the
  angle between `a'` and `b'` when neither `a` nor `b` is constant. When one of them is constant,
  the formula reads `0 / 0`, which is `0` in Lean. -/
  pearson (a b : γ → ℝ) : ℝ :=
    let a' : γ → ℝ := fun g => a g - (∑ h, a h) / Fintype.card γ
    let b' : γ → ℝ := fun g => b g - (∑ h, b h) / Fintype.card γ
    (∑ g, a' g * b' g) / √((∑ g, a' g ^ 2) * ∑ g, b' g ^ 2)
  /-- The velocity kernel `P_v` for a matrix `c` of correlations: its `(i, j)` entry is
  `exp (σ * c i j) / ∑ l with 0 < A i l, exp (σ * c i l)` when `0 < A i j`, and `0` otherwise. -/
  velocityKernel (A c : Matrix ι ι ℝ) (σ : ℝ) : Matrix ι ι ℝ :=
    of fun i j => if 0 < A i j then
      Real.exp (σ * c i j) / ∑ l with 0 < A i l, Real.exp (σ * c i l) else 0
  /-- The similarity kernel `P_s`, the row-normalized adjacency matrix: its `(i, j)` entry is
  `A i j / ∑ l, A i l`. -/
  similarityKernel (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
    of fun i j => A i j / ∑ l, A i l

open transitionMatrix

section Kernels

variable {A : Matrix ι ι ℝ}

theorem velocityKernel_apply (c : Matrix ι ι ℝ) (σ : ℝ) (i j : ι) :
    velocityKernel A c σ i j =
      if 0 < A i j then Real.exp (σ * c i j) / ∑ l with 0 < A i l, Real.exp (σ * c i l)
      else 0 :=
  rfl

theorem similarityKernel_apply (i j : ι) : similarityKernel A i j = A i j / ∑ l, A i l :=
  rfl

private theorem sum_exp_pos {i j : ι} (hij : 0 < A i j) (c : Matrix ι ι ℝ) (σ : ℝ) :
    0 < ∑ l with 0 < A i l, Real.exp (σ * c i l) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa using hij⟩

private theorem sum_row_pos (hA : ∀ i j, 0 ≤ A i j) {i j : ι} (hij : 0 < A i j) :
    0 < ∑ l, A i l :=
  Finset.sum_pos' (fun l _ => hA i l) ⟨j, mem_univ j, hij⟩

theorem velocityKernel_nonneg (c : Matrix ι ι ℝ) (σ : ℝ) (i j : ι) :
    0 ≤ velocityKernel A c σ i j := by
  rw [velocityKernel_apply]
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

theorem velocityKernel_pos_iff (c : Matrix ι ι ℝ) (σ : ℝ) (i j : ι) :
    0 < velocityKernel A c σ i j ↔ 0 < A i j := by
  rw [velocityKernel_apply]
  split_ifs with h
  · exact iff_of_true (div_pos (Real.exp_pos _) (sum_exp_pos h c σ)) h
  · exact iff_of_false (lt_irrefl 0) h

theorem sum_velocityKernel {i : ι} (hi : ∃ j, 0 < A i j) (c : Matrix ι ι ℝ) (σ : ℝ) :
    ∑ j, velocityKernel A c σ i j = 1 := by
  obtain ⟨j, hj⟩ := hi
  simp_rw [velocityKernel_apply]
  rw [← Finset.sum_filter, ← Finset.sum_div, div_self (sum_exp_pos hj c σ).ne']

theorem similarityKernel_nonneg (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    0 ≤ similarityKernel A i j :=
  div_nonneg (hA i j) (Finset.sum_nonneg fun l _ => hA i l)

theorem similarityKernel_pos_iff (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    0 < similarityKernel A i j ↔ 0 < A i j := by
  rw [similarityKernel_apply]
  refine ⟨fun h => ?_, fun h => div_pos h (sum_row_pos hA h)⟩
  by_contra hij
  rw [le_antisymm (not_lt.1 hij) (hA i j), zero_div] at h
  exact lt_irrefl 0 h

theorem sum_similarityKernel (hA : ∀ i j, 0 ≤ A i j) {i : ι} (hi : ∃ j, 0 < A i j) :
    ∑ j, similarityKernel A i j = 1 := by
  obtain ⟨k, hk⟩ := hi
  simp_rw [similarityKernel_apply]
  rw [← Finset.sum_div, div_self (sum_row_pos hA hk).ne']

end Kernels

section Stochastic

variable {A : Matrix ι ι ℝ} {lam : ℝ}

theorem transitionMatrix_apply (x v : ι → γ → ℝ) (A : Matrix ι ι ℝ) (σ lam : ℝ) (i j : ι) :
    transitionMatrix x v A σ lam i j =
      (1 - lam) * velocityKernel A (of fun i j => pearson (v i) (x j - x i)) σ i j +
        lam * similarityKernel A i j :=
  rfl

theorem transitionMatrix_nonneg (x v : ι → γ → ℝ) (hA : ∀ i j, 0 ≤ A i j) (σ : ℝ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (i j : ι) : 0 ≤ transitionMatrix x v A σ lam i j := by
  rw [transitionMatrix_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hlam₁) (velocityKernel_nonneg _ _ _ _))
    (mul_nonneg hlam₀ (similarityKernel_nonneg hA _ _))

theorem sum_transitionMatrix (x v : ι → γ → ℝ) (hA : ∀ i j, 0 ≤ A i j) {i : ι}
    (hi : ∃ j, 0 < A i j) (σ lam : ℝ) : ∑ j, transitionMatrix x v A σ lam i j = 1 := by
  simp_rw [transitionMatrix_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_velocityKernel hi,
    sum_similarityKernel hA hi]
  ring

theorem transitionMatrix_pos_iff (x v : ι → γ → ℝ) (hA : ∀ i j, 0 ≤ A i j) (σ : ℝ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (i j : ι) :
    0 < transitionMatrix x v A σ lam i j ↔ 0 < A i j := by
  rw [transitionMatrix_apply]
  constructor
  · intro h
    by_contra hij
    have hv : velocityKernel A (of fun i j => pearson (v i) (x j - x i)) σ i j = 0 := by
      rw [velocityKernel_apply, ite_eq_right hij]
    have hs : similarityKernel A i j = 0 := by
      rw [similarityKernel_apply, le_antisymm (not_lt.1 hij) (hA i j), zero_div]
    rw [hv, hs, mul_zero, mul_zero, add_zero] at h
    exact lt_irrefl 0 h
  · intro h
    have hv := (velocityKernel_pos_iff (of fun i j => pearson (v i) (x j - x i)) σ i j).2 h
    have hs := (similarityKernel_pos_iff hA i j).2 h
    rcases hlam₀.eq_or_lt with rfl | hlam
    · simpa using hv
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hlam₁) hv.le) (mul_pos hlam hs)

/-- **The velocity-directed transition matrix is stochastic, with the graph as support.** Let
`P = transitionMatrix x v A σ lam` be the velocity-directed transition matrix of cells with
expression profiles `x i` and RNA velocity vectors `v i` in `γ → ℝ`, on the nearest-neighbour graph
with adjacency matrix `A`, for an inverse temperature `σ` and a weight `lam`:
`P = (1 - lam) • P_v + lam • P_s`, where `P_v` has `(i, j)` entry
`exp (σ * c i j) / ∑ l with 0 < A i l, exp (σ * c i l)` when `0 < A i j` and `0` otherwise, with
`c i j` the Pearson correlation of `v i` with `x j - x i`, and `P_s` has `(i, j)` entry
`A i j / ∑ l, A i l`. If `A ≥ 0`, every cell `i` has a neighbour (`0 < A i j` for some `j`) and
`0 ≤ lam ≤ 1`, then for all `x`, `v` and real `σ` the matrix `P` is row-stochastic
(`Matrix.rowStochastic`: its entries are nonnegative and each of its rows sums to `1`), and
`0 < P i j` iff `0 < A i j`: its support is the edge set of the nearest-neighbour graph.

Source: M. Lange, V. Bergen, M. Klein, et al., "CellRank for directed single-cell fate mapping",
Nature Methods 19 (2022) 159–170, Methods, "Transforming correlations into transition
probabilities" and "Emphasizing transcriptomic similarity",
https://doi.org/10.1038/s41592-021-01346-6. -/
theorem transitionMatrix_rowStochastic_and_support [DecidableEq ι] (x v : ι → γ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hN : ∀ i, ∃ j, 0 < A i j) (σ : ℝ) (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) :
    transitionMatrix x v A σ lam ∈ rowStochastic ℝ ι ∧
      ∀ i j, 0 < transitionMatrix x v A σ lam i j ↔ 0 < A i j :=
  ⟨mem_rowStochastic_iff_sum.2 ⟨transitionMatrix_nonneg x v hA σ hlam₀ hlam₁,
      fun i => sum_transitionMatrix x v hA (hN i) σ lam⟩,
    transitionMatrix_pos_iff x v hA σ hlam₀ hlam₁⟩

end Stochastic

section Irreducible

variable [DecidableEq ι] {A : Matrix ι ι ℝ} {lam : ℝ}

/-- For an entrywise nonnegative matrix, a product of a positive entry of `M ^ a` and a positive
entry of `M ^ b` gives a positive entry of `M ^ (a + b)`. -/
private theorem pow_add_apply_pos {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {a b : ℕ}
    {i m j : ι} (h₁ : 0 < (M ^ a) i m) (h₂ : 0 < (M ^ b) m j) : 0 < (M ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact (mul_pos h₁ h₂).trans_le (Finset.single_le_sum (fun l _ =>
    mul_nonneg (pow_apply_nonneg hM a i l) (pow_apply_nonneg hM b l j)) (mem_univ m))

/-- For an entrywise nonnegative matrix, some power has a positive `(i, j)` entry iff `j` is
reachable from `i` through positive entries. -/
private theorem exists_pow_pos_iff_reflTransGen {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (i j : ι) : (∃ k, 0 < (M ^ k) i j) ↔ Relation.ReflTransGen (fun a b => 0 < M a b) i j := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing j with
    | zero =>
      rw [pow_zero, Matrix.one_apply] at hk
      split_ifs at hk with h
      · exact h ▸ .refl
      · exact absurd hk (lt_irrefl 0)
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg fun l _ =>
        mul_nonneg (pow_apply_nonneg hM k i l) (hM l j)] at hk
      obtain ⟨l, -, hl⟩ := hk
      have h₁ : 0 < (M ^ k) i l := (pow_apply_nonneg hM k i l).lt_of_ne fun h => by
        rw [← h, zero_mul] at hl
        exact lt_irrefl 0 hl
      have h₂ : 0 < M l j := (hM l j).lt_of_ne fun h => by
        rw [← h, mul_zero] at hl
        exact lt_irrefl 0 hl
      exact (ih l h₁).tail h₂
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, pow_add_apply_pos hM hk (by rwa [pow_one])⟩

omit [Fintype ι] [DecidableEq ι] in
/-- For a symmetric matrix, reachability through positive entries is reachability in the simple
graph whose edges join distinct `i`, `j` with `0 < A i j`. -/
private theorem reflTransGen_iff_reachable (hAs : A.IsSymm) (i j : ι) :
    Relation.ReflTransGen (fun a b => 0 < A a b) i j ↔
      (SimpleGraph.fromRel fun a b : ι => 0 < A a b).Reachable i j := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases hb : b = c
      · exact hb ▸ ih
      · exact ih.tail ⟨hb, Or.inl hbc⟩
  · intro h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain ⟨-, h | h⟩ := hbc
      · exact ih.tail h
      · exact ih.tail (by rwa [hAs.apply b c] at h)

private theorem exists_pow_transitionMatrix_pos_iff (x v : ι → γ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hAs : A.IsSymm) (σ : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (i j : ι) :
    (∃ k, 0 < (transitionMatrix x v A σ lam ^ k) i j) ↔
      (SimpleGraph.fromRel fun a b : ι => 0 < A a b).Reachable i j := by
  rw [exists_pow_pos_iff_reflTransGen (transitionMatrix_nonneg x v hA σ hlam₀ hlam₁),
    ← reflTransGen_iff_reachable hAs]
  have hpos : (fun a b => 0 < transitionMatrix x v A σ lam a b) = fun a b => 0 < A a b := by
    funext a b
    exact propext (transitionMatrix_pos_iff x v hA σ hlam₀ hlam₁ a b)
  rw [hpos]

omit [DecidableEq ι] in
theorem transitionMatrix_isIrreducible_iff [Nonempty ι] (x v : ι → γ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hAs : A.IsSymm) (hN : ∀ i, ∃ j, 0 < A i j) (σ : ℝ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (transitionMatrix x v A σ lam).IsIrreducible ↔
      (SimpleGraph.fromRel fun i j : ι => 0 < A i j).Connected := by
  classical
  have hP := transitionMatrix_nonneg x v hA σ hlam₀ hlam₁
  have hreach := exists_pow_transitionMatrix_pos_iff x v hA hAs σ hlam₀ hlam₁
  rw [isIrreducible_iff_exists_pow_pos hP]
  constructor
  · intro h
    refine ⟨fun i j => ?_⟩
    obtain ⟨k, -, hk⟩ := h i j
    exact (hreach i j).1 ⟨k, hk⟩
  · intro h i j
    obtain ⟨l, hl⟩ := hN i
    obtain ⟨k, hk⟩ := (hreach i j).2 (h.preconnected i j)
    have hil : 0 < (transitionMatrix x v A σ lam ^ 1) i l := by
      rw [pow_one]
      exact (transitionMatrix_pos_iff x v hA σ hlam₀ hlam₁ i l).2 hl
    have hli : 0 < (transitionMatrix x v A σ lam ^ 1) l i := by
      rw [pow_one]
      exact (transitionMatrix_pos_iff x v hA σ hlam₀ hlam₁ l i).2 (by rwa [hAs.apply i l])
    exact ⟨1 + 1 + k, by omega, pow_add_apply_pos hP (pow_add_apply_pos hP hil hli) hk⟩

theorem transitionMatrix_closed_class (x v : ι → γ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hAs : A.IsSymm) (σ : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (C : (SimpleGraph.fromRel fun i j : ι => 0 < A i j).ConnectedComponent) {i : ι}
    (hi : i ∈ C.supp) :
    (∀ j, j ∈ C.supp ↔ (∃ k, 0 < (transitionMatrix x v A σ lam ^ k) i j) ∧
        ∃ k, 0 < (transitionMatrix x v A σ lam ^ k) j i) ∧
      ∀ j, (∃ k, 0 < (transitionMatrix x v A σ lam ^ k) i j) → j ∈ C.supp := by
  have hreach := exists_pow_transitionMatrix_pos_iff x v hA hAs σ hlam₀ hlam₁
  have hmem : ∀ j, j ∈ C.supp ↔ (SimpleGraph.fromRel fun i j : ι => 0 < A i j).Reachable i j := by
    intro j
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi ⊢
    rw [← hi, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  refine ⟨fun j => ?_, fun j hj => (hmem j).2 ((hreach i j).1 hj)⟩
  rw [hmem, hreach, hreach]
  exact ⟨fun h => ⟨h, h.symm⟩, fun h => h.1⟩

/-- **The velocity-directed chain is irreducible iff the graph is connected.** Let
`P = transitionMatrix x v A σ lam` be the velocity-directed transition matrix of cells with
expression profiles `x i` and RNA velocity vectors `v i` in `γ → ℝ`, on the nearest-neighbour graph
with adjacency matrix `A`, for an inverse temperature `σ` and a weight `lam`:
`P = (1 - lam) • P_v + lam • P_s`, where `P_v` has `(i, j)` entry
`exp (σ * c i j) / ∑ l with 0 < A i l, exp (σ * c i l)` when `0 < A i j` and `0` otherwise, with
`c i j` the Pearson correlation of `v i` with `x j - x i`, and `P_s` has `(i, j)` entry
`A i j / ∑ l, A i l`. Let `A ≥ 0` be symmetric, with a neighbour for every cell (`0 < A i j` for
some `j`), let `0 ≤ lam ≤ 1`, and let `G` be the simple graph on the cells in which distinct `i`
and `j` are adjacent iff `0 < A i j`. For a nonempty set of cells and all `x`, `v` and real `σ`:
* `P` is irreducible (`Matrix.IsIrreducible`: nonnegative, with a path of positive length through
  positive entries from every cell to every cell) iff `G` is connected;
* for every connected component `C` of `G` and every cell `i` of `C`, a cell `j` lies in `C` iff
  `i` and `j` communicate, that is `0 < (P ^ k) i j` and `0 < (P ^ l) j i` for some `k l : ℕ`;
  and every cell `j` with `0 < (P ^ k) i j` for some `k` lies in `C`. So each component is a
  closed communicating class.

Source: M. Lange, V. Bergen, M. Klein, et al., "CellRank for directed single-cell fate mapping",
Nature Methods 19 (2022) 159–170, Methods, "Handling reducible Markov chains",
https://doi.org/10.1038/s41592-021-01346-6. -/
theorem transitionMatrix_isIrreducible_iff_connected_and_closed_classes [Nonempty ι]
    (x v : ι → γ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hAs : A.IsSymm) (hN : ∀ i, ∃ j, 0 < A i j) (σ : ℝ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    ((transitionMatrix x v A σ lam).IsIrreducible ↔
        (SimpleGraph.fromRel fun i j : ι => 0 < A i j).Connected) ∧
      ∀ C : (SimpleGraph.fromRel fun i j : ι => 0 < A i j).ConnectedComponent, ∀ i ∈ C.supp,
        (∀ j, j ∈ C.supp ↔ (∃ k, 0 < (transitionMatrix x v A σ lam ^ k) i j) ∧
            ∃ k, 0 < (transitionMatrix x v A σ lam ^ k) j i) ∧
          ∀ j, (∃ k, 0 < (transitionMatrix x v A σ lam ^ k) i j) → j ∈ C.supp :=
  ⟨transitionMatrix_isIrreducible_iff x v hA hAs hN σ hlam₀ hlam₁,
    fun C _ hi => transitionMatrix_closed_class x v hA hAs σ hlam₀ hlam₁ C hi⟩

end Irreducible

section Velocity

variable {A : Matrix ι ι ℝ}

theorem velocityKernel_eq_one (c : Matrix ι ι ℝ) (σ : ℝ) {i j : ι}
    (h : ({l | 0 < A i l} : Finset ι) = {j}) : velocityKernel A c σ i j = 1 := by
  have hij : 0 < A i j := by simpa using h.ge (mem_singleton_self j)
  rw [velocityKernel_apply, ite_eq_left hij, h, sum_singleton, div_self (Real.exp_pos _).ne']

theorem tendsto_velocityKernel_nhds_zero (c : Matrix ι ι ℝ) {i j : ι} (hij : 0 < A i j) :
    Tendsto (fun σ => velocityKernel A c σ i j) (𝓝 0) (𝓝 (#{l | 0 < A i l} : ℝ)⁻¹) := by
  have hcont : Continuous fun σ : ℝ =>
      Real.exp (σ * c i j) / ∑ l with 0 < A i l, Real.exp (σ * c i l) :=
    (by fun_prop : Continuous fun σ : ℝ => Real.exp (σ * c i j)).div (by fun_prop)
      fun σ => (sum_exp_pos hij c σ).ne'
  simp_rw [velocityKernel_apply, ite_eq_left hij]
  convert hcont.tendsto 0 using 2
  simp

theorem tendsto_velocityKernel_atTop_of_lt (c : Matrix ι ι ℝ) {i j l : ι} (hij : 0 < A i j)
    (hil : 0 < A i l) (hlt : c i j < c i l) :
    Tendsto (fun σ => velocityKernel A c σ i j) atTop (𝓝 0) := by
  have hlim : Tendsto (fun σ : ℝ => Real.exp (σ * (c i j - c i l))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hlt))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun σ => velocityKernel_nonneg c σ i j) fun σ => ?_
  have hl : l ∈ ({l | 0 < A i l} : Finset ι) := by simpa using hil
  rw [velocityKernel_apply, ite_eq_left hij, mul_sub, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
    (Finset.single_le_sum (f := fun l => Real.exp (σ * c i l)) (fun _ _ => (Real.exp_pos _).le) hl)

theorem tendsto_velocityKernel_atTop_of_max (c : Matrix ι ι ℝ) {i j : ι} (hij : 0 < A i j)
    (hmax : ∀ l, 0 < A i l → c i l ≤ c i j) :
    Tendsto (fun σ => velocityKernel A c σ i j) atTop
      (𝓝 (#{l | 0 < A i l ∧ c i l = c i j} : ℝ)⁻¹) := by
  have hrw : ∀ σ, velocityKernel A c σ i j =
      (∑ l with 0 < A i l, Real.exp (σ * (c i l - c i j)))⁻¹ := fun σ => by
    simp_rw [velocityKernel_apply, ite_eq_left hij, mul_sub, Real.exp_sub, ← Finset.sum_div,
      inv_div]
  have hterm : ∀ l ∈ ({l | 0 < A i l} : Finset ι),
      Tendsto (fun σ : ℝ => Real.exp (σ * (c i l - c i j))) atTop
        (𝓝 (if c i l = c i j then 1 else 0)) := by
    intro l hl
    have hle := hmax l (by simpa using hl)
    split_ifs with heq
    · simp [heq]
    · exact Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 (lt_of_le_of_ne hle heq)))
  have hsum := tendsto_finsetSum _ hterm
  rw [Finset.sum_boole, Finset.filter_filter] at hsum
  simp_rw [hrw]
  refine hsum.inv₀ ?_
  have hj : j ∈ ({l | 0 < A i l ∧ c i l = c i j} : Finset ι) := by simp [hij]
  exact_mod_cast (Finset.card_pos.2 ⟨j, hj⟩).ne'

variable [DecidableEq ι]

private theorem velocityKernel_updateRow (c : Matrix ι ι ℝ) (σ t : ℝ) {i j : ι}
    (hij : 0 < A i j) :
    velocityKernel A (c.updateRow i (Function.update (c i) j t)) σ i j =
      Real.exp (σ * t) / (Real.exp (σ * t) +
        ∑ l ∈ ({l | 0 < A i l} : Finset ι).erase j, Real.exp (σ * c i l)) := by
  have hj : j ∈ ({l | 0 < A i l} : Finset ι) := by simpa using hij
  rw [velocityKernel_apply, ite_eq_left hij, ← Finset.add_sum_erase _ _ hj]
  simp only [updateRow_self, Function.update_self]
  congr 2
  exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem velocityKernel_strictMono (c : Matrix ι ι ℝ) {σ : ℝ} (hσ : 0 < σ) {i j : ι}
    (hij : 0 < A i j) (h2 : 2 ≤ #{l | 0 < A i l}) :
    StrictMono fun t => velocityKernel A (c.updateRow i (Function.update (c i) j t)) σ i j := by
  have hj : j ∈ ({l | 0 < A i l} : Finset ι) := by simpa using hij
  have hS : 0 < ∑ l ∈ ({l | 0 < A i l} : Finset ι).erase j, Real.exp (σ * c i l) := by
    refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj]
    omega
  intro t t' htt'
  simp only [velocityKernel_updateRow c σ _ hij]
  have he : Real.exp (σ * t) < Real.exp (σ * t') :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left htt' hσ)
  rw [div_lt_div_iff₀ (add_pos (Real.exp_pos _) hS) (add_pos (Real.exp_pos _) hS)]
  nlinarith [mul_lt_mul_of_pos_right he hS]

/-- **Velocity probabilities: monotonicity and inverse-temperature limits.** Let `A` be any real
matrix (in the transition matrix, the adjacency matrix of the nearest-neighbour graph), with
neighbour sets `N(i) = {l | 0 < A i l}`, let `c` be any real matrix (in the transition matrix, the
Pearson correlations of the velocities with the state-change vectors), and let
`P_v = velocityKernel A c σ` be the velocity kernel, which `transitionMatrix` weights by `1 - lam`:
`(P_v)_ij = exp (σ * c i j) / ∑ l ∈ N(i), exp (σ * c i l)` for `j ∈ N(i)`, and `0` otherwise. Let
`j` be a neighbour of the cell `i` (`0 < A i j`).
* If `σ > 0` and `i` has at least two neighbours, `(P_v)_ij` is strictly increasing in `c i j`,
  the other entries of `c` held fixed.
* If `j` is the only neighbour of `i`, then `(P_v)_ij = 1` for every `σ`.
* As `σ → ∞`, `(P_v)_ij` tends to `0` if `c i j < c i l` for some neighbour `l` of `i`, and to
  `1 / m` if `c i l ≤ c i j` for every neighbour `l` of `i`, where `m` is the number of neighbours
  `l` of `i` with `c i l = c i j`: the distribution concentrates on the neighbours of maximal
  correlation, uniformly.
* As `σ → 0⁺`, `(P_v)_ij` tends to `1 / |N(i)|`, its value under the uniform distribution on
  `N(i)`.

Source: M. Lange, V. Bergen, M. Klein, et al., "CellRank for directed single-cell fate mapping",
Nature Methods 19 (2022) 159–170, Methods, "Transforming correlations into transition
probabilities", https://doi.org/10.1038/s41592-021-01346-6. -/
theorem velocityKernel_monotone_and_limits (c : Matrix ι ι ℝ) {i j : ι} (hij : 0 < A i j) :
    (∀ σ, 0 < σ → 2 ≤ #{l | 0 < A i l} →
      StrictMono fun t => velocityKernel A (c.updateRow i (Function.update (c i) j t)) σ i j) ∧
    (({l | 0 < A i l} : Finset ι) = {j} → ∀ σ, velocityKernel A c σ i j = 1) ∧
    ((∃ l, 0 < A i l ∧ c i j < c i l) →
      Tendsto (fun σ => velocityKernel A c σ i j) atTop (𝓝 0)) ∧
    ((∀ l, 0 < A i l → c i l ≤ c i j) →
      Tendsto (fun σ => velocityKernel A c σ i j) atTop
        (𝓝 (#{l | 0 < A i l ∧ c i l = c i j} : ℝ)⁻¹)) ∧
    Tendsto (fun σ => velocityKernel A c σ i j) (𝓝[>] 0) (𝓝 (#{l | 0 < A i l} : ℝ)⁻¹) :=
  ⟨fun _ hσ h2 => velocityKernel_strictMono c hσ hij h2, fun h σ => velocityKernel_eq_one c σ h,
    fun ⟨_, hil, hlt⟩ => tendsto_velocityKernel_atTop_of_lt c hij hil hlt,
    tendsto_velocityKernel_atTop_of_max c hij,
    (tendsto_velocityKernel_nhds_zero c hij).mono_left nhdsWithin_le_nhds⟩

end Velocity

end Domains.Biology.Transcriptomics.VelocityTransitionMatrix
