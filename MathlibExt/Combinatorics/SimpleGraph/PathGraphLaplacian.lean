/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The quadratic form of the path-graph Laplacian

The path graph on `Fin (n + 1)` joins each vertex `i < n` to `i + 1`. Over a field of
characteristic zero, the quadratic form of its Laplacian matrix `L` is the sum of the squared
differences of consecutive coordinates, `xᵀ L x = ∑_{i < n} (x_{i + 1} - x_i)²`
(`dotProduct_lapMatrix_pathGraph_mulVec`), and Mathlib's `SimpleGraph.lapMatrix_mulVec_one_eq_zero`
gives `L 1 = 0`. So `L` is the structure matrix of the first-order random-walk prior
(`ProbabilityTheory.randomWalkPriorDensity_eq_lapMatrix`).
-/

@[expose] public section

open Finset Matrix

namespace SimpleGraph

variable {R : Type*}

/-- Summing `g i j` over the pairs `(i, j)` of `Fin (n + 1)` with `j = i + 1` is summing
`g i (i + 1)` over `i < n`. -/
private lemma sum_sum_ite_val_add_one_eq [AddCommMonoid R] {n : ℕ}
    (g : Fin (n + 1) → Fin (n + 1) → R) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if (i : ℕ) + 1 = j then g i j else 0) =
      ∑ i : Fin n, g i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 1),
      if ((Fin.last n : Fin (n + 1)) : ℕ) + 1 = j then g (Fin.last n) j else 0) = 0 := by
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    have := j.isLt
    simp only [Fin.val_last]
    omega
  rw [hlast, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i.succ]
  · simp
  · intro j _ hj
    refine ite_eq_right fun h => hj ?_
    ext
    simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
    omega
  · simp

/-- **Quadratic form of the path-graph Laplacian**: over a field of characteristic zero, the
Laplacian matrix `L` of the path graph on `Fin (n + 1)` satisfies
`xᵀ L x = ∑_{i < n} (x (i + 1) - x i) ^ 2` for every `x : Fin (n + 1) → R`. -/
theorem dotProduct_lapMatrix_pathGraph_mulVec [Field R] [CharZero R] {n : ℕ}
    (x : Fin (n + 1) → R) :
    x ⬝ᵥ ((pathGraph (n + 1)).lapMatrix R *ᵥ x) = ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2 := by
  rw [← toLinearMap₂'_apply', lapMatrix_toLinearMap₂']
  have hsplit : ∀ i j : Fin (n + 1),
      (if (pathGraph (n + 1)).Adj i j then (x i - x j) ^ 2 else 0) =
        (if (i : ℕ) + 1 = j then (x i - x j) ^ 2 else 0) +
          (if (j : ℕ) + 1 = i then (x i - x j) ^ 2 else 0) := by
    intro i j
    have hadj := pathGraph_adj (u := i) (v := j)
    split_ifs with h h1 h2 h2 <;> simp_all
    omega
  simp_rw [hsplit, sum_add_distrib]
  rw [sum_sum_ite_val_add_one_eq fun i j => (x i - x j) ^ 2,
    sum_comm (f := fun i j : Fin (n + 1) => if (j : ℕ) + 1 = i then (x i - x j) ^ 2 else 0),
    sum_sum_ite_val_add_one_eq fun j i => (x i - x j) ^ 2, ← sum_add_distrib]
  have h2 : ∀ i : Fin n, (x i.castSucc - x i.succ) ^ 2 + (x i.succ - x i.castSucc) ^ 2 =
      2 * (x i.succ - x i.castSucc) ^ 2 := fun i => by ring
  simp_rw [h2, ← mul_sum]
  exact mul_div_cancel_left₀ _ two_ne_zero

end SimpleGraph
