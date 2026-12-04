/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The frame-potential lower bound

For vectors `v 1, …, v N` in `ℝ^d`, `(∑ ‖v i‖²)² ≤ d ∑_{i,j} ⟪v i, v j⟫²` (the Benedetto–Fickus lower bound for
the frame potential; equality holds exactly for tight frames).

## Main declarations

* `EuclideanSpace.sq_sum_norm_sq_le_mul_sum_inner_sq`
-/

@[expose] public section

open Finset BigOperators

private lemma sum_inner_sq_comm {d N : ℕ} (a : Fin N → Fin d → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin d, a i k * a j k) ^ 2 =
    ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin N, a i k * a i l) ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin d)))]
  congr 1; funext k; congr 1; funext l; congr 1; funext i; congr 1; funext j; ring

private lemma diag_le_full_sum {d N : ℕ} (a : Fin N → Fin d → ℝ) :
    ∑ k : Fin d, (∑ i : Fin N, a i k * a i k) ^ 2 ≤
    ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin N, a i k * a i l) ^ 2 := by
  apply Finset.sum_le_sum
  intro k _
  apply Finset.single_le_sum (f := fun l => (∑ i : Fin N, a i k * a i l) ^ 2)
  · intro l _; positivity
  · exact Finset.mem_univ k

namespace EuclideanSpace

/-- For `v : Fin N → ℝ^d` with `d > 0`, `(∑ i, ‖v i‖²)² ≤ d * ∑ i j, ⟪v i, v j⟫²`. -/
theorem sq_sum_norm_sq_le_mul_sum_inner_sq (d N : ℕ) (hd : 0 < d)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin N, ‖v i‖ ^ 2) ^ 2 ≤
      ↑d * ∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v i) (v j) ^ 2 := by
  have norm_eq : ∀ i, ‖v i‖ ^ 2 = ∑ k : Fin d, (v i k) ^ 2 :=
    fun i => EuclideanSpace.real_norm_sq_eq (v i)
  have inner_eq : ∀ i j, @inner ℝ _ _ (v i) (v j) = ∑ k : Fin d, v i k * v j k := by
    intro i j; simp [inner, mul_comm]
  simp_rw [norm_eq, inner_eq]
  rw [show ∑ i : Fin N, ∑ k : Fin d, (v i k) ^ 2 = ∑ k : Fin d, ∑ i : Fin N, (v i k) ^ 2
      from Finset.sum_comm]
  have cs : (∑ k : Fin d, ∑ i : Fin N, (v i k) ^ 2) ^ 2 ≤
      ↑d * ∑ k : Fin d, (∑ i : Fin N, (v i k) ^ 2) ^ 2 := by
    have h := @sq_sum_le_card_mul_sum_sq _ ℝ _ _ _ _
        (univ : Finset (Fin d)) (fun k => ∑ i : Fin N, (v i k) ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have h_diag : ∑ k : Fin d, (∑ i : Fin N, (v i k) ^ 2) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin d, v i k * v j k) ^ 2 := by
    simp_rw [show ∀ (i : Fin N) (k : Fin d), (v i k) ^ 2 = v i k * v i k from
      fun i k => by ring]
    rw [sum_inner_sq_comm (fun i k => v i k)]
    exact diag_le_full_sum _
  calc (∑ k : Fin d, ∑ i : Fin N, (v i k) ^ 2) ^ 2
      ≤ ↑d * ∑ k : Fin d, (∑ i : Fin N, (v i k) ^ 2) ^ 2 := cs
    _ ≤ ↑d * ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin d, v i k * v j k) ^ 2 := by
        gcongr

end EuclideanSpace
