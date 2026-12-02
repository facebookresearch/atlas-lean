/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Barycentric weights for Chebyshev points

See J.-P. Berrut and L. N. Trefethen, [*Barycentric Lagrange Interpolation*]
(https://people.maths.ox.ac.uk/trefethen/barycentric.pdf), *SIAM Review* **46** (2004),
501–517, §5, equations (5.2)–(5.4) and the interval-scaling remark (p. 506).
-/

open Finset Polynomial Real

namespace Lagrange

private noncomputable def rootAngle (n j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * π / (2 * (n : ℝ) + 2)

private lemma rootAngle_mem_Ioo {n j : ℕ} (hj : j ≤ n) : rootAngle n j ∈ Set.Ioo 0 π := by
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  refine ⟨by unfold rootAngle; positivity, ?_⟩
  unfold rootAngle
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ) + 2)).2
  calc
    (2 * (j : ℝ) + 1) * π ≤ (2 * (n : ℝ) + 1) * π := by gcongr
    _ < π * (2 * (n : ℝ) + 2) := by linarith only [pi_pos, mul_comm (n : ℝ) π]

private lemma firstKind_poly_eq (n : ℕ) :
    Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) =
      C ((2 : ℝ) ^ n) * nodal (range (n + 1)) (fun j => cos (rootAngle n j)) := by
  classical
  have hroots := Chebyshev.roots_T_real (n + 1)
  have hd := (range (n + 1)).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup (n + 1))
  rw [image_val_of_injOn hd] at hroots
  have hangle (j : ℕ) : (2 * (j : ℝ) + 1) * π / (2 * ((n + 1 : ℕ) : ℝ)) = rootAngle n j := by
    simp only [rootAngle, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  simp only [hangle] at hroots
  have hcard : (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).roots.card =
      (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).natDegree := by
    rw [hroots, Multiset.card_map, ← Finset.card, card_range, Chebyshev.natDegree_T,
      Int.natAbs_natCast]
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard, hroots, Multiset.map_map, nodal_eq,
    Chebyshev.leadingCoeff_T, Int.natAbs_natCast, Nat.add_sub_cancel]
  rfl

private lemma firstKind_derivative (n j : ℕ) :
    (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).derivative.eval (cos (rootAngle n j)) * sin (rootAngle n j) =
      ((n : ℝ) + 1) * (-1 : ℝ) ^ j := by
  have h := Chebyshev.U_real_cos (rootAngle n j) (((n + 1 : ℕ) : ℤ) - 1)
  push_cast at h
  rw [sub_add_cancel] at h
  rw [Chebyshev.T_derivative_eq_U, Int.cast_natCast, eval_mul, eval_natCast, mul_assoc]
  push_cast
  rw [h, show ((n : ℝ) + 1) * rootAngle n j = π / 2 + j * π by
      unfold rootAngle
      field_simp
      ring, sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

/-- The raw nodal weights at the `n + 1` Chebyshev roots, in decreasing order, have scale
`2 ^ n / (n + 1)` times the alternating sine weights. -/
public theorem nodalWeight_chebyshev_first (n : ℕ) {j : ℕ} (hj : j ∈ range (n + 1)) :
    let θ := fun k : ℕ => (2 * (k : ℝ) + 1) * π / (2 * (n : ℝ) + 2)
    nodalWeight (range (n + 1)) (fun k => cos (θ k)) j =
      (2 : ℝ) ^ n / ((n : ℝ) + 1) * ((-1 : ℝ) ^ j * sin (θ j)) := by
  change nodalWeight (range (n + 1)) (fun k => cos (rootAngle n k)) j =
    (2 : ℝ) ^ n / ((n : ℝ) + 1) * ((-1 : ℝ) ^ j * sin (rootAngle n j))
  have hθ := rootAngle_mem_Ioo (Nat.le_of_lt_succ (mem_range.mp hj))
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd := firstKind_derivative n j
  rw [firstKind_poly_eq n, derivative_C_mul, eval_mul, eval_C] at hd
  rw [nodalWeight_eq_eval_derivative_nodal hj, inv_eq_iff_eq_inv, mul_inv_rev, inv_div,
    mul_inv_rev, ← inv_pow, inv_neg, inv_one]
  apply (mul_left_cancel₀ (a := (2 : ℝ) ^ n * sin (rootAngle n j)) (by positivity))
  calc
    _ = (2 : ℝ) ^ n *
        (nodal (range (n + 1)) (fun k => cos (rootAngle n k))).derivative.eval
          (cos (rootAngle n j)) * sin (rootAngle n j) := by ring
    _ = ((n : ℝ) + 1) * (-1 : ℝ) ^ j := hd
    _ = _ := by field_simp

private lemma nodalWeight_interval (n : ℕ) (v : ℕ → ℝ) {a b : ℝ} {j : ℕ}
    (hj : j ∈ range (n + 1)) :
    nodalWeight (range (n + 1)) ((fun x : ℝ => a + (b - a) * (x + 1) / 2) ∘ v) j =
      ((2 : ℝ) ^ n / (b - a) ^ n) * nodalWeight (range (n + 1)) v j := by
  have hdiff (i : ℕ) :
      (a + (b - a) * (v j + 1) / 2) - (a + (b - a) * (v i + 1) / 2) =
        ((b - a) / 2) * (v j - v i) := by ring
  simp only [nodalWeight, Function.comp_apply, hdiff, mul_inv_rev, prod_mul_distrib, prod_const,
    card_erase_of_mem hj, card_range, Nat.add_sub_cancel, inv_div, div_pow]
  exact mul_comm _ _

end Lagrange
