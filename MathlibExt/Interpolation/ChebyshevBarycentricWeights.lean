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
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal

/-!
# Barycentric weights for Chebyshev points

The first-kind calculation uses the roots of `T_(n+1)`. The second-kind calculation
uses the extrema of `T_n`, including its two endpoints.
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

private theorem nodalWeight_chebyshev_first (n : ℕ) {j : ℕ} (hj : j ∈ range (n + 1)) :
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

private theorem nodalWeight_chebyshev_second {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ range (n + 1)) :
    nodalWeight (range (n + 1)) (Chebyshev.node n) j =
      ((2 : ℝ) ^ (n - 1) / n) * ((-1 : ℝ) ^ j * (if j = 0 ∨ j = n then 1 / 2 else 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd := Chebyshev.eval_derivative_extremaNodal_node hn (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [Chebyshev.extremaNodal_eq hn, derivative_C_mul, eval_mul, eval_C] at hd
  rw [nodalWeight_eq_eval_derivative_nodal hj, inv_eq_iff_eq_inv]
  apply (mul_left_cancel₀ (a := (n : ℝ) * 2 ^ (n - 1)) (by positivity))
  rw [hd, mul_inv_rev, inv_div, mul_inv_rev, ← inv_pow, inv_neg, inv_one]
  split <;> norm_num <;> field_simp

private lemma one_le_mul_sin_rootAngle {n j : ℕ} (hj : j ≤ n) :
    1 ≤ ((n : ℝ) + 1) * sin (rootAngle n j) := by
  let t := rootAngle n j
  let a := π / (2 * (n : ℝ) + 2)
  let d := min t (π - t)
  have hden : 0 < 2 * (n : ℝ) + 2 := by positivity
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have had : a ≤ d := by
    apply le_min
    · exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (Nat.cast_nonneg j) pi_pos.le])
        hden.le
    · dsimp [a, t, rootAngle]
      change π / (2 * (n : ℝ) + 2) ≤ π - (2 * (j : ℝ) + 1) * π / (2 * (n : ℝ) + 2)
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have hd : d ≤ π / 2 := by
    by_cases h : t ≤ π / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hsin : sin d = sin t := by
    rcases le_total t (π - t) with h | h
    · rw [show d = t from min_eq_left h]
    · rw [show d = π - t from min_eq_right h, sin_pi_sub]
  have hlo := (mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ 2 / π)).trans
    (mul_le_sin ((show 0 ≤ a by dsimp [a]; positivity).trans had) hd)
  rw [hsin, show 2 / π * a = 1 / ((n : ℝ) + 1) by dsimp [a]; field_simp [pi_ne_zero],
    one_div] at hlo
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < (n : ℝ) + 1)).mp hlo

/-- For `n + 1` Chebyshev points, the first-kind weights are proportional to the alternating
sines of the node angles, and the second-kind weights are proportional to alternating signs
with half weight at the two endpoints. Each proportionality uses a single positive factor.
Within the two families, the ratio of the magnitudes of any two weights is at most `n + 1`
and `2`, respectively. The increasing affine map from `[-1, 1]` to `[a, b]` multiplies the
unnormalized weights by `2^n / (b - a)^n`.

See J.-P. Berrut and L. N. Trefethen,
[*Barycentric Lagrange Interpolation*](https://people.maths.ox.ac.uk/trefethen/barycentric.pdf),
*SIAM Review* **46** (2004), 501–517, §5, equations (5.2)–(5.4) and the interval-scaling
remark (p. 506). -/
public theorem chebyshev_barycentric_weights (n : ℕ) (hn : 1 ≤ n) :
    let s := range (n + 1)
    let θ := fun j : ℕ => (2 * (j : ℝ) + 1) * π / (2 * (n : ℝ) + 2)
    let x₁ := fun j : ℕ => cos (θ j)
    let x₂ := Chebyshev.node n
    let δ := fun j : ℕ => if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ j ∈ s, nodalWeight s x₁ j = c₁ * ((-1 : ℝ) ^ j * sin (θ j))) ∧
      (∀ j ∈ s, nodalWeight s x₂ j = c₂ * ((-1 : ℝ) ^ j * δ j))) ∧
    (∀ i ∈ s, ∀ j ∈ s,
      |nodalWeight s x₁ i| ≤ ((n : ℝ) + 1) * |nodalWeight s x₁ j| ∧
      |nodalWeight s x₂ i| ≤ 2 * |nodalWeight s x₂ j|) ∧
    (∀ a b : ℝ, a < b →
      let move := fun x : ℝ => a + (b - a) * (x + 1) / 2
      let scale := (2 : ℝ) ^ n / (b - a) ^ n
      ∀ j ∈ s,
        nodalWeight s (move ∘ x₁) j = scale * nodalWeight s x₁ j ∧
        nodalWeight s (move ∘ x₂) j = scale * nodalWeight s x₂ j) := by
  intro s θ x₁ x₂ δ
  let c₁ : ℝ := 2 ^ n / ((n : ℝ) + 1)
  let c₂ : ℝ := 2 ^ (n - 1) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hw₁ (j : ℕ) (hj : j ∈ s) : nodalWeight s x₁ j = c₁ * ((-1 : ℝ) ^ j * sin (θ j)) :=
    nodalWeight_chebyshev_first n hj
  have hw₂ (j : ℕ) (hj : j ∈ s) : nodalWeight s x₂ j = c₂ * ((-1 : ℝ) ^ j * δ j) :=
    nodalWeight_chebyshev_second hn hj
  refine ⟨⟨c₁, c₂, hc₁, hc₂, hw₁, hw₂⟩, ?_, ?_⟩
  · have hmag₁ (j : ℕ) (hj : j ∈ s) : |nodalWeight s x₁ j| = c₁ * sin (θ j) := by
      have ht := rootAngle_mem_Ioo (Nat.le_of_lt_succ (mem_range.mp hj))
      have hs : 0 < sin (θ j) := sin_pos_of_pos_of_lt_pi ht.1 ht.2
      simp [hw₁ j hj, abs_mul, abs_pow, abs_of_pos hc₁, abs_of_pos hs]
    have hδ (j : ℕ) : (1 / 2 : ℝ) ≤ δ j ∧ δ j ≤ 1 := by
      dsimp [δ]
      split <;> norm_num
    have hmag₂ (j : ℕ) (hj : j ∈ s) : |nodalWeight s x₂ j| = c₂ * δ j := by
      have hp : 0 ≤ δ j := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hδ j).1
      simp [hw₂ j hj, abs_mul, abs_pow, abs_of_pos hc₂, abs_of_nonneg hp]
    intro i hi j hj
    constructor
    · rw [hmag₁ i hi, hmag₁ j hj, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hc₁.le
      exact (sin_le_one _).trans (one_le_mul_sin_rootAngle (Nat.le_of_lt_succ (mem_range.mp hj)))
    · rw [hmag₂ i hi, hmag₂ j hj, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((hδ i).2.trans (by linarith [(hδ j).1])) hc₂.le
  · intro a b _ move scale j hj
    exact ⟨nodalWeight_interval n x₁ hj, nodalWeight_interval n x₂ hj⟩

end Lagrange
