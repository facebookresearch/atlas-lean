/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Barycentric weights on an equispaced grid

Sections 4–5 of J.-P. Berrut and L. N. Trefethen, “Barycentric Lagrange
Interpolation”, *SIAM Review* **46** (2004), 501–517, give the raw weights,
their signed-binomial normalization (5.1), and cancellation in the second
formula (4.2). The exact ratio and its square-root correction below sharpen
the paper's description of exponential variation.
-/

open Finset Filter Asymptotics

namespace Lagrange

private lemma prod_differences (j k : ℕ) :
    (∏ i ∈ (range (j + k + 1)).erase j, ((j : ℝ) - i)) =
      (j.factorial : ℝ) * ((-1 : ℝ) ^ k * k.factorial) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [range_add_one, erase_insert notMem_range_self, ← Nat.descFactorial_self j,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun i hi => (Nat.cast_sub (mem_range.mp hi).le).symm
  | succ k ih =>
    rw [show j + (k + 1) + 1 = (j + k + 1) + 1 by omega, range_add_one,
      erase_insert_of_ne (by omega : j + k + 1 ≠ j), prod_insert, ih, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add_one, pow_succ]
    · push_cast
      ring
    · simp

private lemma grid_weight (a h : ℝ) (hh : 0 < h) {n j : ℕ} (hj : j ≤ n) :
    nodalWeight (range (n + 1)) (fun i : ℕ => a + i * h) j =
      (-1 : ℝ) ^ (n - j) * n.choose j / (h ^ n * n.factorial) := by
  have hj' : j ∈ range (n + 1) := mem_range.mpr (by omega)
  have hd := prod_differences j (n - j)
  rw [Nat.add_sub_of_le hj] at hd
  have hf : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  rw [nodalWeight, prod_inv_distrib]
  simp_rw [show ∀ i : ℕ, a + j * h - (a + i * h) = ((j : ℝ) - i) * h by intro i; ring]
  rw [prod_mul_distrib, prod_const, card_erase_of_mem hj', card_range, Nat.add_sub_cancel, hd]
  rw [← hf, mul_inv_rev, mul_inv_rev, mul_inv_rev]
  simp only [← inv_pow, inv_neg, inv_one]
  have hc : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hj)
  field_simp [hc]
  rw [← mul_pow, div_mul_cancel₀ _ hh.ne', one_pow]

private lemma even_middle_theta :
    (fun m : ℕ => ((2 * m).choose m : ℝ)) =Θ[atTop]
      fun m => (2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m) := by
  let S (m : ℕ) := Real.sqrt (2 * m * Real.pi) * ((m : ℝ) / Real.exp 1) ^ m
  have hs : (fun m : ℕ => (m.factorial : ℝ)) ~[atTop] S := Stirling.factorial_isEquivalent_stirling
  have hd : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' (by decide)
  -- Compare the factorial ratio (2m)!/(m!)² with the same ratio of Stirling approximants.
  have he := (hs.comp_tendsto hd).isTheta.div (hs.isTheta.pow 2)
  have hf (m : ℕ) : ((2 * m).choose m : ℝ) = ((2 * m).factorial : ℝ) / (m.factorial : ℝ) ^ 2 := by
    apply (eq_div_iff (by positivity)).2
    rw [sq, ← mul_assoc]
    exact_mod_cast (by simpa only [two_mul, Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega))
  simp_rw [hf]
  refine he.trans <| (EventuallyEq.trans_isTheta ?_
    (isTheta_rfl.const_mul_left (c := Real.sqrt 2 / Real.sqrt Real.pi) (by positivity)))
  filter_upwards [eventually_gt_atTop 0] with m hm
  change S (2 * m) / S m ^ 2 = _
  dsimp [S]
  push_cast
  rw [show 2 * (2 * (m : ℝ)) * Real.pi = (2 : ℝ) ^ 2 * (m * Real.pi) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), mul_pow,
    Real.sq_sqrt (by positivity),
    show (2 * (m : ℝ)) / Real.exp 1 = 2 * (m / Real.exp 1) by ring, mul_pow,
    ← pow_mul ((m : ℝ) / Real.exp 1) m 2, Nat.mul_comm m 2]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  field_simp
  nlinarith [Real.sq_sqrt hm'.le, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma theta_of_bounds {f g : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ 0 ≤ g n ∧ f n ≤ 2 * g n ∧ g n ≤ 2 * f n) :
    f =Θ[atTop] g := by
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [h] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn.1, abs_of_nonneg hn.2.1] using hn.2.2.1
  · apply IsBigO.of_bound 2
    filter_upwards [h] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn.1, abs_of_nonneg hn.2.1] using hn.2.2.2

private lemma middle_round_down (n : ℕ) :
    (2 * (n / 2)).choose (n / 2) ≤ n.choose (n / 2) ∧
    n.choose (n / 2) ≤ 2 * (2 * (n / 2)).choose (n / 2) := by
  set m := n / 2 with hm
  have hpar : n = 2 * m ∨ n = 2 * m + 1 := by omega
  refine ⟨Nat.choose_le_choose m (by omega), ?_⟩
  rcases hpar with he | ho
  · rw [he]
    omega
  · rw [ho]
    have h := Nat.choose_mul_succ_eq (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at h
    apply Nat.le_of_mul_le_mul_right (c := m + 1) _ (by omega)
    rw [← h]
    calc
      _ ≤ (2 * m).choose m * (2 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

private lemma middle_theta :
    (fun n : ℕ => (n.choose (n / 2) : ℝ)) =Θ[atTop] fun n => (2 : ℝ) ^ n / Real.sqrt n := by
  let C (n : ℕ) : ℝ := (2 * n).choose n
  let G (n : ℕ) := (2 : ℝ) ^ n / Real.sqrt n
  have hh := Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)
  have he : (fun n => C (n / 2)) =Θ[atTop] fun n => G (2 * (n / 2)) :=
    ⟨by simpa [C, G, Function.comp_def] using even_middle_theta.1.comp_tendsto hh,
     by simpa [C, G, Function.comp_def] using even_middle_theta.2.comp_tendsto hh⟩
  refine IsTheta.trans (g := fun n => C (n / 2)) (theta_of_bounds ?_) (he.trans ?_)
  · filter_upwards with n
    obtain ⟨hl, hu⟩ := middle_round_down n
    dsimp [C]
    exact ⟨by positivity, by positivity, by exact_mod_cast hu, by exact_mod_cast (by omega :
      (2 * (n / 2)).choose (n / 2) ≤ 2 * n.choose (n / 2))⟩
  · apply theta_of_bounds
    filter_upwards [eventually_ge_atTop 2] with n hn
    set k := 2 * (n / 2) with hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpar : n = k ∨ n = k + 1 := by omega
    rcases hpar with heq | heq <;> rw [heq] <;> dsimp [G]
    · exact ⟨by positivity, by positivity, by linarith [show 0 ≤ (2 : ℝ) ^ k / √k by positivity],
        by linarith [show 0 ≤ (2 : ℝ) ^ k / √k by positivity]⟩
    · rw [pow_succ, Nat.cast_add_one]
      have hlo : √(k : ℝ) ≤ √(k + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hhi : √(k + 1 : ℝ) ≤ 2 * √(k : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      refine ⟨by positivity, by positivity, ?_, ?_⟩ <;>
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      · nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ (2 : ℝ) ^ k),
          mul_pos (by positivity : 0 < (2 : ℝ) ^ k) (Real.sqrt_pos.2 hk')]
      · nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (2 : ℝ) ^ k)]

private lemma magnitude_ratio (a h : ℝ) (hh : 0 < h) (n : ℕ) :
    let s := range (n + 1)
    let mag := fun j => |nodalWeight s (fun i : ℕ => a + i * h) j|
    let hs : s.Nonempty := ⟨0, by simp [s]⟩
    s.sup' hs mag / s.inf' hs mag = n.choose (n / 2) := by
  intro s mag hs
  let D := h ^ n * (n.factorial : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hw {j : ℕ} (hj : j ∈ s) : mag j = n.choose j / D := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [mag, s, grid_weight a h hh hj', abs_div, abs_mul, abs_pow, abs_of_pos hD, D]
  have hmid : n / 2 ∈ s := mem_range.mpr (by omega)
  have hz : 0 ∈ s := mem_range.mpr (by omega)
  have hmax : s.sup' hs mag = mag (n / 2) := by
    refine (sup'_le hs mag fun j hj => ?_).antisymm (le_sup' mag hmid)
    rw [hw hj, hw hmid]
    gcongr
    exact_mod_cast Nat.choose_le_middle j n
  have hmin : s.inf' hs mag = mag 0 := by
    refine (inf'_le mag hz).antisymm (le_inf' hs mag fun j hj => ?_)
    rw [hw hz, hw hj, Nat.choose_zero_right]
    gcongr
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [hmax, hmin, hw hmid, hw hz, Nat.choose_zero_right, Nat.cast_one, div_div_div_cancel_right₀]
  · exact div_one _
  · exact hD.ne'

private lemma scale_quotient (s : Finset ℕ) (v y w : ℕ → ℝ) (x c : ℝ) (hc : c ≠ 0) :
    (∑ j ∈ s, c * w j * (x - v j)⁻¹ * y j) / (∑ j ∈ s, c * w j * (x - v j)⁻¹) =
    (∑ j ∈ s, w j * (x - v j)⁻¹ * y j) / (∑ j ∈ s, w j * (x - v j)⁻¹) := by
  simp_rw [mul_assoc c, ← mul_sum]
  exact mul_div_mul_left _ _ hc

private lemma weight_common_factor (a h : ℝ) (hh : 0 < h) {n j : ℕ} (hj : j ≤ n) :
    nodalWeight (range (n + 1)) (fun i : ℕ => a + i * h) j =
      ((-1 : ℝ) ^ n / (h ^ n * n.factorial)) * ((-1 : ℝ) ^ j * n.choose j) := by
  rw [grid_weight a h hh hj]
  have hs : (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ n * (-1) ^ j := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two (n - j), neg_one_pow_eq_pow_mod_two (n + j)]
    congr 1
    omega
  rw [hs]
  ring

/-- For `n + 1` equally spaced nodes on a real interval `a < b`, `n ≥ 1`, the raw nodal weight
at `j ≤ n` is `(-1)^(n-j) * choose n j / (h^n n!)`, where `h = (b-a)/n`. Thus the signed
binomial weights `(-1)^j * choose n j` differ from the raw weights by a common nonzero factor.
Off the nodes, any nonzero multiple of the signed binomial weights gives the actual Lagrange
interpolant in the second barycentric formula, for arbitrary data. The ratio of the largest to
the smallest absolute **raw** weight is `choose n (n/2)`. As `n` tends to infinity through all
natural numbers, this ratio is of order `2^n / √n`. -/
public theorem equispaced_barycentric_weights {a b : ℝ} (hab : a < b) :
    let s (n : ℕ) := range (n + 1)
    let h (n : ℕ) := (b - a) / n
    let v (n j : ℕ) := a + j * h n
    let w (n : ℕ) := nodalWeight (s n) (v n)
    let u (n j : ℕ) := (-1 : ℝ) ^ j * n.choose j
    let ratio (n : ℕ) :=
      let hs : (s n).Nonempty := ⟨0, by simp [s]⟩
      (s n).sup' hs (fun j => |w n j|) / (s n).inf' hs (fun j => |w n j|)
    (∀ n : ℕ, 0 < n →
      (∀ j ≤ n, w n j = (-1 : ℝ) ^ (n - j) * n.choose j / (h n ^ n * n.factorial) ∧
        w n j = ((-1 : ℝ) ^ n / (h n ^ n * n.factorial)) * u n j) ∧
      (∀ (x : ℝ), (∀ j ∈ s n, x ≠ v n j) → ∀ (y : ℕ → ℝ) (c : ℝ), c ≠ 0 →
        (interpolate (s n) (v n) y).eval x =
          (∑ j ∈ s n, c * u n j * (x - v n j)⁻¹ * y j) /
            (∑ j ∈ s n, c * u n j * (x - v n j)⁻¹)) ∧
      ratio n = n.choose (n / 2)) ∧
    ratio =Θ[atTop] (fun n : ℕ => (2 : ℝ) ^ n / Real.sqrt n) := by
  intro s h v w u ratio
  have hh {n : ℕ} (hn : 0 < n) : 0 < h n := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hr {n : ℕ} (hn : 0 < n) : ratio n = n.choose (n / 2) := magnitude_ratio a _ (hh hn) n
  constructor
  · intro n hn
    let d := (-1 : ℝ) ^ n / (h n ^ n * n.factorial)
    have hd : d ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (by have := hh hn; positivity)
    have hw {j : ℕ} (hj : j ≤ n) : w n j = d * u n j := weight_common_factor a _ (hh hn) hj
    refine ⟨fun j hj => ⟨grid_weight a _ (hh hn) hj, hw hj⟩, ?_, hr hn⟩
    intro x hx y c hc
    have hinj : Function.Injective (v n) := fun _ _ hij =>
      Nat.cast_injective (R := ℝ) ((mul_left_inj' (hh hn).ne').mp (add_left_cancel hij))
    rw [eval_interpolate_not_at_node' y hinj.injOn hx, scale_quotient _ _ _ _ _ _ hc,
      ← scale_quotient (s n) (v n) y (u n) x d hd]
    congr 1 <;> apply sum_congr rfl <;> intro j hj <;>
      rw [← hw (Nat.le_of_lt_succ (mem_range.mp hj))]
  · apply EventuallyEq.trans_isTheta _ middle_theta
    filter_upwards [eventually_gt_atTop 0] with n hn using hr hn

end Lagrange
