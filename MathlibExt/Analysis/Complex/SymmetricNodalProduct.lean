/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Products over a symmetric range of integers

This file supports Lemme 5.2 of É. Gaudron and G. Rémond, *Théorème des périodes et degrés
minimaux d'isogénies*, read in arXiv:1105.1230v1, p. 15, which bounds the polynomial
`P = ∏_{j = 1 - S}^{S - 1} (X - j)` for an integer `S ≥ 1`. Lemme 5.2 itself is not stated in
this file.

* `P(z) = z ∏_{j = 1}^{S - 1} (z² - j²)`, over any commutative ring.
* Two consequences of Euler's product `sin πt = πt ∏_{j ≥ 1} (1 - t²/j²)`:
  `(S - 1)!² |sin πt| ≤ π |t| ∏_{j = 1}^{S - 1} |t² - j²|` for real `t` with `|t| ≤ S`, and,
  from the substitution `t = i` in Euler's product (not in that bound),
  `∏_{j = 1}^{n} (j² + 1) ≤ n!² sh(π)/π`.
* Bounds for the factors `z² - j²` near `1`, used for the upper bound of `|P|`.
* A product of nonnegative affine functions of `l ∈ [0, 1]` is at least the smaller of its values
  at `l = 0` and `l = 1`, by the weighted inequality of arithmetic and geometric means.
-/

@[expose] public section

open Filter Finset Topology
open scoped Real Nat

namespace SymmetricNodalProduct

-- `∏_{|j| ≤ S} (z - j) = z ∏_{j = 1}^{S} (z² - j²)`, over any commutative ring.
theorem prod_Ioo_sub_eq {R : Type*} [CommRing R] (S : ℕ) (z : R) :
    ∏ j ∈ Ioo (-((S : ℤ) + 1)) ((S : ℤ) + 1), (z - j) =
      z * ∏ j ∈ range S, (z ^ 2 - ((j : R) + 1) ^ 2) := by
  induction S with
  | zero =>
    rw [show Ioo (-(((0 : ℕ) : ℤ) + 1)) (((0 : ℕ) : ℤ) + 1) = {0} by
      ext j; simp only [mem_Ioo, mem_singleton]; omega]
    simp
  | succ n ih =>
    have hs : Ioo (-(((n + 1 : ℕ) : ℤ) + 1)) (((n + 1 : ℕ) : ℤ) + 1) =
        insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Ioo (-((n : ℤ) + 1)) ((n : ℤ) + 1))) := by
      ext j; simp only [mem_Ioo, mem_insert]; push_cast; omega
    rw [hs, prod_insert (by simp only [mem_insert, mem_Ioo]; omega),
      prod_insert (by simp only [mem_Ioo]; omega), ih, prod_range_succ]
    push_cast
    ring

-- For real `t` with `|t| ≤ S + 1`, `S!² |sin πt| ≤ π |t| ∏_{j = 1}^{S} |t² - j²|`: the factors
-- `1 - t²/j²` of Euler's product with `j > S` lie in `[0, 1]`.
theorem factorial_sq_mul_abs_sin_le {S : ℕ} {t : ℝ} (ht : |t| ≤ S + 1) :
    (S ! : ℝ) ^ 2 * |Real.sin (π * t)| ≤
      π * |t| * ∏ j ∈ range S, |t ^ 2 - ((j : ℝ) + 1) ^ 2| := by
  have hfac : ∏ j ∈ range S, |t ^ 2 - ((j : ℝ) + 1) ^ 2| =
      (S ! : ℝ) ^ 2 * ∏ j ∈ range S, |1 - t ^ 2 / ((j : ℝ) + 1) ^ 2| := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have hj : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    rw [show t ^ 2 - ((j : ℝ) + 1) ^ 2 = ((j : ℝ) + 1) ^ 2 * -(1 - t ^ 2 / ((j : ℝ) + 1) ^ 2) by
      field_simp; ring, abs_mul, abs_neg, abs_of_pos hj]
    push_cast
    ring
  have key : |Real.sin (π * t)| ≤ π * |t| * ∏ j ∈ range S, |1 - t ^ 2 / ((j : ℝ) + 1) ^ 2| := by
    refine le_of_tendsto (Real.tendsto_euler_sin_prod t).abs
      (eventually_atTop.2 ⟨S, fun n hn => ?_⟩)
    calc |π * t * ∏ j ∈ range n, (1 - t ^ 2 / ((j : ℝ) + 1) ^ 2)|
        = π * |t| * ((∏ j ∈ range S, |1 - t ^ 2 / ((j : ℝ) + 1) ^ 2|) *
            ∏ j ∈ Ico S n, |1 - t ^ 2 / ((j : ℝ) + 1) ^ 2|) := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_prod, prod_range_mul_prod_Ico _ hn]
      _ ≤ π * |t| * ((∏ j ∈ range S, |1 - t ^ 2 / ((j : ℝ) + 1) ^ 2|) * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (prod_nonneg fun _ _ => abs_nonneg _)) (by positivity)
          refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
          have hj' : (S : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
          have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
          have h1 : t ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg t) (by linarith) 2
          have h2 : t ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 1 := (div_le_one hpos).2 h1
          have h3 : 0 ≤ t ^ 2 / ((j : ℝ) + 1) ^ 2 := by positivity
          rw [abs_le]
          constructor <;> linarith
      _ = π * |t| * ∏ j ∈ range S, |1 - t ^ 2 / ((j : ℝ) + 1) ^ 2| := by rw [mul_one]
  rw [hfac]
  calc (S ! : ℝ) ^ 2 * |Real.sin (π * t)|
      ≤ (S ! : ℝ) ^ 2 * (π * |t| * ∏ j ∈ range S, |1 - t ^ 2 / ((j : ℝ) + 1) ^ 2|) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

-- `∏_{j = 1}^{n} (j² + 1) ≤ n!² sh(π)/π`: the partial products of
-- `sh π = π ∏_{j ≥ 1} (1 + 1/j²)`, Euler's product for the sine at `i`, increase to their limit.
theorem prod_sq_add_one_le (n : ℕ) :
    ∏ j ∈ range n, (((j : ℝ) + 1) ^ 2 + 1) ≤ (n ! : ℝ) ^ 2 * (Real.sinh π / π) := by
  have hmono : Monotone fun m => ∏ j ∈ range m, (1 + 1 / ((j : ℝ) + 1) ^ 2) :=
    monotone_nat_of_le_succ fun m => by
      rw [prod_range_succ]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
        (le_add_of_nonneg_right (by positivity))
  have hlim : Tendsto (fun m => ∏ j ∈ range m, (1 + 1 / ((j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.sinh π / π)) := by
    have hπI : (π : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    have h := (Complex.tendsto_euler_sin_prod Complex.I).div_const ((π : ℂ) * Complex.I)
    have h2 : Tendsto (fun m => ((∏ j ∈ range m, (1 + 1 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ)) atTop
        (𝓝 ((Real.sinh π / π : ℝ) : ℂ)) := by
      have e1 : ∀ m : ℕ, ((π : ℂ) * Complex.I *
          ∏ j ∈ range m, (1 - Complex.I ^ 2 / ((j : ℂ) + 1) ^ 2)) / ((π : ℂ) * Complex.I) =
            ((∏ j ∈ range m, (1 + 1 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ) := fun m => by
        rw [mul_div_cancel_left₀ _ hπI]
        push_cast
        refine prod_congr rfl fun j _ => ?_
        rw [Complex.I_sq]
        ring
      have e2 : Complex.sin ((π : ℂ) * Complex.I) / ((π : ℂ) * Complex.I) =
          ((Real.sinh π / π : ℝ) : ℂ) := by
        rw [Complex.sin_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero]
        push_cast
        rfl
      rw [← e2]
      simpa only [e1] using h
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp h2
  have heq : ∏ j ∈ range n, (((j : ℝ) + 1) ^ 2 + 1) =
      (n ! : ℝ) ^ 2 * ∏ j ∈ range n, (1 + 1 / ((j : ℝ) + 1) ^ 2) := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hmono.ge_of_tendsto hlim n) (by positivity)

-- If `‖z - 1‖ ≤ 1/2`, then `‖z‖ ‖z² - 1‖ ≤ 2`.
theorem norm_mul_norm_sq_sub_one_le {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖z‖ * ‖z ^ 2 - 1‖ ≤ 2 := by
  have h1 : ‖z‖ ≤ 3 / 2 := by
    calc ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  have h2 : ‖z + 1‖ ≤ 5 / 2 := by
    calc ‖z + 1‖ = ‖(z - 1) + 2‖ := by congr 1; ring
      _ ≤ ‖z - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 2 := by norm_num; linarith
  rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, norm_mul]
  calc ‖z‖ * (‖z - 1‖ * ‖z + 1‖) ≤ 3 / 2 * (1 / 2 * (5 / 2)) := by gcongr
    _ ≤ 2 := by norm_num

-- If `‖z - 1‖ ≤ 1/2` and `c ≥ 2`, then `‖z² - c²‖ ≤ c² + 1`: with `z = x + iy`, this amounts to
-- `(x² + y²)² - 1 ≤ 2c² (1 + x² - y²)`, where `x² + y² ≤ 9/4` and `x² ≥ y²`.
theorem norm_sq_sub_sq_le {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) {c : ℝ} (hc : 2 ≤ c) :
    ‖z ^ 2 - (c : ℂ) ^ 2‖ ≤ c ^ 2 + 1 := by
  have hz2 : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] at h
    nlinarith [h]
  have hx1 : 1 / 2 ≤ z.re := by nlinarith [sq_nonneg z.im]
  have hx2 : z.re ≤ 3 / 2 := by nlinarith [sq_nonneg z.im]
  have hr : z.re ^ 2 + z.im ^ 2 ≤ 9 / 4 := by nlinarith
  have hd : 0 ≤ z.re ^ 2 - z.im ^ 2 := by nlinarith
  have hr2 : (z.re ^ 2 + z.im ^ 2) ^ 2 ≤ 81 / 16 := by
    have h0 : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
    nlinarith
  have hc2 : 4 ≤ c ^ 2 := by nlinarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ c ^ 2) hd]

-- A product of nonnegative affine functions of `l ∈ [0, 1]` is at least the smaller of its values
-- at `l = 0` and `l = 1`: each factor is at least `a^(1 - l) b^l`, by the weighted inequality of
-- arithmetic and geometric means.
theorem min_prod_le_prod_affine {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    min (∏ i ∈ s, a i) (∏ i ∈ s, b i) ≤ ∏ i ∈ s, ((1 - l) * a i + l * b i) := by
  have hA : 0 ≤ ∏ i ∈ s, a i := prod_nonneg ha
  have hB : 0 ≤ ∏ i ∈ s, b i := prod_nonneg hb
  have hm : 0 ≤ min (∏ i ∈ s, a i) (∏ i ∈ s, b i) := le_min hA hB
  calc min (∏ i ∈ s, a i) (∏ i ∈ s, b i)
      = min (∏ i ∈ s, a i) (∏ i ∈ s, b i) ^ (1 - l) *
          min (∏ i ∈ s, a i) (∏ i ∈ s, b i) ^ l := by
        rw [← Real.rpow_add' hm (by norm_num), sub_add_cancel, Real.rpow_one]
    _ ≤ (∏ i ∈ s, a i) ^ (1 - l) * (∏ i ∈ s, b i) ^ l :=
        mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) (by linarith))
          (Real.rpow_le_rpow hm (min_le_right _ _) hl0) (Real.rpow_nonneg hm _)
          (Real.rpow_nonneg hA _)
    _ = ∏ i ∈ s, (a i ^ (1 - l) * b i ^ l) := by
        rw [prod_mul_distrib, Real.finsetProd_rpow s a ha, Real.finsetProd_rpow s b hb]
    _ ≤ ∏ i ∈ s, ((1 - l) * a i + l * b i) :=
        prod_le_prod₀ (fun i hi => mul_nonneg (Real.rpow_nonneg (ha i hi) _)
          (Real.rpow_nonneg (hb i hi) _)) fun i hi =>
          Real.geom_mean_le_arith_mean2_weighted (by linarith) hl0 (ha i hi) (hb i hi) (by ring)

end SymmetricNodalProduct
