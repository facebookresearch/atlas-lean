/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

/-!
# Riemann sums on a uniform mesh

For `f : ℝ → ℝ`, a start point `x₀`, a step `h > 0` and `k : ℕ`, the left Riemann sum
`h ∑_{i<k} f(x₀ + i h)` and the right Riemann sum `h ∑_{i<k} f(x₀ + (i + 1) h)` of `f` on
`[x₀, x₀ + k h]` bracket the integral `∫_{x₀}^{x₀ + k h} f` when `f` is monotone on that interval,
so that both differ from it by at most `h |f(x₀ + k h) - f(x₀)|`, and the averages of such an `f`
over `[x₁, x]` are monotone in `x`.
For `f` of class `C²` on `[0, 1]`, the right Riemann sums on the mesh `1 / M` satisfy
`∑_{i<M} f((i + 1)/M) = M ∫₀¹ f + (f(1) - f(0))/2 + O(1/M)`, by Mathlib's error bound for the
trapezoidal rule (`trapezoidal_error_le_of_c2`).

## Main results

* `sum_mul_le_integral_le_sum_mul_of_monotoneOn`: for `f` monotone on `[x₀, x₀ + k h]`,
  `h ∑_{i<k} f(x₀ + i h) ≤ ∫_{x₀}^{x₀ + k h} f ≤ h ∑_{i<k} f(x₀ + (i + 1) h)`.
* `sum_mul_le_integral_le_sum_mul_of_antitoneOn`: the reverse inequalities for `f` antitone on
  `[x₀, x₀ + k h]`.
* `abs_sum_mul_sub_integral_le_of_monotoneOn`, `abs_sum_mul_sub_integral_le_of_antitoneOn`: for `f`
  monotone, resp. antitone, on `[x₀, x₀ + k h]`, both Riemann sums differ from the integral by at
  most `h |f(x₀ + k h) - f(x₀)|`.
* `mul_integral_le_mul_integral_of_monotoneOn`, `mul_integral_le_mul_integral_of_antitoneOn`: the
  average of a monotone function over `[x₁, x]` is monotone in `x`.
* `tendsto_sum_sub_mul_integral_of_contDiffOn`: for `f` of class `C²` on `[0, 1]`,
  `∑_{i<M} f((i + 1)/M) - M ∫₀¹ f → (f(1) - f(0))/2` as `M → ∞`.
-/

@[expose] public section

open Set Filter Topology Finset

namespace MathlibExt.Analysis.Integration

variable {f : ℝ → ℝ} {x₀ h : ℝ} {k : ℕ}

-- Rescaling: for `h > 0`, `∫_0^k f(x₀ + y h) dy = h⁻¹ ∫_{x₀}^{x₀ + k h} f`.
private theorem integral_comp_affine (hh : 0 < h) :
    ∫ y in (0 : ℝ)..(0 + (k : ℝ)), f (x₀ + y * h) = h⁻¹ * ∫ x in x₀..x₀ + k * h, f x := by
  have e := intervalIntegral.integral_comp_mul_add (f := f) (a := 0) (b := 0 + (k : ℝ))
    hh.ne' x₀
  simp only [smul_eq_mul, mul_zero, zero_add] at e
  simp only [zero_add]
  rw [show (fun y : ℝ => f (x₀ + y * h)) = fun y => f (h * y + x₀) by
    funext y; ring_nf]
  rw [e, add_comm (h * (k : ℝ)) x₀, mul_comm h (k : ℝ)]

-- The image of `[0, k]` under `y ↦ x₀ + y h` lies in `[x₀, x₀ + k h]` when `h > 0`.
private theorem mem_Icc_affine (hh : 0 < h) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (0 + (k : ℝ))) :
    x₀ + y * h ∈ Icc x₀ (x₀ + k * h) := by
  simp only [zero_add, Set.mem_Icc] at hy
  constructor <;> nlinarith [hy.1, hy.2]

/-- **Riemann sums of a monotone function on a uniform mesh.** Let `h > 0`, `k : ℕ`, and let
`f : ℝ → ℝ` be monotone on `[x₀, x₀ + k h]`. Then the left Riemann sum is at most the integral and
the right Riemann sum at least the integral:

$$h\sum_{i<k} f(x_0 + i h) \le \int_{x_0}^{x_0 + k h} f \le h\sum_{i<k} f(x_0 + (i + 1) h).$$

Source: derived here from Mathlib's unit-step comparisons `MonotoneOn.sum_le_integral` and
`MonotoneOn.integral_le_sum` by the change of variables `x = x₀ + y h`. -/
theorem sum_mul_le_integral_le_sum_mul_of_monotoneOn (hh : 0 < h)
    (hf : MonotoneOn f (Icc x₀ (x₀ + k * h))) :
    (∑ i ∈ range k, f (x₀ + i * h)) * h ≤ ∫ x in x₀..x₀ + k * h, f x ∧
      ∫ x in x₀..x₀ + k * h, f x ≤ (∑ i ∈ range k, f (x₀ + (i + 1) * h)) * h := by
  have hF : MonotoneOn (fun y => f (x₀ + y * h)) (Icc 0 (0 + (k : ℝ))) := fun y hy z hz hyz =>
    hf (mem_Icc_affine hh hy) (mem_Icc_affine hh hz) (by nlinarith)
  have h1 := hF.sum_le_integral
  have h2 := hF.integral_le_sum
  rw [integral_comp_affine hh] at h1 h2
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h1 h2
  constructor
  · rw [le_inv_mul_iff₀ hh, mul_comm h] at h1
    exact h1
  · rw [inv_mul_le_iff₀ hh, mul_comm h] at h2
    exact h2

/-- **Riemann sums of an antitone function on a uniform mesh.** Let `h > 0`, `k : ℕ`, and let
`f : ℝ → ℝ` be antitone on `[x₀, x₀ + k h]`. Then the right Riemann sum is at most the integral
and the left Riemann sum at least the integral:

$$h\sum_{i<k} f(x_0 + (i + 1) h) \le \int_{x_0}^{x_0 + k h} f \le h\sum_{i<k} f(x_0 + i h).$$

Source: derived here from Mathlib's unit-step comparisons `AntitoneOn.sum_le_integral` and
`AntitoneOn.integral_le_sum` by the change of variables `x = x₀ + y h`. -/
theorem sum_mul_le_integral_le_sum_mul_of_antitoneOn (hh : 0 < h)
    (hf : AntitoneOn f (Icc x₀ (x₀ + k * h))) :
    (∑ i ∈ range k, f (x₀ + (i + 1) * h)) * h ≤ ∫ x in x₀..x₀ + k * h, f x ∧
      ∫ x in x₀..x₀ + k * h, f x ≤ (∑ i ∈ range k, f (x₀ + i * h)) * h := by
  have hF : AntitoneOn (fun y => f (x₀ + y * h)) (Icc 0 (0 + (k : ℝ))) := fun y hy z hz hyz =>
    hf (mem_Icc_affine hh hy) (mem_Icc_affine hh hz) (by nlinarith)
  have h1 := hF.sum_le_integral
  have h2 := hF.integral_le_sum
  rw [integral_comp_affine hh] at h1 h2
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h1 h2
  constructor
  · rw [le_inv_mul_iff₀ hh, mul_comm h] at h1
    exact h1
  · rw [inv_mul_le_iff₀ hh, mul_comm h] at h2
    exact h2

-- Telescoping: the right Riemann sum minus the left one is `h (f(x₀ + k h) - f(x₀))`.
private theorem sum_succ_sub_sum (f : ℝ → ℝ) (x₀ h : ℝ) (k : ℕ) :
    ∑ i ∈ range k, f (x₀ + ((i : ℝ) + 1) * h) - ∑ i ∈ range k, f (x₀ + (i : ℝ) * h) =
      f (x₀ + k * h) - f x₀ := by
  rw [← sum_sub_distrib]
  simpa using sum_range_sub (fun i : ℕ => f (x₀ + (i : ℝ) * h)) k

/-- **Error of the Riemann sums of a monotone function on a uniform mesh.** Let `h > 0`, `k : ℕ`,
and let `f : ℝ → ℝ` be monotone on `[x₀, x₀ + k h]`. Then the left Riemann sum
`h ∑_{i<k} f(x₀ + i h)` and the right Riemann sum `h ∑_{i<k} f(x₀ + (i + 1) h)` both differ from
`∫_{x₀}^{x₀ + k h} f` by at most `h (f(x₀ + k h) - f(x₀))`.

Source: derived here. -/
theorem abs_sum_mul_sub_integral_le_of_monotoneOn (hh : 0 < h)
    (hf : MonotoneOn f (Icc x₀ (x₀ + k * h))) :
    |(∑ i ∈ range k, f (x₀ + i * h)) * h - ∫ x in x₀..x₀ + k * h, f x| ≤
        (f (x₀ + k * h) - f x₀) * h ∧
      |(∑ i ∈ range k, f (x₀ + (i + 1) * h)) * h - ∫ x in x₀..x₀ + k * h, f x| ≤
        (f (x₀ + k * h) - f x₀) * h := by
  obtain ⟨h1, h2⟩ := sum_mul_le_integral_le_sum_mul_of_monotoneOn hh hf
  have hdiff : (∑ i ∈ range k, f (x₀ + ((i : ℝ) + 1) * h)) * h -
      (∑ i ∈ range k, f (x₀ + (i : ℝ) * h)) * h = (f (x₀ + k * h) - f x₀) * h := by
    rw [← sub_mul, sum_succ_sub_sum]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **Error of the Riemann sums of an antitone function on a uniform mesh.** Let `h > 0`, `k : ℕ`,
and let `f : ℝ → ℝ` be antitone on `[x₀, x₀ + k h]`. Then the left Riemann sum
`h ∑_{i<k} f(x₀ + i h)` and the right Riemann sum `h ∑_{i<k} f(x₀ + (i + 1) h)` both differ from
`∫_{x₀}^{x₀ + k h} f` by at most `h (f(x₀) - f(x₀ + k h))`.

Source: derived here. -/
theorem abs_sum_mul_sub_integral_le_of_antitoneOn (hh : 0 < h)
    (hf : AntitoneOn f (Icc x₀ (x₀ + k * h))) :
    |(∑ i ∈ range k, f (x₀ + i * h)) * h - ∫ x in x₀..x₀ + k * h, f x| ≤
        (f x₀ - f (x₀ + k * h)) * h ∧
      |(∑ i ∈ range k, f (x₀ + (i + 1) * h)) * h - ∫ x in x₀..x₀ + k * h, f x| ≤
        (f x₀ - f (x₀ + k * h)) * h := by
  obtain ⟨h1, h2⟩ := sum_mul_le_integral_le_sum_mul_of_antitoneOn hh hf
  have hdiff : (∑ i ∈ range k, f (x₀ + ((i : ℝ) + 1) * h)) * h -
      (∑ i ∈ range k, f (x₀ + (i : ℝ) * h)) * h = (f (x₀ + k * h) - f x₀) * h := by
    rw [← sub_mul, sum_succ_sub_sum]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **Averages of a monotone function increase with the interval.** Let `x₁ ≤ x ≤ x₂` and let
`f : ℝ → ℝ` be monotone on `[x₁, x₂]`. Then
`(x₂ - x₁) ∫_{x₁}^{x} f ≤ (x - x₁) ∫_{x₁}^{x₂} f`; for `x₁ < x` this says that the average of `f`
over `[x₁, x]` is at most its average over `[x₁, x₂]`.

Source: derived here, by comparing `f` with its value at `x` on `[x₁, x]` and on `[x, x₂]`. -/
theorem mul_integral_le_mul_integral_of_monotoneOn {x₁ x x₂ : ℝ}
    (hf : MonotoneOn f (Icc x₁ x₂)) (h₁ : x₁ ≤ x) (h₂ : x ≤ x₂) :
    (x₂ - x₁) * ∫ t in x₁..x, f t ≤ (x - x₁) * ∫ t in x₁..x₂, f t := by
  have hi : IntervalIntegrable f MeasureTheory.volume x₁ x₂ :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le (h₁.trans h₂)])
  have hi1 : IntervalIntegrable f MeasureTheory.volume x₁ x :=
    hi.mono_set (by
      rw [uIcc_of_le h₁, uIcc_of_le (h₁.trans h₂)]
      exact Icc_subset_Icc le_rfl h₂)
  have hi2 : IntervalIntegrable f MeasureTheory.volume x x₂ :=
    hi.mono_set (by
      rw [uIcc_of_le h₂, uIcc_of_le (h₁.trans h₂)]
      exact Icc_subset_Icc h₁ le_rfl)
  have hx : x ∈ Icc x₁ x₂ := ⟨h₁, h₂⟩
  have hA : ∫ t in x₁..x, f t ≤ (x - x₁) * f x := by
    have := intervalIntegral.integral_mono_on h₁ hi1 intervalIntegrable_const
      (fun t ht => hf ⟨ht.1, ht.2.trans h₂⟩ hx ht.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  have hB : (x₂ - x) * f x ≤ ∫ t in x..x₂, f t := by
    have := intervalIntegral.integral_mono_on h₂ intervalIntegrable_const hi2
      (fun t ht => hf hx ⟨h₁.trans ht.1, ht.2⟩ ht.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 h₂),
    mul_le_mul_of_nonneg_left hB (sub_nonneg.2 h₁)]

/-- **Averages of an antitone function decrease with the interval.** Let `x₁ ≤ x ≤ x₂` and let
`f : ℝ → ℝ` be antitone on `[x₁, x₂]`. Then
`(x - x₁) ∫_{x₁}^{x₂} f ≤ (x₂ - x₁) ∫_{x₁}^{x} f`; for `x₁ < x` this says that the average of `f`
over `[x₁, x]` is at least its average over `[x₁, x₂]`.

Source: derived here, from `mul_integral_le_mul_integral_of_monotoneOn` applied to `-f`. -/
theorem mul_integral_le_mul_integral_of_antitoneOn {x₁ x x₂ : ℝ}
    (hf : AntitoneOn f (Icc x₁ x₂)) (h₁ : x₁ ≤ x) (h₂ : x ≤ x₂) :
    (x - x₁) * ∫ t in x₁..x₂, f t ≤ (x₂ - x₁) * ∫ t in x₁..x, f t := by
  have := mul_integral_le_mul_integral_of_monotoneOn hf.neg h₁ h₂
  simp only [intervalIntegral.integral_neg, mul_neg, neg_le_neg_iff] at this
  exact this

-- For `f` of class `C²` on `[0, 1]`, the second derivative within `[0, 1]` is bounded on all
-- of `ℝ` (it vanishes off `[0, 1]`).
private theorem exists_bound_iteratedDerivWithin_two (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ ζ, ∀ x, |iteratedDerivWithin 2 f (uIcc 0 1) x| ≤ ζ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc zero_lt_one))
  refine ⟨max C 0, fun x => ?_⟩
  rw [Set.uIcc_of_le zero_le_one]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)
  · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])]
    simp

-- The right Riemann sum on the mesh `1 / M` through the trapezoidal error, for `M ≥ 1`.
private theorem sum_sub_mul_integral_eq (f : ℝ → ℝ) {M : ℕ} (hM : 0 < M) :
    ∑ i ∈ range M, f ((i + 1) / M) - M * ∫ x in (0 : ℝ)..1, f x =
      M * trapezoidal_error f M 0 1 + (f 1 - f 0) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [trapezoidal_error, trapezoidal_integral, Nat.add_sub_cancel, sum_range_succ]
  have hlast : ((n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  have hpts : ∀ i ∈ range n, f (0 + ((i : ℝ) + 1) * (1 - 0) / ((n + 1 : ℕ) : ℝ)) =
      f (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) := fun i _ => by
    congr 1; ring
  rw [sum_congr rfl hpts]
  push_cast at hlast ⊢
  rw [hlast]
  field_simp
  ring

/-- **Endpoint correction of uniform Riemann sums.** If `f : ℝ → ℝ` is of class `C²` on `[0, 1]`,
then as `M → ∞` through the natural numbers,

$$\sum_{i<M} f\Big(\frac{i + 1}{M}\Big) - M \int_0^1 f \longrightarrow \frac{f(1) - f(0)}{2}.$$

Source: derived here from Mathlib's error bound for the trapezoidal rule
(`trapezoidal_error_le_of_c2`): the difference equals `M` times the trapezoidal error, which is
`O(1/M)`, plus `(f(1) - f(0))/2`. -/
theorem tendsto_sum_sub_mul_integral_of_contDiffOn (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    Tendsto (fun M : ℕ => ∑ i ∈ range M, f ((i + 1) / M) - M * ∫ x in (0 : ℝ)..1, f x) atTop
      (𝓝 ((f 1 - f 0) / 2)) := by
  obtain ⟨ζ, hζ⟩ := exists_bound_iteratedDerivWithin_two hf
  have hf' : ContDiffOn ℝ 2 f (uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
  have hlim : Tendsto (fun M : ℕ => (M : ℝ) * trapezoidal_error f M 0 1) atTop (𝓝 0) := by
    have hζ0 : Tendsto (fun M : ℕ => ζ / (12 * (M : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (ζ / 12))
      refine this.congr fun M => ?_
      rw [div_div]
    refine squeeze_zero_norm' ?_ hζ0
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hb := trapezoidal_error_le_of_c2 hf' hζ hM
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hMpos]
    simp only [sub_zero, abs_one, one_pow, one_mul] at hb
    calc (M : ℝ) * |trapezoidal_error f M 0 1| ≤ M * (ζ / (12 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left hb hMpos.le
      _ = ζ / (12 * M) := by field_simp
  have := hlim.add_const ((f 1 - f 0) / 2)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [sum_sub_mul_integral_eq f hM]

end MathlibExt.Analysis.Integration
