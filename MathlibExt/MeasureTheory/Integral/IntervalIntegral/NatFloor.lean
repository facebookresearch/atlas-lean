/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interval integrals of functions of the integer part

For `f : ℕ → E` with values in a normed group, the step function `x ↦ f ⌊x⌋₊` (with `⌊x⌋₊ = 0` for
`x < 0`) is interval integrable on every interval. For `E` a complete real normed space, its
integral over `[n, n + 1]` is `f n`, and so its integral from `0` to a natural number `N` is
`∑_{j < N} f j`; when `f 0 = 0`, its integral from `0` to `X ≥ 1` is the integral from `0` to
`X - 1` of `x ↦ f (⌊x⌋₊ + 1)`. For positive real masses `h n` with sum `S`,
the function `Y ↦ ∫₀^Y h ⌊x⌋₊` takes each value `s ∈ (0, S)` at exactly one `Y > 0`.

## Main results

* `intervalIntegrable_comp_natFloor`: `x ↦ f ⌊x⌋₊` is interval integrable on every interval.
* `intervalIntegral.integral_comp_natFloor_succ`: `∫_n^{n + 1} f ⌊x⌋₊ dx = f n`.
* `intervalIntegral.integral_comp_natFloor_eq_sum`: `∫₀^N f ⌊x⌋₊ dx = ∑_{j < N} f j`.
* `intervalIntegral.integral_comp_natFloor_eq_integral_sub_one`: for `f 0 = 0` and `X ≥ 1`,
  `∫₀^X f ⌊x⌋₊ dx = ∫₀^{X - 1} f (⌊x⌋₊ + 1) dx`.
* `existsUnique_pos_integral_comp_natFloor_eq`: for positive masses `h n` with sum `S` and
  `0 < s < S`, exactly one `Y > 0` has `∫₀^Y h ⌊x⌋₊ dx = s`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **A function of the integer part is interval integrable.** For every `f : ℕ → E` and all real
`a`, `b`, the step function `x ↦ f ⌊x⌋₊` is interval integrable on `[a, b]`.

Source: derived here: on `[a, b]` the step function takes the finitely many values `f j` with
`j ≤ ⌊max |a| |b|⌋₊`. -/
theorem intervalIntegrable_comp_natFloor (f : ℕ → E) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => f ⌊x⌋₊) volume a b := by
  have hm : StronglyMeasurable (fun x : ℝ => f ⌊x⌋₊) :=
    StronglyMeasurable.of_discrete.comp_measurable Nat.measurable_floor
  refine (intervalIntegrable_const
    (c := ∑ j ∈ Finset.range (⌊max |a| |b|⌋₊ + 1), ‖f j‖)).mono_fun' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun x hx => ?_))
  have hx' : x ≤ max |a| |b| :=
    (Set.mem_uIoc.1 hx |>.elim (fun h => h.2.trans (le_max_of_le_right (le_abs_self b)))
      (fun h => h.2.trans (le_max_of_le_left (le_abs_self a))))
  exact Finset.single_le_sum (f := fun j => ‖f j‖) (fun j _ => norm_nonneg (f j))
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor hx')))

namespace intervalIntegral

variable [CompleteSpace E]

/-- **The integral of a function of the integer part over `[n, n + 1]`.** For every `f : ℕ → E`,
with `E` complete, and natural number `n`, `∫_n^{n + 1} f ⌊x⌋₊ dx = f n`.

Source: derived here: the integrand is `f n` on `(n, n + 1)`. -/
theorem integral_comp_natFloor_succ (f : ℕ → E) (n : ℕ) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f ⌊x⌋₊ = f n := by
  rw [integral_of_le (by push_cast; linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => f n) (fun x hx => ?_)]
  · rw [setIntegral_const, Real.volume_real_Ioo_of_le (by push_cast; linarith)]
    simp
  · have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx.1.le
    simp only
    rw [(Nat.floor_eq_iff hx0).2 ⟨hx.1.le, by exact_mod_cast hx.2⟩]

/-- **The integral of a function of the integer part up to a natural number.** For every
`f : ℕ → E`, with `E` complete, and natural number `N`, `∫₀^N f ⌊x⌋₊ dx = ∑_{j < N} f j`.

Source: derived here, by induction on `N` from `integral_comp_natFloor_succ`. -/
theorem integral_comp_natFloor_eq_sum (f : ℕ → E) (N : ℕ) :
    ∫ x in (0 : ℝ)..N, f ⌊x⌋₊ = ∑ j ∈ Finset.range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← integral_add_adjacent_intervals (b := (N : ℝ))
      (intervalIntegrable_comp_natFloor f _ _) (intervalIntegrable_comp_natFloor f _ _), ih,
      integral_comp_natFloor_succ, Finset.sum_range_succ]

/-- **Shifting a function of the integer part by one.** For `f : ℕ → E`, with `E` complete and
`f 0 = 0`, and every `X ≥ 1`, `∫₀^X f ⌊x⌋₊ dx = ∫₀^{X - 1} f (⌊x⌋₊ + 1) dx`.

Source: derived here: the integrand vanishes on `(0, 1)`, and `⌊x + 1⌋₊ = ⌊x⌋₊ + 1` for `x ≥ 0`. -/
theorem integral_comp_natFloor_eq_integral_sub_one (f : ℕ → E) (hf : f 0 = 0) {X : ℝ}
    (hX : 1 ≤ X) : ∫ x in (0 : ℝ)..X, f ⌊x⌋₊ = ∫ x in (0 : ℝ)..X - 1, f (⌊x⌋₊ + 1) := by
  have h01 : ∫ x in (0 : ℝ)..1, f ⌊x⌋₊ = 0 := by
    simpa [hf] using integral_comp_natFloor_eq_sum f 1
  rw [← integral_add_adjacent_intervals (b := (1 : ℝ))
    (intervalIntegrable_comp_natFloor f _ _) (intervalIntegrable_comp_natFloor f _ _), h01,
    zero_add]
  have hsub : ∫ x in (0 : ℝ)..X - 1, f (⌊x⌋₊ + 1) = ∫ x in (0 : ℝ)..X - 1, f ⌊x + 1⌋₊ := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [Nat.floor_add_one hx.1]
  rw [hsub, integral_comp_add_right (fun x => f ⌊x⌋₊)]
  norm_num

end intervalIntegral

/-- **Each value below the total mass is reached at exactly one point.** Let `h n > 0` for every
`n` and `∑ₙ h n = S`. For every `s` with `0 < s < S`, exactly one `Y > 0` has
`∫₀^Y h ⌊x⌋₊ dx = s`.

Source: derived here: `Y ↦ ∫₀^Y h ⌊x⌋₊ dx` is continuous, strictly increasing, `0` at `0`, and
equal to `∑_{j < N} h j` at each natural number `N`, so the intermediate value theorem applies. -/
theorem existsUnique_pos_integral_comp_natFloor_eq {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n) {S : ℝ}
    (hS : HasSum h S) {s : ℝ} (hs0 : 0 < s) (hsS : s < S) :
    ∃! Y : ℝ, 0 < Y ∧ ∫ x in (0 : ℝ)..Y, h ⌊x⌋₊ = s := by
  set F : ℝ → ℝ := fun Y => ∫ x in (0 : ℝ)..Y, h ⌊x⌋₊ with hF
  have hcont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_comp_natFloor h a b) 0
  have hmono : StrictMono F := by
    intro a b hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_natFloor h 0 a) (intervalIntegrable_comp_natFloor h a b)
    have hp := intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_comp_natFloor h a b) (fun x _ => hpos _) hab
    simp only [hF]
    linarith
  have hlim : Tendsto (fun N : ℕ => F N) atTop (𝓝 S) := by
    simpa [hF, intervalIntegral.integral_comp_natFloor_eq_sum] using hS.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hsS)).exists
  have hF0 : F 0 = 0 := by simp [hF]
  obtain ⟨Y, hY, hFY⟩ := intermediate_value_Icc (Nat.cast_nonneg N) hcont.continuousOn
    ⟨hF0.symm ▸ hs0.le, hN.le⟩
  refine ⟨Y, ⟨?_, hFY⟩, fun Z hZ => hmono.injective (hZ.2.trans hFY.symm)⟩
  rcases hY.1.lt_or_eq with hlt | heq
  · exact hlt
  · subst heq
    rw [hF0] at hFY
    linarith
