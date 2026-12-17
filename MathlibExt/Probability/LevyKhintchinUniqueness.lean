/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

@[expose] public section

/-!
# Uniqueness of the Lévy–Khintchin triple

For real numbers `γ` and `σ` and a measure `ν` on `ℝ` with `∫ min(1, x²) dν < ∞`, the
Lévy–Khintchin exponent is
`ψ(t) = iγt - σ²t²/2 + ∫ (e^{itx} - 1 - itx 𝟙_{|x| ≤ 1}) dν(x)`.
`MetaMathlibExt.levy_Khintchin` shows that a probability measure on `ℝ` is infinitely divisible
exactly when its characteristic function is `e^{ψ}` for such a triple `(γ, σ, ν)` with `σ ≥ 0`
and `ν({0}) = 0`. This module shows that the triple is unique: two such triples whose exponents
have the same exponential, for instance two triples representing the characteristic function of
one measure, are equal.

## Main results

* `levyKhintchin_triple_unique_of_exp_eq`: two triples with `σ, σ' ≥ 0`, `ν({0}) = ν'({0}) = 0`
  and `∫ min(1, x²) dν, ∫ min(1, x²) dν' < ∞` whose Lévy–Khintchin exponents have the same
  exponential at every `t` are equal.
* `levyKhintchin_triple_unique`: two such triples that both represent the characteristic function
  of a measure `μ` on `ℝ` are equal.

## Implementation notes

The exponents are continuous and vanish at `0`, so two of them with the same exponential are
equal, since `exp : ℂ → ℂ \ {0}` is a covering map (`Complex.isCoveringMap_exp`). The triple is
then read off from the exponent `ψ` by second differences: for every real `h`,
`ψ(t) - (ψ(t + h) + ψ(t - h)) / 2 = σ²h²/2 + ∫ e^{itx} (1 - cos hx) dν(x)`,
since the drift and the compensator `itx 𝟙_{|x| ≤ 1}` are linear in `t`. Adding the second
differences for `h = 1` and `h = √2` gives the characteristic function of the finite measure
`ρ = (3σ²/2) δ₀ + g ν`, with the density `g(x) = (1 - cos x) + (1 - cos √2 x)`, which is
positive away from `0` because `√2` is irrational. So `ρ` determines `σ` (its mass at `0`, as
`ν({0}) = 0`) and `ν` (as `ν = ρ|_{ℝ \ {0}} / g`), and then `γ`. The measure `μ` of
`levyKhintchin_triple_unique` need not be a probability measure, and the theorems need no
infinite divisibility: they concern the exponent alone.

The jump term, the exponent and the private lemmas on the bound of the jump term, its
measurability and integrability and the continuity of the exponent are copies, adapted to this
module, of the private `lkJump`, `lkExponent` and `lk_*` lemmas of
`MathlibExt.Probability.LevyKhintchin`.

The uniqueness of the triple in dimension one with the truncation `𝟙_{|x| ≤ 1}`, and the proof
by second differences, are derived here; Schilling states the uniqueness of the Lévy triplet of
a Lévy process on `ℝ^d`, with the truncation `𝟙_{(0,1)}(|y|)`. There the characteristic function
is `exp(-ψ)` and the exponent `ψ` has the drift term `-i l·ξ`, so in dimension one his triplet
`(l, Q, ν)` is `l = γ - ∫_{|x| = 1} x dν(x)`, `Q = σ²` and the same `ν`; the integral is finite,
as `ν({|x| = 1}) ≤ ∫ min(1, x²) dν`.

## References

* R. L. Schilling, *An Introduction to Lévy and Feller Processes*, arXiv:1603.00251v2 (2016),
  the version read: Definition 6.10 (p. 42), the Lévy–Khintchine formula (7.1) (p. 44) and
  Remark 7.7 (p. 48).
-/

namespace MathlibExt.Probability.LevyKhintchinUniqueness

open MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### The Lévy–Khintchin exponent -/

/-- The integrand of the jump part of the Lévy–Khintchin exponent. -/
private noncomputable def jump (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
    Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x

/-- The Lévy–Khintchin exponent of the triple `(γ, σ, ν)`. -/
private noncomputable def exponent (γ σ : ℝ) (ν : Measure ℝ) (t : ℝ) : ℂ :=
  Complex.I * (γ : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) + ∫ x, jump t x ∂ν

private lemma jump_of_abs_le (t : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    jump t x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
      Complex.I * (t : ℂ) * (x : ℂ) := by
  simp [jump, hx]

private lemma jump_of_one_lt_abs (t : ℝ) {x : ℝ} (hx : 1 < |x|) :
    jump t x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 := by
  simp [jump, not_le_of_gt hx]

private lemma norm_jump_le (t x : ℝ) :
    ‖jump t x‖ ≤ max 2 (t ^ 2 * Real.exp |t|) * min 1 (x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · rw [jump_of_abs_le t hx, min_eq_right ((sq_le_one_iff_abs_le_one x).mpr hx)]
    let z : ℂ := Complex.I * (t : ℂ) * (x : ℂ)
    have hrem : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
      have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
      norm_num [Finset.sum_range_succ] at h
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    rw [show Complex.I * (t : ℂ) * (x : ℂ) = z from rfl]
    calc
      ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := hrem
      _ ≤ (|t| * |x|) ^ 2 * Real.exp |t| := by
        simp only [z, Complex.norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
          Real.norm_eq_abs]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg t) hx
      _ = t ^ 2 * Real.exp |t| * x ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]
        ring
      _ ≤ max 2 (t ^ 2 * Real.exp |t|) * x ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)
  · have hx' : 1 < |x| := lt_of_not_ge hx
    rw [jump_of_one_lt_abs t hx', min_eq_left ((one_le_sq_iff_one_le_abs x).mpr hx'.le),
      mul_one]
    calc
      ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
          push_cast
          ring]
        rw [Complex.norm_exp_ofReal_mul_I]
        norm_num
      _ ≤ max 2 (t ^ 2 * Real.exp |t|) := le_max_left _ _

private lemma norm_jump_le_of_abs_le {R t : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R) (x : ℝ) :
    ‖jump t x‖ ≤ max 2 (R ^ 2 * Real.exp R) * min 1 (x ^ 2) := by
  have h_sq : t ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs t]
    exact (sq_le_sq₀ (abs_nonneg t) hR).2 ht
  have h_coeff : t ^ 2 * Real.exp |t| ≤ R ^ 2 * Real.exp R := by
    gcongr
  exact (norm_jump_le t x).trans <|
    mul_le_mul_of_nonneg_right (max_le_max_left 2 h_coeff) (by positivity)

private lemma jump_stronglyMeasurable (t : ℝ) : StronglyMeasurable (jump t) := by
  unfold jump
  have h_exp : StronglyMeasurable
      (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) :=
    (by fun_prop : Continuous
      (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))).stronglyMeasurable
  have h_linear : StronglyMeasurable (fun x : ℝ => Complex.I * (t : ℂ) * (x : ℂ)) :=
    (by fun_prop : Continuous (fun x : ℝ => Complex.I * (t : ℂ) * (x : ℂ))).stronglyMeasurable
  exact (h_exp.sub stronglyMeasurable_const).sub <|
    h_linear.indicator <| (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

private lemma moment_integrable {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Integrable (fun x : ℝ => min 1 (x ^ 2)) ν := by
  have h_nonneg : 0 ≤ᵐ[ν] fun x : ℝ => min 1 (x ^ 2) :=
    ae_of_all ν fun x => by positivity
  have h_cont : Continuous (fun x : ℝ => min 1 (x ^ 2)) := by fun_prop
  refine ⟨h_cont.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal h_nonneg).2 hν

private lemma jump_integrable {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t : ℝ) :
    Integrable (jump t) ν :=
  ((moment_integrable hν).const_mul (max 2 (t ^ 2 * Real.exp |t|))).mono'
    (jump_stronglyMeasurable t).aestronglyMeasurable
    (ae_of_all ν fun x => norm_jump_le t x)

private lemma continuous_integral_jump {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Continuous (fun t : ℝ => ∫ x, jump t x ∂ν) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  let C : ℝ := max 2 (R ^ 2 * Real.exp R)
  apply continuousAt_of_dominated (bound := fun x : ℝ => C * min 1 (x ^ 2))
  · exact Filter.Eventually.of_forall fun t =>
      (jump_stronglyMeasurable t).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    have ht_dist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
    have ht_abs : |t| ≤ R := by
      rw [show t = (t - t₀) + t₀ by ring]
      calc
        |t - t₀ + t₀| ≤ |t - t₀| + |t₀| := abs_add_le _ _
        _ ≤ R := by simp only [R]; linarith
    exact ae_of_all ν fun x => norm_jump_le_of_abs_le (by dsimp [R]; positivity) ht_abs x
  · exact (moment_integrable hν).const_mul C
  · exact ae_of_all ν fun x => by
      unfold jump
      by_cases hx : |x| ≤ 1
      · simp only [Set.indicator_of_mem (s := {y : ℝ | |y| ≤ 1}) hx]
        fun_prop
      · simp only [Set.indicator_of_notMem (s := {y : ℝ | |y| ≤ 1}) hx]
        fun_prop

private lemma continuous_exponent {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (γ σ : ℝ) :
    Continuous (exponent γ σ ν) := by
  have h_int := continuous_integral_jump hν
  unfold exponent
  fun_prop

private lemma exponent_zero (γ σ : ℝ) (ν : Measure ℝ) : exponent γ σ ν 0 = 0 := by
  simp [exponent, jump]

/-- Two exponents with the same exponential are equal. -/
private lemma exponent_eq_of_exp_eq {γ σ γ' σ' : ℝ} {ν ν' : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞)
    (hν' : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν' < ∞)
    (h : ∀ t, Complex.exp (exponent γ σ ν t) = Complex.exp (exponent γ' σ' ν' t)) :
    exponent γ σ ν = exponent γ' σ' ν' := by
  refine Complex.isCoveringMap_exp.eq_of_comp_eq (continuous_exponent hν γ σ)
    (continuous_exponent hν' γ' σ') ?_ 0 (by rw [exponent_zero, exponent_zero])
  funext t
  exact Subtype.ext (h t)

/-! ### Second differences -/

private lemma jump_second_difference (t h x : ℝ) :
    jump t x - (jump (t + h) x + jump (t - h) x) / 2 =
      ((1 - Real.cos (h * x) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  set E := Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  set A := Complex.exp (((h * x : ℝ) : ℂ) * Complex.I)
  set B := Complex.exp (-((h * x : ℝ) : ℂ) * Complex.I)
  have hplus : Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * (x : ℂ)) = E * A := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hminus : Complex.exp (Complex.I * ((t - h : ℝ) : ℂ) * (x : ℂ)) = E * B := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcos : ((1 - Real.cos (h * x) : ℝ) : ℂ) = 1 - (A + B) / 2 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos,
      show Complex.cos ((h * x : ℝ) : ℂ) = (A + B) / 2 by
        rw [eq_div_iff (two_ne_zero' ℂ), mul_comm, Complex.two_cos]]
  rw [hcos]
  by_cases hx : |x| ≤ 1
  · rw [jump_of_abs_le t hx, jump_of_abs_le (t + h) hx, jump_of_abs_le (t - h) hx, hplus,
      hminus]
    push_cast
    ring
  · have hx' : 1 < |x| := lt_of_not_ge hx
    rw [jump_of_one_lt_abs t hx', jump_of_one_lt_abs (t + h) hx', jump_of_one_lt_abs (t - h) hx',
      hplus, hminus]
    ring

private lemma integrable_second_difference {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t h : ℝ) :
    Integrable (fun x : ℝ => ((1 - Real.cos (h * x) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) ν :=
  ((jump_integrable hν t).sub (((jump_integrable hν (t + h)).add
    (jump_integrable hν (t - h))).div_const 2)).congr
    (ae_of_all ν fun x => jump_second_difference t h x)

/-- The second difference of the exponent with step `h`. -/
private lemma exponent_second_difference (γ σ : ℝ) {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t h : ℝ) :
    exponent γ σ ν t - (exponent γ σ ν (t + h) + exponent γ σ ν (t - h)) / 2 =
      ((σ ^ 2 * h ^ 2 / 2 : ℝ) : ℂ) + ∫ x, ((1 - Real.cos (h * x) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂ν := by
  have hJ := jump_integrable hν
  have hsum : Integrable (fun x => (jump (t + h) x + jump (t - h) x) / 2) ν :=
    ((hJ (t + h)).add (hJ (t - h))).div_const 2
  have hint : ∫ x, jump t x ∂ν - (∫ x, jump (t + h) x ∂ν + ∫ x, jump (t - h) x ∂ν) / 2 =
      ∫ x, ((1 - Real.cos (h * x) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂ν := by
    rw [← integral_add (hJ _) (hJ _), ← integral_div, ← integral_sub (hJ t) hsum]
    exact integral_congr_ae (ae_of_all ν fun x => jump_second_difference t h x)
  unfold exponent
  rw [← hint]
  push_cast
  ring

/-! ### The finite measure that determines the triple -/

/-- The density `(1 - cos x) + (1 - cos √2 x)`. -/
private noncomputable def density (x : ℝ) : ℝ :=
  (1 - Real.cos x) + (1 - Real.cos (√2 * x))

private lemma density_nonneg (x : ℝ) : 0 ≤ density x := by
  unfold density
  linarith [Real.cos_le_one x, Real.cos_le_one (√2 * x)]

/-- For nonzero real `x`, the sum of the two cosine deficits at `x` and `√2 * x`
is positive: these frequencies cannot both be integer multiples of `2π`. -/
public theorem density_pos {x : ℝ} (hx : x ≠ 0) :
    0 < (1 - Real.cos x) + (1 - Real.cos (√2 * x)) := by
  change 0 < density x
  rcases (density_nonneg x).lt_or_eq with h | h
  · exact h
  exfalso
  have h1 : Real.cos x = 1 := by
    unfold density at h
    linarith [Real.cos_le_one x, Real.cos_le_one (√2 * x)]
  have h2 : Real.cos (√2 * x) = 1 := by
    unfold density at h
    linarith [Real.cos_le_one x, Real.cos_le_one (√2 * x)]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff x).mp h1
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (√2 * x)).mp h2
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    exact hx hm.symm
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  apply irrational_sqrt_two
  refine ⟨(k : ℚ) / m, ?_⟩
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  push_cast
  rw [div_eq_iff hmR]
  have h2π : (k : ℝ) * (2 * Real.pi) = (√2 * m) * (2 * Real.pi) := by
    rw [hk, ← hm]
    ring
  exact mul_right_cancel₀ hπ.ne' h2π

private lemma one_sub_cos_mul_le {c : ℝ} (hc : c ^ 2 ≤ 2) (x : ℝ) :
    1 - Real.cos (c * x) ≤ 2 * min 1 (x ^ 2) := by
  rcases le_total (x ^ 2) 1 with hx | hx
  · rw [min_eq_right hx]
    have h := Real.one_sub_sq_div_two_le_cos (x := c * x)
    have : (c * x) ^ 2 / 2 ≤ x ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x]
  · rw [min_eq_left hx]
    linarith [Real.neg_one_le_cos (c * x)]

private lemma density_le (x : ℝ) : density x ≤ 4 * min 1 (x ^ 2) := by
  have h1 := one_sub_cos_mul_le (c := 1) (by norm_num) x
  have h2 := one_sub_cos_mul_le (c := √2) (by rw [Real.sq_sqrt (by norm_num)]) x
  rw [one_mul] at h1
  unfold density
  linarith

private lemma continuous_density : Continuous density := by
  unfold density
  fun_prop

private lemma measurable_density_ennreal :
    Measurable fun x => (Real.toNNReal (density x) : ℝ≥0∞) :=
  continuous_density.measurable.real_toNNReal.coe_nnreal_ennreal

/-- The measure `(3σ²/2) δ₀ + g ν`. -/
private noncomputable def detMeasure (σ : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  Real.toNNReal (3 * σ ^ 2 / 2) • Measure.dirac 0 +
    ν.withDensity fun x => (Real.toNNReal (density x) : ℝ≥0∞)

private lemma isFiniteMeasure_withDensity_density {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    IsFiniteMeasure (ν.withDensity fun x => (Real.toNNReal (density x) : ℝ≥0∞)) := by
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ x, (Real.toNNReal (density x) : ℝ≥0∞) ∂ν
      ≤ ∫⁻ x, 4 * ENNReal.ofReal (min 1 (x ^ 2)) ∂ν := by
        refine lintegral_mono fun x => ?_
        rw [show (Real.toNNReal (density x) : ℝ≥0∞) = ENNReal.ofReal (density x) from rfl,
          ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (density_le x)
    _ = 4 * ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν :=
        lintegral_const_mul _ (by fun_prop)
    _ < ∞ := ENNReal.mul_lt_top (by norm_num) hν

private lemma isFiniteMeasure_detMeasure (σ : ℝ) {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    IsFiniteMeasure (detMeasure σ ν) := by
  have := isFiniteMeasure_withDensity_density hν
  unfold detMeasure
  infer_instance

private lemma charFun_detMeasure (σ : ℝ) {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t : ℝ) :
    charFun (detMeasure σ ν) t = ((3 * σ ^ 2 / 2 : ℝ) : ℂ) +
      ∫ x, ((density x : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂ν := by
  have := isFiniteMeasure_withDensity_density hν
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (detMeasure σ ν) := (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
  have hnorm : ∀ x : ℝ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ ≤ 1 := fun x => by
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
      Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) m :=
    fun m _ => Integrable.of_bound (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable 1
        (ae_of_all m hnorm)
  rw [charFun_apply_real, detMeasure, integral_add_measure (hint _) (hint _),
    integral_smul_nnreal_measure, integral_dirac,
    integral_withDensity_eq_integral_smul continuous_density.measurable.real_toNNReal]
  congr 1
  · simp [NNReal.smul_def, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 3 * σ ^ 2 / 2)]
  · refine integral_congr_ae (ae_of_all ν fun x => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (density_nonneg x), Complex.real_smul]
    congr 2
    ring

/-- The sum of the second differences with steps `1` and `√2`. -/
private lemma charFun_detMeasure_eq (γ σ : ℝ) {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t : ℝ) :
    charFun (detMeasure σ ν) t =
      (exponent γ σ ν t - (exponent γ σ ν (t + 1) + exponent γ σ ν (t - 1)) / 2) +
        (exponent γ σ ν t - (exponent γ σ ν (t + √2) + exponent γ σ ν (t - √2)) / 2) := by
  rw [exponent_second_difference γ σ hν t 1, exponent_second_difference γ σ hν t √2,
    charFun_detMeasure σ hν t]
  have hadd : (∫ x, ((1 - Real.cos (1 * x) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂ν) +
      ∫ x, ((1 - Real.cos (√2 * x) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂ν =
      ∫ x, ((density x : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂ν := by
    rw [← integral_add (integrable_second_difference hν t 1)
      (integrable_second_difference hν t √2)]
    refine integral_congr_ae (ae_of_all ν fun x => ?_)
    simp only [density, one_mul]
    push_cast
    ring
  rw [← hadd, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

private lemma detMeasure_singleton (σ : ℝ) {ν : Measure ℝ} (hν0 : ν {0} = 0) :
    detMeasure σ ν {0} = (Real.toNNReal (3 * σ ^ 2 / 2) : ℝ≥0∞) := by
  rw [detMeasure, add_apply, smul_apply, Measure.dirac_apply_of_mem rfl,
    withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.mpr hν0,
    lintegral_zero_measure, add_zero, ENNReal.smul_def, smul_eq_mul, mul_one]

private lemma detMeasure_restrict_compl (σ : ℝ) {ν : Measure ℝ} (hν0 : ν {0} = 0) :
    (detMeasure σ ν).restrict {0}ᶜ =
      ν.withDensity fun x => (Real.toNNReal (density x) : ℝ≥0∞) := by
  have hdirac : (Measure.dirac (0 : ℝ)).restrict {0}ᶜ = 0 :=
    Measure.restrict_eq_zero.mpr (by simp)
  have hν : ν.restrict {0}ᶜ = ν :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp hν0)
  rw [detMeasure, Measure.restrict_add, Measure.restrict_smul, hdirac, smul_zero, zero_add,
    restrict_withDensity (measurableSet_singleton 0).compl, hν]

/-! ### Uniqueness -/

/-- **Lévy–Khintchin exponents with the same exponential have the same triple.** Let `γ, γ'`
be real numbers, `σ, σ' ≥ 0` real numbers, and `ν, ν'` measures on `ℝ` with
`ν({0}) = ν'({0}) = 0` and `∫ min(1, x²) dν < ∞`, `∫ min(1, x²) dν' < ∞`. If for every real `t`,
`exp(iγt - σ²t²/2 + ∫ (e^{itx} - 1 - itx 𝟙_{|x| ≤ 1}) dν(x))` equals
`exp(iγ't - σ'²t²/2 + ∫ (e^{itx} - 1 - itx 𝟙_{|x| ≤ 1}) dν'(x))`, then `γ = γ'`, `σ = σ'` and
`ν = ν'`.

Source: R. L. Schilling, *An Introduction to Lévy and Feller Processes*, arXiv:1603.00251v2
(2016), Remark 7.7 (p. 48), stated there for Lévy triplets on `ℝ^d` (Definition 6.10, p. 42)
with the truncation `𝟙_{(0,1)}(|y|)` of the Lévy–Khintchine formula (7.1) (p. 44), as the
characteristic exponents of Lévy processes; there the characteristic function is `exp(-ψ)`
and `ψ` has the drift term `-i l·ξ`, so in dimension one the triplet `(l, Q, ν)` is
`l = γ - ∫_{|x| = 1} x dν(x)`, `Q = σ²` and the same `ν`. Derived here: the
statement in dimension one with the truncation `𝟙_{|x| ≤ 1}`, for any two exponents with the same
exponential, and its proof. -/
theorem levyKhintchin_triple_unique_of_exp_eq {γ σ γ' σ' : ℝ} {ν ν' : Measure ℝ}
    (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') (hν0 : ν {0} = 0) (hν'0 : ν' {0} = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞)
    (hν' : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν' < ∞)
    (h : ∀ t : ℝ,
      Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν) =
      Complex.exp (Complex.I * (γ' : ℂ) * (t : ℂ) - (((σ' ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν')) :
    γ = γ' ∧ σ = σ' ∧ ν = ν' := by
  have hψ : exponent γ σ ν = exponent γ' σ' ν' := exponent_eq_of_exp_eq hν hν' h
  -- the finite measures `(3σ²/2) δ₀ + g ν` and `(3σ'²/2) δ₀ + g ν'` are equal
  have hρ : detMeasure σ ν = detMeasure σ' ν' := by
    have := isFiniteMeasure_detMeasure σ hν
    have := isFiniteMeasure_detMeasure σ' hν'
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_detMeasure_eq γ σ hν t, charFun_detMeasure_eq γ' σ' hν' t, hψ]
  -- the mass at `0` gives `σ`
  have hσσ : σ = σ' := by
    have h0 := congrArg (fun m : Measure ℝ => m {0}) hρ
    simp only [detMeasure_singleton σ hν0, detMeasure_singleton σ' hν'0, ENNReal.coe_inj] at h0
    have h3 : 3 * σ ^ 2 / 2 = 3 * σ' ^ 2 / 2 :=
      (Real.toNNReal_eq_toNNReal_iff (by positivity) (by positivity)).mp h0
    have hsq : σ ^ 2 = σ' ^ 2 := by linarith
    exact (sq_eq_sq₀ hσ hσ').mp hsq
  -- the part away from `0` gives `ν`
  have hνν : ν = ν' := by
    have hw : (ν.withDensity fun x => (Real.toNNReal (density x) : ℝ≥0∞)) =
        ν'.withDensity fun x => (Real.toNNReal (density x) : ℝ≥0∞) := by
      rw [← detMeasure_restrict_compl σ hν0, ← detMeasure_restrict_compl σ' hν'0, hρ]
    have hmeas : Measurable fun x => (Real.toNNReal (density x) : ℝ≥0∞) :=
      measurable_density_ennreal
    have hne : ∀ m : Measure ℝ, m {0} = 0 →
        ∀ᵐ x ∂m, (Real.toNNReal (density x) : ℝ≥0∞) ≠ 0 := fun m hm =>
      (measure_eq_zero_iff_ae_notMem.mp hm).mono fun x hx => by
        simpa [density] using density_pos (by simpa using hx)
    have hnt : ∀ m : Measure ℝ, ∀ᵐ x ∂m, (Real.toNNReal (density x) : ℝ≥0∞) ≠ ⊤ :=
      fun m => ae_of_all m fun x => ENNReal.coe_ne_top
    rw [← withDensity_inv_same hmeas (hne ν hν0) (hnt ν),
      ← withDensity_inv_same hmeas (hne ν' hν'0) (hnt ν'), hw]
  subst hσσ hνν
  -- the exponents at `t = 1` give `γ`
  refine ⟨?_, rfl, rfl⟩
  have h1 := congrFun hψ 1
  unfold exponent at h1
  push_cast at h1
  have hγ : (γ : ℂ) = γ' := by
    linear_combination (-Complex.I) * h1 + ((γ : ℂ) - γ') * Complex.I_sq
  exact_mod_cast hγ

/-- **Uniqueness of the Lévy–Khintchin triple.** Let `μ` be a measure on `ℝ`, `γ, γ'` real
numbers, `σ, σ' ≥ 0` real numbers, and `ν, ν'` measures on `ℝ` with `ν({0}) = ν'({0}) = 0` and
`∫ min(1, x²) dν < ∞`, `∫ min(1, x²) dν' < ∞`. If the characteristic function `μ̂` of `μ`
satisfies, for every real `t`,
`μ̂(t) = exp(iγt - σ²t²/2 + ∫ (e^{itx} - 1 - itx 𝟙_{|x| ≤ 1}) dν(x))` and
`μ̂(t) = exp(iγ't - σ'²t²/2 + ∫ (e^{itx} - 1 - itx 𝟙_{|x| ≤ 1}) dν'(x))`, then `γ = γ'`,
`σ = σ'` and `ν = ν'`.

Source: R. L. Schilling, *An Introduction to Lévy and Feller Processes*, arXiv:1603.00251v2
(2016), Remark 7.7 (p. 48), stated there for Lévy triplets on `ℝ^d` (Definition 6.10, p. 42)
with the truncation `𝟙_{(0,1)}(|y|)` of the Lévy–Khintchine formula (7.1) (p. 44), as the
characteristic exponents of Lévy processes; there the characteristic function is `exp(-ψ)`
and `ψ` has the drift term `-i l·ξ`, so in dimension one the triplet `(l, Q, ν)` is
`l = γ - ∫_{|x| = 1} x dν(x)`, `Q = σ²` and the same `ν`. Derived here: the
statement in dimension one with the truncation `𝟙_{|x| ≤ 1}`, for any measure `μ` on `ℝ`, and its
proof. -/
theorem levyKhintchin_triple_unique (μ : Measure ℝ) {γ σ γ' σ' : ℝ} {ν ν' : Measure ℝ}
    (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') (hν0 : ν {0} = 0) (hν'0 : ν' {0} = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞)
    (hν' : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν' < ∞)
    (h : ∀ t : ℝ, charFun μ t =
      Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν))
    (h' : ∀ t : ℝ, charFun μ t =
      Complex.exp (Complex.I * (γ' : ℂ) * (t : ℂ) - (((σ' ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν')) :
    γ = γ' ∧ σ = σ' ∧ ν = ν' :=
  levyKhintchin_triple_unique_of_exp_eq hσ hσ' hν0 hν'0 hν hν' fun t => (h t).symm.trans (h' t)

end MathlibExt.Probability.LevyKhintchinUniqueness
