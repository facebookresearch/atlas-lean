/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.NonnegSLLN

/-!
# A strong law for pairwise independent variables with bounded second moments

Let `Y₀, Y₁, …` be pairwise independent, square-integrable real random variables whose second
moments `E[(Y t)²]` are bounded by one constant. They need not be identically distributed, so
Mathlib's `ProbabilityTheory.strong_law_ae` does not apply; still, almost surely the centered
averages `(1 / N) ∑_{t < N} Y t - (1 / N) ∑_{t < N} E[Y t]` tend to `0`.

## Main results

* `ProbabilityTheory.ae_tendsto_sum_div_sub_sum_integral_div`.

## Implementation notes

For nonnegative variables, the strong law for nonnegative, non-identically distributed variables,
`ProbabilityTheory.ae_tendsto_sum_div_sum_integral`, applies to `Y t + 1`: its means lie between
`1` and `C + 2`, its variances are at most `C` times its means, and its total mean is at least the
number of terms. A general sequence is the difference of its positive and negative parts, which
are again pairwise independent and square-integrable, with second moments at most `C`.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

-- The centered averages of pairwise independent, a.e. nonnegative `Y t ∈ L²` with
-- `∫ (Y t)² ≤ C` tend to `0` almost surely.
private lemma ae_tendsto_sum_div_sub_sum_integral_div_of_nonneg {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hL2 : ∀ t, MemLp (Y t) 2 μ) (hnonneg : ∀ t, 0 ≤ᵐ[μ] Y t)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Y)) (hC : ∀ t, ∫ ω, Y t ω ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, Y t ω) / N -
      (∑ t ∈ Finset.range N, ∫ ω', Y t ω' ∂μ) / N) atTop (𝓝 0) := by
  set Z : ℕ → Ω → ℝ := fun t ω => Y t ω + 1 with hZ
  have hYint : ∀ t, Integrable (Y t) μ := fun t => (hL2 t).integrable one_le_two
  have hZL2 : ∀ t, MemLp (Z t) 2 μ := fun t => (hL2 t).add (memLp_const 1)
  have hZint : ∀ t, ∫ ω, Z t ω ∂μ = ∫ ω, Y t ω ∂μ + 1 := fun t => by
    rw [integral_add (hYint t) (integrable_const 1)]
    simp
  have hint_nn : ∀ t, 0 ≤ ∫ ω, Y t ω ∂μ := fun t => integral_nonneg_of_ae (hnonneg t)
  have hint_le : ∀ t, ∫ ω, Y t ω ∂μ ≤ C + 1 := by
    intro t
    have hle : ∫ ω, Y t ω ∂μ ≤ ∫ ω, (Y t ω ^ 2 + 1) ∂μ :=
      integral_mono (hYint t) ((hL2 t).integrable_sq.add (integrable_const 1)) fun ω => by
        nlinarith [sq_nonneg (Y t ω - 1 / 2)]
    rw [integral_add (hL2 t).integrable_sq (integrable_const 1)] at hle
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    linarith [hC t]
  have hC0 : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg (Y 0 ω)).trans (hC 0)
  have hvar : ∀ t, Var[Z t; μ] ≤ C * ∫ ω, Z t ω ∂μ := by
    intro t
    have h1 : Var[Z t; μ] = Var[Y t; μ] := variance_add_const (hL2 t).aestronglyMeasurable 1
    have h2 : Var[Y t; μ] ≤ ∫ ω, Y t ω ^ 2 ∂μ :=
      variance_le_expectation_sq (hL2 t).aestronglyMeasurable
    rw [h1, hZint t]
    nlinarith [hC t, hint_nn t]
  have hZind : Pairwise ((· ⟂ᵢ[μ] ·) on Z) := fun s t hst =>
    (hindep hst).comp (by fun_prop : Measurable fun y : ℝ => y + 1)
      (by fun_prop : Measurable fun y : ℝ => y + 1)
  have hZnn : ∀ t, 0 ≤ᵐ[μ] Z t := fun t => (hnonneg t).mono fun ω hω => by
    simp only [hZ, Pi.zero_apply] at hω ⊢
    linarith
  have hMle : ∀ N : ℕ, (N : ℝ) ≤ ∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ := fun N => by
    calc (N : ℝ) = ∑ _t ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ :=
        Finset.sum_le_sum fun t _ => by rw [hZint t]; linarith [hint_nn t]
  have hsum_top : Tendsto (fun N => ∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ) atTop atTop :=
    tendsto_atTop_mono hMle tendsto_natCast_atTop_atTop
  have hslln := ae_tendsto_sum_div_sum_integral hZL2 hZnn hZind (B := C + 2)
    (fun t => by rw [hZint t]; linarith [hint_le t]) hvar hsum_top
  have hbound : ∀ N : ℕ, ‖(∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ) / N‖ ≤ C + 2 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.range_zero, Finset.sum_empty, zero_div, norm_zero]
      linarith
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ((Nat.cast_nonneg N).trans (hMle N))
      hN'.le), div_le_iff₀ hN']
    calc ∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ ≤ ∑ _t ∈ Finset.range N, (C + 2) :=
          Finset.sum_le_sum fun t _ => by rw [hZint t]; linarith [hint_le t]
      _ = (C + 2) * N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  filter_upwards [hslln] with ω hω
  have h0 : Tendsto (fun N => (∑ t ∈ Finset.range N, Z t ω) /
      (∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ) - 1) atTop (𝓝 0) := by
    simpa using hω.sub_const 1
  have hprod := h0.zero_mul_isBoundedUnder_le
    (isBoundedUnder_of_eventually_le (a := C + 2) (Eventually.of_forall hbound))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : 0 < ∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ := hN'.trans_le (hMle N)
  have hA : ∑ t ∈ Finset.range N, Z t ω = ∑ t ∈ Finset.range N, Y t ω + N := by
    simp [hZ, Finset.sum_add_distrib]
  have hMeq : ∑ t ∈ Finset.range N, ∫ ω, Z t ω ∂μ =
      ∑ t ∈ Finset.range N, ∫ ω, Y t ω ∂μ + N := by
    simp [hZint, Finset.sum_add_distrib]
  rw [hA, hMeq]
  rw [hMeq] at hM
  field_simp
  ring

/-- **Strong law for pairwise independent variables with bounded second moments.** Let `μ` be a
probability measure, and let `Y₀, Y₁, …` be pairwise independent, square-integrable real random
variables with `∫ (Y t)² dμ ≤ C` for every `t`. Then almost surely
`(∑_{t < N} Y t) / N - (∑_{t < N} ∫ Y t dμ) / N → 0` as `N → ∞`.

Source: derived here from the strong law for nonnegative variables,
`ProbabilityTheory.ae_tendsto_sum_div_sum_integral`. -/
theorem ae_tendsto_sum_div_sub_sum_integral_div {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hL2 : ∀ t, MemLp (Y t) 2 μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (hC : ∀ t, ∫ ω, Y t ω ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, Y t ω) / N -
      (∑ t ∈ Finset.range N, ∫ ω', Y t ω' ∂μ) / N) atTop (𝓝 0) := by
  -- The positive and negative parts `φ (Y t)`, for `0 ≤ φ y ≤ |y|`, satisfy the hypotheses.
  have hpart : ∀ φ : ℝ → ℝ, Measurable φ → (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ |y|) →
      ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, φ (Y t ω)) / N -
        (∑ t ∈ Finset.range N, ∫ ω', φ (Y t ω') ∂μ) / N) atTop (𝓝 0) := by
    intro φ hφ hφ0 hφle
    have hφY : ∀ t, MemLp (fun ω => φ (Y t ω)) 2 μ := fun t =>
      (hL2 t).mono
        (hφ.comp_aemeasurable (hL2 t).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]
          exact hφle _)
    refine ae_tendsto_sum_div_sub_sum_integral_div_of_nonneg (C := C) hφY
      (fun t => Eventually.of_forall fun ω => hφ0 _) (fun s t hst => (hindep hst).comp hφ hφ)
      fun t => ?_
    refine (integral_mono (hφY t).integrable_sq (hL2 t).integrable_sq fun ω => ?_).trans (hC t)
    have h1 := hφle (Y t ω)
    have h2 := hφ0 (Y t ω)
    nlinarith [sq_abs (Y t ω), abs_nonneg (Y t ω)]
  have h1 := hpart (fun y => max y 0) (by fun_prop) (fun y => le_max_right _ _)
    (fun y => max_le (le_abs_self y) (abs_nonneg y))
  have h2 := hpart (fun y => max (-y) 0) (by fun_prop) (fun y => le_max_right _ _)
    (fun y => max_le (neg_le_abs y) (abs_nonneg y))
  have hint : ∀ φ : ℝ → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ ‖y‖) → ∀ t,
      Integrable (fun ω => φ (Y t ω)) μ := fun φ hφ hle t =>
    ((hL2 t).integrable one_le_two).mono
      (hφ.comp_aemeasurable (hL2 t).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω => hle _)
  have hp : ∀ t, Integrable (fun ω => max (Y t ω) 0) μ := hint (fun y => max y 0) (by fun_prop)
      fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self y) (abs_nonneg y)
  have hn : ∀ t, Integrable (fun ω => max (-Y t ω) 0) μ := hint (fun y => max (-y) 0)
      (by fun_prop) fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs y) (abs_nonneg y)
  filter_upwards [h1, h2] with ω hω1 hω2
  have h3 := hω1.sub hω2
  rw [sub_zero] at h3
  refine h3.congr fun N => ?_
  have hsY : ∑ t ∈ Finset.range N, Y t ω =
      ∑ t ∈ Finset.range N, max (Y t ω) 0 - ∑ t ∈ Finset.range N, max (-Y t ω) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => (max_zero_sub_max_neg_zero_eq_self _).symm
  have hsI : ∑ t ∈ Finset.range N, ∫ ω', Y t ω' ∂μ =
      ∑ t ∈ Finset.range N, ∫ ω', max (Y t ω') 0 ∂μ -
        ∑ t ∈ Finset.range N, ∫ ω', max (-Y t ω') 0 ∂μ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← integral_sub (hp t) (hn t)]
    exact integral_congr_ae
      (Eventually.of_forall fun ω' => (max_zero_sub_max_neg_zero_eq_self _).symm)
  rw [hsY, hsI]
  ring

end ProbabilityTheory
