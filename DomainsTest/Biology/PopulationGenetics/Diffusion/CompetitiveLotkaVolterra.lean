/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Tests for the competitive Lotka–Volterra diffusion

Tests and non-vacuity witnesses for
`Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open scoped NNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra

open Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra

variable {β γ M a b c d : ℝ}

/-! ### The generator -/

/-- The generator vanishes at the origin, where both types are absent. -/
theorem generator_zero (f : ℝ × ℝ → ℝ) : generator β γ M a b c d f (0, 0) = 0 := by
  simp [generator]

/-- On the mutant coordinate the generator is the mutant drift
`x (β - γ - x / a - y / b)`. -/
theorem generator_fst (x y : ℝ) :
    generator β γ M a b c d Prod.fst (x, y) = x * (β - γ - x / a - y / b) := by
  simp [generator]

/-- On the resident coordinate the generator is the resident drift
`y (β - γ - x / c - y / d)`. -/
theorem generator_snd (x y : ℝ) :
    generator β γ M a b c d Prod.snd (x, y) = y * (β - γ - x / c - y / d) := by
  simp [generator]

/-- On the square of the mutant coordinate the generator adds the Itô term
`x / M (β + γ + x / a + y / b)` to twice the drift times `x`: the infinitesimal variance of
the mutant density is `x / M (β + γ + x / a + y / b)`. -/
theorem generator_fst_sq (x y : ℝ) :
    generator β γ M a b c d (fun q => q.1 ^ 2) (x, y) =
      2 * x ^ 2 * (β - γ - x / a - y / b) + x / M * (β + γ + x / a + y / b) := by
  have h1 : deriv (fun x' : ℝ => x' ^ 2) = fun x' => 2 * x' := by
    funext x'
    simp
  have h2 : deriv (fun x' : ℝ => 2 * x') x = 2 := by
    simp
  simp only [generator, h1, h2, deriv_const, mul_zero, add_zero]
  ring

/-! ### Non-vacuity of the martingale problem -/

/-- The process that stays at the origin solves the martingale problem, for every filtration
and every measure: the generator vanishes there. -/
theorem isSolution_const_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) :
    IsSolution β γ M a b c d ℱ μ (fun _ _ => ((0 : ℝ), (0 : ℝ))) := by
  refine ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ => continuous_const, stronglyAdapted_const ℱ _,
    fun f _ _ => ?_⟩
  have h : (fun (t : ℝ≥0) (_ : Ω) => f (0, 0) - f (0, 0) -
      ∫ _ in (0 : ℝ)..(t : ℝ), generator β γ M a b c d f (0, 0)) = 0 := by
    funext t ω
    simp [generator_zero]
  simpa only [h] using martingale_zero ℝ ℱ μ

/-- From the origin the mutant never fixes. -/
theorem fixation_const_zero {Ω : Type*} :
    fixation (fun (_ : ℝ≥0) (_ : Ω) => ((0 : ℝ), (0 : ℝ))) = ∅ := by
  ext ω
  simp [fixation]

/-! ### The coexistence frequency -/

/-- A numerical coexistence frequency: `a = 1`, `b = 2`, `c = 3`, `d = 1` give `p* = 3 / 7`. -/
example : coexistenceFrequency 1 2 3 1 = 3 / 7 := by
  norm_num [coexistenceFrequency]

/-- The same value from the competition balance: at `x = 3`, `y = 4` the per-capita
competition rates `x / 1 + y / 2` and `x / 3 + y / 1` agree, and `x / (x + y) = 3 / 7`. -/
example : (3 : ℝ) / (3 + 4) = coexistenceFrequency 1 2 3 1 :=
  coexistenceFrequency_eq_of_rate_eq one_ne_zero two_ne_zero three_ne_zero one_ne_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- In a symmetric game (`a = d`, `b = c`), for nonzero `b` and `d` with `b ≠ d`, the coexistence
frequency is `1 / 2` (Czuppon and Traulsen 2018, Section 3.3.1). -/
theorem coexistenceFrequency_symmetric (hb : b ≠ 0) (hd : d ≠ 0) (hbd : b ≠ d) :
    coexistenceFrequency d b b d = 1 / 2 := by
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  unfold coexistenceFrequency
  rw [div_eq_div_iff (by
    have : d * b * (b - d) + b * d * (b - d) = 2 * (b * d * (b - d)) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hb hd) hbd')) two_ne_zero]
  ring

/-! ### The size-factor equation -/

/-- The inhomogeneous term of Eq. (10): on the zero function the equation reduces to
`z + 1 / M`. -/
theorem sizeFactorEquation_zero (z : ℝ) :
    sizeFactorEquation β γ M d (fun _ => 0) z = z + 1 / M := by
  simp [sizeFactorEquation]

/-- `IsSizeFactor` is satisfiable as a predicate: in the degenerate case `M = 0`, where Lean's
`t / 0 = 0` removes the terms of Eq. (10) that carry `1 / M`, with `β = 0`, `γ = 1` and `d = 1`
(so `(β - γ) d = -1`), the function `z ↦ log (1 + z)` is `C²` on `(0, ∞)`, solves the
remaining equation `z - z (1 + z) ψ'(z) = 0`, tends to `0` at `0⁺` and is equivalent to
`log z` at `∞`. -/
theorem isSizeFactor_degenerate : IsSizeFactor 0 1 0 1 (fun z => Real.log (1 + z)) where
  contDiffOn := by
    refine Real.contDiffOn_log.comp (by fun_prop) fun z hz => ?_
    have hz' : (0 : ℝ) < z := hz
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith
  equation := by
    intro z hz
    have hz1 : 1 + z ≠ 0 := by linarith
    have hd : deriv (fun z : ℝ => Real.log (1 + z)) z = 1 / (1 + z) := by
      have h := ((hasDerivAt_id z).const_add 1).log hz1
      simpa [one_div] using h.deriv
    simp only [sizeFactorEquation, hd, mul_zero, div_zero, zero_mul, add_zero, sub_zero]
    field_simp
    ring
  tendsto_zero := by
    have hc : ContinuousAt (fun z : ℝ => 1 + z) 0 := by fun_prop
    have h : Tendsto (fun z : ℝ => Real.log (1 + z)) (𝓝 0) (𝓝 (Real.log (1 + 0))) :=
      (hc.log (by norm_num)).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  isEquivalent_log := by
    refine IsLittleO.isEquivalent ?_
    have hlim : Tendsto (fun z : ℝ => Real.log (1 + z) - Real.log z) atTop (𝓝 0) := by
      have h0 : Tendsto (fun z : ℝ => 1 + z⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      have h1 : Tendsto (fun z : ℝ => Real.log (1 + z⁻¹)) atTop (𝓝 (Real.log (1 + 0))) :=
        h0.log (by norm_num)
      rw [add_zero, Real.log_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with z hz
      rw [← Real.log_div (by linarith) hz.ne']
      congr 1
      field_simp
      ring
    exact (hlim.isBigO_one ℝ).trans_isLittleO Real.isLittleO_const_log_atTop

/-! ### The first-order formula -/

/-- Neutral competition, `a = b = c = d` with `d ≠ 0`: the first-order formula is the neutral
fixation probability `p` (Czuppon and Traulsen 2018, Remark 1). -/
theorem weakSelectionApprox_neutral (hd : d ≠ 0) (ψ : ℝ → ℝ) (p z : ℝ) :
    weakSelectionApprox d d d d ψ p z = p := by
  simp [weakSelectionApprox, div_self hd]

/-- In a symmetric game (`a = d`, `b = c`), for nonzero `b` and `d` with `b ≠ d`, the first-order
formula is `p + p (1 - p) (1 - 2 p) (1 - d / b) ψ(z)` (Czuppon and Traulsen 2018, Eq. (12)). -/
theorem weakSelectionApprox_symmetric (hb : b ≠ 0) (hd : d ≠ 0) (hbd : b ≠ d) (ψ : ℝ → ℝ)
    (p z : ℝ) :
    weakSelectionApprox d b b d ψ p z = p + p * (1 - p) * (1 - 2 * p) * (1 - d / b) * ψ z := by
  rw [weakSelectionApprox, coexistenceFrequency_symmetric hb hd hbd]
  ring

/-- The derivative of the first-order formula in `a`, `p² (1 - p) ψ(z) d / a²`
(`hasDerivAt_weakSelectionApprox`), is the expression
`p (1 - p) ψ(z) (p / p*²) d c² (b - d)² / (a c (b - d) + b d (c - a))²` of Czuppon and
Traulsen (2018, proof of Corollary 1), for `a, c ≠ 0`, `b ≠ d` and
`a c (b - d) + b d (c - a) ≠ 0`. -/
theorem deriv_weakSelectionApprox_eq_source (ψ : ℝ → ℝ) (p z : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hbd : b ≠ d) (hden : a * c * (b - d) + b * d * (c - a) ≠ 0) :
    p ^ 2 * (1 - p) * ψ z * d / a ^ 2 =
      p * (1 - p) * ψ z * (p / coexistenceFrequency a b c d ^ 2) *
        (d * c ^ 2 * (b - d) ^ 2 / (a * c * (b - d) + b * d * (c - a)) ^ 2) := by
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  unfold coexistenceFrequency
  generalize hD : a * c * (b - d) + b * d * (c - a) = D at hden ⊢
  field_simp

/-! ### Non-vacuity of the weak-selection conditions -/

/-- A family satisfying the conditions of the weak-selection theorem
(`WantedExt.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterraWanted`), for `d > 0`:
the symmetric games `a n = d`, `b n = c n = d (n + 2) / (n + 1)` along `atTop`, with
`s = 1 - d / b n = 1 / (n + 2)`, `2 - d / c - d / b = 2 s`, `1 + d / a - 2 d / b = 2 s` and
`p* = 1 / 2`. -/
theorem weakSelection_conditions_symmetricFamily (hd : 0 < d) :
    let a : ℕ → ℝ := fun _ => d
    let b : ℕ → ℝ := fun n => d * (n + 2) / (n + 1)
    let c : ℕ → ℝ := b
    (∀ n, 0 < a n ∧ 0 < b n ∧ 0 < c n) ∧
      (∀ᶠ n in atTop, 1 - d / b n ≠ 0) ∧
      Tendsto (fun n => 1 - d / b n) atTop (𝓝 0) ∧
      ((fun n => (1 - d / b n) * (2 - d / c n - d / b n)) =O[atTop]
        fun n => (1 - d / b n) ^ 2) ∧
      ((fun n => (1 - d / b n) * (1 + d / a n - 2 * d / b n)) =O[atTop]
        fun n => (1 - d / b n) ^ 2) ∧
      ((fun n => (1 - d / b n) * (1 / coexistenceFrequency (a n) (b n) (c n) d - 2)) =O[atTop]
        fun n => (1 - d / b n) ^ 2) := by
  intro a b c
  have hb : ∀ n : ℕ, 0 < b n := fun n => by
    simp only [b]
    positivity
  have hs : ∀ n : ℕ, 1 - d / b n = 1 / ((n : ℝ) + 2) := fun n => by
    simp only [b]
    field_simp
    ring
  have hbd : ∀ n : ℕ, b n ≠ d := fun n h => by
    have h1 := hs n
    rw [h, div_self hd.ne', sub_self] at h1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  refine ⟨fun n => ⟨hd, hb n, hb n⟩, Eventually.of_forall fun n => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs n]
    positivity
  · simp only [hs]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  · refine IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)
    have : 2 - d / c n - d / b n = 2 * (1 - d / b n) := by
      simp only [c]
      ring
    rw [this, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_two]
    nlinarith [abs_nonneg (1 - d / b n)]
  · refine IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)
    have : 1 + d / a n - 2 * d / b n = 2 * (1 - d / b n) := by
      simp only [a]
      rw [div_self hd.ne']
      ring
    rw [this, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_two]
    nlinarith [abs_nonneg (1 - d / b n)]
  · refine IsBigO.of_bound 0 (Eventually.of_forall fun n => ?_)
    have : coexistenceFrequency (a n) (b n) (c n) d = 1 / 2 :=
      coexistenceFrequency_symmetric (hb n).ne' hd.ne' (hbd n)
    rw [this]
    norm_num

end DomainsTest.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
