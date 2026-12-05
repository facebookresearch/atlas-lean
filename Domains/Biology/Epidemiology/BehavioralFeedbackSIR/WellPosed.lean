/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Peak
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The behavioral-feedback SIR model: existence and uniqueness of solutions

For the behavioral-feedback SIR model of `Basic.lean` (M. Alutto, L. Cianfanelli, G. Como,
F. Fagnani and F. Parise, *Behavioral-feedback SIR epidemic model: analysis and control*, CDC 2025,
Lemma 1), every initial state in the simplex has exactly one solution on `[0, ∞)`.

The transmission rate `b` is only assumed differentiable on `[0, 1]`, so the vector field need
not be locally Lipschitz and the Picard–Lindelöf theorem does not apply. The proof uses the
invariant of motion instead. Along a solution with `x(0) > 0` and `y(0) > 0`, `ψ(x, y) = c`
gives `y = Y(x)` for an explicit profile `Y`, so `x` solves the scalar equation
`x' = -H(x)`, `H(x) = x b(x) Y(x) / (1 + a Y(x))`, and `H > 0` between `x(0)` and the largest
zero `x∞` of `Y` below `x(0)`. The time `T(x) = ∫ₓ^{x(0)} 1 / H` that a solution needs to go
from `x(0)` to `x` is finite on `(x∞, x(0)]` and tends to `∞` at `x∞`, since
`H(x) ≤ C (x - x∞)` there for a constant `C`. Every solution satisfies `T(x(t)) = t`, which
gives uniqueness, and the inverse of `T` is a solution, which gives existence.

## Main results

* `exists_isSolution`: through every state of the simplex there is a solution.
* `IsSolution.unique`: two solutions with the same initial state agree on `[0, ∞)`.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

variable {b : ℝ → ℝ} {a γ : ℝ}

/-! ### The profile `y = Y(x)` of a level set of `ψ` -/

-- The integral term `∫₁ˣ e^{-g(s)} (-1 + γ / (s b(s))) ds` of `ψ`.
private noncomputable def invariantIntegral (b : ℝ → ℝ) (a γ x : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..x, exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s))

-- The level set `ψ(x, y) = c` as a graph `y = Y(x)`.
private noncomputable def profile (b : ℝ → ℝ) (a γ c x : ℝ) : ℝ :=
  exp (integratingExponent b a γ x) * (c + invariantIntegral b a γ x)

-- The speed `H(x) = x b(x) Y(x) / (1 + a Y(x))` of the susceptible fraction on the level set.
private noncomputable def speed (b : ℝ → ℝ) (a γ c x : ℝ) : ℝ :=
  x * b x * profile b a γ c x / (1 + a * profile b a γ c x)

-- The time `T(x) = ∫ₓ^{x₀} 1 / H` that the susceptible fraction needs to go from `x₀` to `x`.
private noncomputable def travelTime (b : ℝ → ℝ) (a γ c x₀ x : ℝ) : ℝ :=
  ∫ s in x..x₀, (speed b a γ c s)⁻¹

private theorem invariant_eq_iff {c x y : ℝ} :
    invariant b a γ x y = c ↔ y = profile b a γ c x := by
  simp only [invariant, profile, invariantIntegral]
  set I := ∫ s in (1 : ℝ)..x, exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s))
  set g := integratingExponent b a γ x
  have hexp : exp (-g) * exp g = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  constructor
  · intro h
    rw [← h, sub_add_cancel, mul_comm (exp g), mul_assoc, hexp, mul_one]
  · intro h
    rw [h, mul_comm (exp g), mul_assoc, mul_comm (exp g), hexp, mul_one, add_sub_cancel_right]

private theorem profile_invariant (x y : ℝ) : profile b a γ (invariant b a γ x y) x = y :=
  (invariant_eq_iff.1 rfl).symm

section Rate

variable (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
include hb_pos hb_diff

private theorem hasDerivAt_profile (c : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (profile b a γ c)
      (γ * (1 + a * profile b a γ c x) / (x * b x) - 1) x := by
  have hg := hasDerivAt_integratingExponent (a := a) (γ := γ) hb_pos hb_diff hx
  have hI := hasDerivAt_invariantIntegral (a := a) (γ := γ) hb_pos hb_diff hx
  have h := hg.exp.mul (hI.const_add c)
  refine h.congr_deriv ?_
  have hxb : x * b x ≠ 0 := (mul_pos hx.1 (hb_pos x (Ioo_subset_Icc_self hx))).ne'
  simp only [profile, invariantIntegral]
  rw [show exp (integratingExponent b a γ x) * (exp (-integratingExponent b a γ x) *
      (-1 + γ / (x * b x))) = -1 + γ / (x * b x) by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]]
  field_simp
  ring

private theorem continuousOn_profile (c : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) :
    ContinuousOn (profile b a γ c) (Icc x₀ 1) := by
  have hI := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_invariantIntegrand (a := a) (γ := γ) hb_pos hb_diff hx₀) left_mem_uIcc
  rw [uIcc_of_ge hx₀.2] at hI
  exact (continuousOn_integratingExponent (a := a) (γ := γ) hb_pos hb_diff hx₀).rexp.mul
    (continuousOn_const.add hI)

omit hb_diff in
private theorem integratingExponent_nonpos (ha : 0 ≤ a) (hγ : 0 ≤ γ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : integratingExponent b a γ x ≤ 0 := by
  simp only [integratingExponent]
  rw [intervalIntegral.integral_symm, neg_nonpos]
  refine intervalIntegral.integral_nonneg hx.2 fun s hs => ?_
  have := hb_pos s ⟨hx.1.le.trans hs.1, hs.2⟩
  have hs0 : 0 < s := hx.1.trans_le hs.1
  positivity

-- Near `0` the profile is negative: `∫ γ / (s b(s))` diverges there.
private theorem exists_profile_neg (hb_mono : MonotoneOn b (Icc 0 1)) (ha : 0 ≤ a)
    (hγ : 0 < γ) (c : ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) : ∃ x ∈ Ioo 0 x₀, profile b a γ c x < 0 := by
  have hb1 : 0 < b 1 := hb_pos 1 ⟨zero_le_one, le_rfl⟩
  set x₁ := min x₀ (γ / b 1) with hx₁def
  have hx₁pos : 0 < x₁ := lt_min hx₀.1 (div_pos hγ hb1)
  have hx₁1 : x₁ ≤ 1 := (min_le_left _ _).trans hx₀.2
  set I₁ := invariantIntegral b a γ x₁
  set K := b 1 / γ * (|c| + |I₁| + 2) with hKdef
  have hKpos : 0 < K := by positivity
  set x' := x₁ * exp (-K) with hx'def
  have hx'pos : 0 < x' := by positivity
  have hx'x₁ : x' < x₁ := by
    have : exp (-K) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    calc x' = x₁ * exp (-K) := rfl
      _ < x₁ * 1 := mul_lt_mul_of_pos_left this hx₁pos
      _ = x₁ := mul_one _
  refine ⟨x', ⟨hx'pos, hx'x₁.trans_le (min_le_left _ _)⟩, ?_⟩
  -- The integrand of `ψ` is at least `γ / (s b(1)) - 1` on `[x', x₁]`.
  have hF : ∀ s ∈ Icc x' x₁, γ / b 1 * s⁻¹ - 1 ≤
      exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)) := fun s hs => by
    have hs0 : 0 < s := hx'pos.trans_le hs.1
    have hs1 : s ≤ 1 := hs.2.trans hx₁1
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
    have hbs := hb_pos s hsI
    have hbs1 : b s ≤ b 1 := hb_mono hsI ⟨zero_le_one, le_rfl⟩ hs1
    have hsγ : s * b 1 ≤ γ := by
      have : s ≤ γ / b 1 := hs.2.trans (min_le_right _ _)
      rwa [le_div_iff₀ hb1] at this
    have h1 : γ / (s * b 1) ≤ γ / (s * b s) :=
      div_le_div_of_nonneg_left hγ.le (mul_pos hs0 hbs) (mul_le_mul_of_nonneg_left hbs1 hs0.le)
    have h2 : 1 ≤ γ / (s * b 1) := by
      rw [le_div_iff₀ (mul_pos hs0 hb1)]
      linarith
    have h3 : 1 ≤ exp (-integratingExponent b a γ s) :=
      one_le_exp (neg_nonneg.2 (integratingExponent_nonpos hb_pos ha hγ.le ⟨hs0, hs1⟩))
    have h4 : γ / b 1 * s⁻¹ = γ / (s * b 1) := by
      field_simp
    rw [h4]
    calc γ / (s * b 1) - 1 ≤ -1 + γ / (s * b s) := by linarith
      _ ≤ exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)) :=
        le_mul_of_one_le_left (by linarith) h3
  have hinv : IntervalIntegrable (fun s : ℝ => s⁻¹) MeasureTheory.volume x' x₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx'x₁.le]
    exact continuousOn_inv₀.mono fun s (hs : s ∈ Icc x' x₁) => (hx'pos.trans_le hs.1).ne'
  have hint₁ : IntervalIntegrable (fun s => γ / b 1 * s⁻¹ - 1) MeasureTheory.volume x' x₁ :=
    (hinv.const_mul _).sub intervalIntegrable_const
  have hint₂ : IntervalIntegrable
      (fun s => exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)))
      MeasureTheory.volume x' x₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx'x₁.le]
    exact (continuousOn_invariantIntegrand hb_pos hb_diff
      ⟨hx'pos, (hx'x₁.trans_le hx₁1).le⟩).mono (Icc_subset_Icc le_rfl hx₁1)
  have hmono := intervalIntegral.integral_mono_on hx'x₁.le hint₁ hint₂ hF
  have hlog : ∫ s in x'..x₁, (γ / b 1 * s⁻¹ - 1) = γ / b 1 * K - (x₁ - x') := by
    rw [intervalIntegral.integral_sub (hinv.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hx'pos hx₁pos,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have : x₁ / x' = exp K := by
      rw [hx'def, exp_neg]
      field_simp
    rw [this, log_exp]
  have hγK : γ / b 1 * K = |c| + |I₁| + 2 := by
    rw [hKdef]
    field_simp
  have hint₀ : IntervalIntegrable
      (fun s => exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)))
      MeasureTheory.volume 1 x' :=
    intervalIntegrable_invariantIntegrand hb_pos hb_diff ⟨hx'pos, (hx'x₁.trans_le hx₁1).le⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint₀ hint₂
  have hIx' : invariantIntegral b a γ x' = I₁ -
      ∫ s in x'..x₁, exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)) := by
    simp only [I₁, invariantIntegral]
    linarith
  have hneg : c + invariantIntegral b a γ x' < 0 := by
    rw [hIx']
    have h1 := le_abs_self c
    have h2 := le_abs_self I₁
    have h3 : x₁ - x' ≤ 1 := by linarith
    linarith
  exact mul_neg_of_pos_of_neg (exp_pos _) hneg

-- The largest zero of the profile below `x₀`.
private theorem exists_lastZero (hb_mono : MonotoneOn b (Icc 0 1)) (ha : 0 ≤ a) (hγ : 0 < γ)
    {c x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : 0 < profile b a γ c x₀) :
    ∃ xi ∈ Ioo 0 x₀, profile b a γ c xi = 0 ∧ ∀ x ∈ Ioc xi x₀, 0 < profile b a γ c x := by
  obtain ⟨x', hx', hneg⟩ := exists_profile_neg hb_pos hb_diff hb_mono ha hγ c
    (x₀ := x₀) ⟨hx₀.1, hx₀.2.le⟩
  have hcont : ContinuousOn (profile b a γ c) (Icc x' 1) :=
    continuousOn_profile hb_pos hb_diff c ⟨hx'.1, (hx'.2.trans hx₀.2).le⟩
  set S : Set ℝ := Icc x' x₀ ∩ profile b a γ c ⁻¹' Iic 0 with hS
  have hSc : IsClosed S :=
    (hcont.mono (Icc_subset_Icc le_rfl hx₀.2.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hx'S : x' ∈ S := ⟨⟨le_rfl, hx'.2.le⟩, hneg.le⟩
  have hSbdd : BddAbove S := ⟨x₀, fun s hs => hs.1.2⟩
  set xi := sSup S with hxidef
  have hxi : xi ∈ S := hSc.csSup_mem ⟨x', hx'S⟩ hSbdd
  have hxix₀ : xi < x₀ := lt_of_le_of_ne hxi.1.2 fun he => by
    have := hxi.2
    rw [he] at this
    simp only [mem_preimage, mem_Iic] at this
    linarith
  have hgt : ∀ x ∈ Ioc xi x₀, 0 < profile b a γ c x := fun x hx => by
    by_contra hc
    push Not at hc
    exact not_le.2 hx.1 (le_csSup hSbdd ⟨⟨hxi.1.1.trans hx.1.le, hx.2⟩, hc⟩)
  have hxipos : 0 < xi := hx'.1.trans_le hxi.1.1
  refine ⟨xi, ⟨hxipos, hxix₀⟩, le_antisymm hxi.2 ?_, hgt⟩
  have hca : ContinuousAt (profile b a γ c) xi :=
    (hasDerivAt_profile hb_pos hb_diff c ⟨hxipos, hxix₀.trans hx₀.2⟩).continuousAt
  exact ge_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hxix₀) fun x hx => (hgt x ⟨hx.1, hx.2.le⟩).le)

-- The profile stays positive a little beyond `x₀`.
private theorem exists_right (c : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < profile b a γ c x₀) : ∃ x₁ ∈ Ioo x₀ 1, ∀ x ∈ Icc x₀ x₁, 0 < profile b a γ c x := by
  have hca : ContinuousAt (profile b a γ c) x₀ :=
    (hasDerivAt_profile hb_pos hb_diff c hx₀).continuousAt
  have hev : ∀ᶠ x in 𝓝[≥] x₀, 0 < profile b a γ c x :=
    (hca.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  refine ⟨min u ((x₀ + 1) / 2), ⟨lt_min hu (by linarith [hx₀.2]), ?_⟩, fun x hx => ?_⟩
  · exact (min_le_right _ _).trans_lt (by linarith [hx₀.2])
  · exact hsub ⟨hx.1, hx.2.trans (min_le_left _ _)⟩

section Travel

omit hb_pos hb_diff in
private theorem profile_nonneg {c xi x₁ : ℝ} (hzero : profile b a γ c xi = 0)
    (hpos : ∀ x ∈ Ioc xi x₁, 0 < profile b a γ c x) {x : ℝ}
    (hx : x ∈ Icc xi x₁) : 0 ≤ profile b a γ c x := by
  rcases eq_or_lt_of_le hx.1 with he | hlt
  · rw [← he, hzero]
  · exact (hpos x ⟨hlt, hx.2⟩).le

omit hb_diff in
private theorem speed_pos (ha : 0 ≤ a) {c xi x₀ x₁ : ℝ} (hxi : xi ∈ Ioo 0 x₀)
    (hx₁ : x₁ ∈ Ioo x₀ 1) (hpos : ∀ x ∈ Ioc xi x₁, 0 < profile b a γ c x) {x : ℝ}
    (hx : x ∈ Ioc xi x₁) : 0 < speed b a γ c x := by
  have hx0 : 0 < x := hxi.1.trans hx.1
  have hx1 : x ≤ 1 := hx.2.trans hx₁.2.le
  have hbx := hb_pos x ⟨hx0.le, hx1⟩
  have hY := hpos x hx
  simp only [speed]
  positivity

private theorem continuousOn_speed (ha : 0 ≤ a) {c xi x₀ x₁ : ℝ} (hxi : xi ∈ Ioo 0 x₀)
    (hx₁ : x₁ ∈ Ioo x₀ 1) (hzero : profile b a γ c xi = 0)
    (hpos : ∀ x ∈ Ioc xi x₁, 0 < profile b a γ c x) :
    ContinuousOn (speed b a γ c) (Icc xi x₁) := by
  have hsub : Icc xi x₁ ⊆ Icc xi 1 := Icc_subset_Icc le_rfl hx₁.2.le
  have hY := (continuousOn_profile (a := a) (γ := γ) hb_pos hb_diff c
    ⟨hxi.1, (hxi.2.trans (hx₁.1.trans hx₁.2)).le⟩).mono hsub
  have hb : ContinuousOn b (Icc xi x₁) := (continuousOn_rate hb_diff).mono fun s hs =>
    ⟨hxi.1.le.trans hs.1, hs.2.trans hx₁.2.le⟩
  refine ((continuousOn_id.mul hb).mul hY).div (continuousOn_const.add
    (continuousOn_const.mul hY)) fun x hx => ?_
  have := profile_nonneg hzero hpos hx
  positivity

private theorem hasDerivAt_travelTime (ha : 0 ≤ a) {c xi x₀ x₁ : ℝ} (hxi : xi ∈ Ioo 0 x₀)
    (hx₁ : x₁ ∈ Ioo x₀ 1) (hzero : profile b a γ c xi = 0)
    (hpos : ∀ x ∈ Ioc xi x₁, 0 < profile b a γ c x) {x : ℝ}
    (hx : x ∈ Ioo xi x₁) :
    HasDerivAt (fun x => ∫ s in x..x₀, (speed b a γ c s)⁻¹) (-(speed b a γ c x)⁻¹) x := by
  have hc : ContinuousOn (fun s => (speed b a γ c s)⁻¹) (Ioo xi x₁) :=
    ((continuousOn_speed hb_pos hb_diff ha hxi hx₁ hzero hpos).mono Ioo_subset_Icc_self).inv₀
      fun s hs => (speed_pos hb_pos ha hxi hx₁ hpos ⟨hs.1, hs.2.le⟩).ne'
  have hint : IntervalIntegrable (fun s => (speed b a γ c s)⁻¹) MeasureTheory.volume x x₀ := by
    refine (hc.mono ?_).intervalIntegrable
    intro s hs
    rcases le_total x x₀ with hle | hle
    · rw [uIcc_of_le hle] at hs
      exact ⟨hx.1.trans_le hs.1, hs.2.trans_lt hx₁.1⟩
    · rw [uIcc_of_ge hle] at hs
      exact ⟨hxi.2.trans_le hs.1, hs.2.trans_lt hx.2⟩
  exact intervalIntegral.integral_hasDerivAt_left hint
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))

-- The travel time from `x₀` to `x` is unbounded as `x` decreases to `xi`.
private theorem exists_le_travelTime (hb_mono : MonotoneOn b (Icc 0 1)) (ha : 0 ≤ a)
    {c xi x₀ x₁ : ℝ} (hxi : xi ∈ Ioo 0 x₀)
    (hx₁ : x₁ ∈ Ioo x₀ 1) (hzero : profile b a γ c xi = 0)
    (hpos : ∀ x ∈ Ioc xi x₁, 0 < profile b a γ c x)
    (M : ℝ) :
    ∃ x ∈ Ioo xi x₀, M ≤ ∫ s in x..x₀, (speed b a γ c s)⁻¹ := by
  have hxi0 := hxi.1
  have hx₀1 : x₀ < 1 := hx₁.1.trans hx₁.2
  -- A bound on the derivative of the profile on `[xi, x₀]`.
  set D : ℝ → ℝ := fun s => γ * (1 + a * profile b a γ c s) / (s * b s) - 1 with hD
  have hDc : ContinuousOn D (Icc xi x₀) := by
    have hsub : Icc xi x₀ ⊆ Icc xi 1 := Icc_subset_Icc le_rfl hx₀1.le
    have hY := (continuousOn_profile (a := a) (γ := γ) hb_pos hb_diff c
      ⟨hxi0, (hxi.2.trans hx₀1).le⟩).mono hsub
    have hb : ContinuousOn b (Icc xi x₀) := (continuousOn_rate hb_diff).mono fun s hs =>
      ⟨hxi0.le.trans hs.1, hs.2.trans hx₀1.le⟩
    refine ((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hY))).div
      (continuousOn_id.mul hb) fun s hs => ?_).sub continuousOn_const
    exact (mul_pos (hxi0.trans_le hs.1) (hb_pos s ⟨hxi0.le.trans hs.1, hs.2.trans hx₀1.le⟩)).ne'
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hDc
  have hYle : ∀ s ∈ Icc xi x₀, profile b a γ c s ≤ M₁ * (s - xi) := fun s hs => by
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (C := M₁) (convex_Icc xi x₀)
      ((continuousOn_profile (a := a) (γ := γ) hb_pos hb_diff c
        ⟨hxi0, (hxi.2.trans hx₀1).le⟩).mono (Icc_subset_Icc le_rfl hx₀1.le)) ?_ ?_ xi
      (left_mem_Icc.2 hxi.2.le) s hs hs.1
    · rwa [hzero, sub_zero] at hmvt
    · rw [interior_Icc]
      intro s hs
      exact (hasDerivAt_profile hb_pos hb_diff c
        ⟨hxi0.trans hs.1, hs.2.trans hx₀1⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hasDerivAt_profile hb_pos hb_diff c ⟨hxi0.trans hs.1, hs.2.trans hx₀1⟩).deriv]
      exact hM₁ ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  have hb1 : 0 < b 1 := hb_pos 1 ⟨zero_le_one, le_rfl⟩
  set L := b 1 * max M₁ 1 with hL
  have hLpos : 0 < L := mul_pos hb1 (lt_max_of_lt_right one_pos)
  have hspeed : ∀ s ∈ Ioc xi x₀, speed b a γ c s ≤ L * (s - xi) := fun s hs => by
    have hs0 : 0 < s := hxi0.trans hs.1
    have hs1 : s ≤ 1 := hs.2.trans hx₀1.le
    have hY := hpos s ⟨hs.1, hs.2.trans hx₁.1.le⟩
    have hfs : s * b s ≤ b 1 := by
      have := (strictMonoOn_mul_rate hb_pos hb_mono).monotoneOn ⟨hs0.le, hs1⟩
        ⟨zero_le_one, le_rfl⟩ hs1
      simpa using this
    have h1 : speed b a γ c s ≤ s * b s * profile b a γ c s := by
      simp only [speed]
      have : 0 ≤ s * b s * profile b a γ c s := by
        have := hb_pos s ⟨hs0.le, hs1⟩
        positivity
      exact div_le_self this (by nlinarith)
    have h2 : s * b s * profile b a γ c s ≤ b 1 * profile b a γ c s :=
      mul_le_mul_of_nonneg_right hfs hY.le
    have h3 : profile b a γ c s ≤ max M₁ 1 * (s - xi) :=
      (hYle s (Ioc_subset_Icc_self hs)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hs.1.le))
    calc speed b a γ c s ≤ b 1 * profile b a γ c s := h1.trans h2
      _ ≤ b 1 * (max M₁ 1 * (s - xi)) := mul_le_mul_of_nonneg_left h3 hb1.le
      _ = L * (s - xi) := by rw [hL]; ring
  set M' := max M 1 with hM'
  have hM'pos : 0 < M' := lt_max_of_lt_right one_pos
  set x := xi + (x₀ - xi) * exp (-(L * M')) with hxdef
  have hd : 0 < x₀ - xi := sub_pos.2 hxi.2
  have hexp1 : exp (-(L * M')) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hxxi : xi < x := by
    have : 0 < (x₀ - xi) * exp (-(L * M')) := by positivity
    linarith
  have hxx₀ : x < x₀ := by
    have : (x₀ - xi) * exp (-(L * M')) < (x₀ - xi) * 1 := mul_lt_mul_of_pos_left hexp1 hd
    linarith
  refine ⟨x, ⟨hxxi, hxx₀⟩, ?_⟩
  have hint₁ : IntervalIntegrable (fun s => (L * (s - xi))⁻¹) MeasureTheory.volume x x₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hxx₀.le]
    exact ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).inv₀ fun s hs =>
      (mul_pos hLpos (sub_pos.2 (hxxi.trans_le hs.1))).ne')
  have hint₂ : IntervalIntegrable (fun s => (speed b a γ c s)⁻¹) MeasureTheory.volume x x₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hxx₀.le]
    exact ((continuousOn_speed hb_pos hb_diff ha hxi hx₁ hzero hpos).mono
      (Icc_subset_Icc hxxi.le hx₁.1.le)).inv₀ fun s hs =>
      (speed_pos hb_pos ha hxi hx₁ hpos
        ⟨hxxi.trans_le hs.1, hs.2.trans hx₁.1.le⟩).ne'
  have hmono := intervalIntegral.integral_mono_on hxx₀.le hint₁ hint₂ fun s hs => by
    have hs' : s ∈ Ioc xi x₀ := ⟨hxxi.trans_le hs.1, hs.2⟩
    exact inv_anti₀ (speed_pos hb_pos ha hxi hx₁ hpos
      ⟨hs'.1, hs'.2.trans hx₁.1.le⟩) (hspeed s hs')
  have hcalc : ∫ s in x..x₀, (L * (s - xi))⁻¹ = L⁻¹ * (L * M') := by
    have : (fun s => (L * (s - xi))⁻¹) = fun s => L⁻¹ * (s - xi)⁻¹ := by
      funext s
      rw [mul_inv]
    rw [this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun s => s⁻¹) xi,
      integral_inv_of_pos (sub_pos.2 hxxi) hd]
    congr 1
    have : (x₀ - xi) / (x - xi) = exp (L * M') := by
      rw [hxdef, add_sub_cancel_left, exp_neg]
      field_simp
    rw [this, log_exp]
  have hfin : L⁻¹ * (L * M') = M' := by field_simp
  calc M ≤ M' := le_max_left _ _
    _ = ∫ s in x..x₀, (L * (s - xi))⁻¹ := by rw [hcalc, hfin]
    _ ≤ ∫ s in x..x₀, (speed b a γ c s)⁻¹ := hmono

-- The inverse of the travel time.
private theorem exists_inverse (hb_mono : MonotoneOn b (Icc 0 1)) (ha : 0 ≤ a)
    {c xi x₀ x₁ : ℝ} (hxi : xi ∈ Ioo 0 x₀) (hx₁ : x₁ ∈ Ioo x₀ 1)
    (hzero : profile b a γ c xi = 0) (hpos : ∀ x ∈ Ioc xi x₁, 0 < profile b a γ c x) :
    (∀ x ∈ Ioo xi x₁, HasDerivAt (travelTime b a γ c x₀) (-(speed b a γ c x)⁻¹) x) ∧
    StrictAntiOn (travelTime b a γ c x₀) (Ioo xi x₁) ∧
    ∃ X : ℝ → ℝ, ∀ v, 0 ≤ v → X v ∈ Ioc xi x₀ ∧ travelTime b a γ c x₀ (X v) = v ∧
      HasDerivAt X (-speed b a γ c (X v)) v := by
  set T := travelTime b a γ c x₀ with hTdef
  have hT' : ∀ x ∈ Ioo xi x₁, HasDerivAt T (-(speed b a γ c x)⁻¹) x := fun x hx =>
    hasDerivAt_travelTime hb_pos hb_diff ha hxi hx₁ hzero hpos hx
  have hTc : ContinuousOn T (Ioo xi x₁) := fun x hx => (hT' x hx).continuousAt.continuousWithinAt
  have hspos : ∀ x ∈ Ioo xi x₁, 0 < speed b a γ c x := fun x hx =>
    speed_pos hb_pos ha hxi hx₁ hpos ⟨hx.1, hx.2.le⟩
  have hTanti : StrictAntiOn T (Ioo xi x₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo xi x₁) hTc ?_
    rw [interior_Ioo]
    intro x hx
    rw [(hT' x hx).deriv, neg_lt_zero]
    exact inv_pos.2 (hspos x hx)
  refine ⟨hT', hTanti, ?_⟩
  have hx₀J : x₀ ∈ Ioo xi x₁ := ⟨hxi.2, hx₁.1⟩
  set x₂ := (x₀ + x₁) / 2 with hx₂def
  have hx₂ : x₂ ∈ Ioo x₀ x₁ := ⟨by linarith [hx₁.1], by linarith [hx₁.1]⟩
  have hx₂J : x₂ ∈ Ioo xi x₁ := ⟨hxi.2.trans hx₂.1, hx₂.2⟩
  have hT₀ : T x₀ = 0 := intervalIntegral.integral_same
  have hT₂ : T x₂ < 0 := hT₀ ▸ hTanti hx₀J hx₂J hx₂.1
  have hsurj : ∀ v, T x₂ < v → ∃ x ∈ Ioo xi x₂, T x = v := fun v hv => by
    obtain ⟨x₃, hx₃, hle⟩ := exists_le_travelTime hb_pos hb_diff hb_mono ha hxi hx₁ hzero hpos v
    have hx₃₂ : x₃ ≤ x₂ := (hx₃.2.trans hx₂.1).le
    have hsub : Icc x₃ x₂ ⊆ Ioo xi x₁ := fun s hs => ⟨hx₃.1.trans_le hs.1, hs.2.trans_lt hx₂.2⟩
    obtain ⟨x, hx, hTx⟩ := intermediate_value_Icc' hx₃₂ (hTc.mono hsub) ⟨hv.le, hle⟩
    refine ⟨x, ⟨hx₃.1.trans_le hx.1, lt_of_le_of_ne hx.2 fun he => ?_⟩, hTx⟩
    rw [he] at hTx
    linarith
  set X := Function.invFunOn T (Ioo xi x₁) with hXdef
  have hX : ∀ v, T x₂ < v → X v ∈ Ioo xi x₁ ∧ T (X v) = v := fun v hv => by
    obtain ⟨x, hx, hTx⟩ := hsurj v hv
    have hex : ∃ x ∈ Ioo xi x₁, T x = v := ⟨x, ⟨hx.1, hx.2.trans hx₂.2⟩, hTx⟩
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hXleft : ∀ x ∈ Ioo xi x₁, X (T x) = x := fun x hx =>
    hTanti.injOn.leftInvOn_invFunOn hx
  have hXlt : ∀ v, T x₂ < v → X v < x₂ := fun v hv => by
    by_contra hc
    push Not at hc
    have := hTanti.antitoneOn hx₂J (hX v hv).1 hc
    rw [(hX v hv).2] at this
    linarith
  refine ⟨X, fun v hv => ?_⟩
  have hv₂ : T x₂ < v := hT₂.trans_le hv
  obtain ⟨hXJ, hTX⟩ := hX v hv₂
  have hXx₀ : X v ≤ x₀ := by
    by_contra hc
    push Not at hc
    have := hTanti hx₀J hXJ hc
    rw [hTX, hT₀] at this
    linarith
  refine ⟨⟨hXJ.1, hXx₀⟩, hTX, ?_⟩
  -- `X` is continuous at `v`: `-X` is strictly increasing with an open image.
  have hnhds : Ioi (T x₂) ∈ 𝓝 v := Ioi_mem_nhds hv₂
  have hmono : StrictMonoOn (fun w => -X w) (Ioi (T x₂)) := fun w₁ hw₁ w₂ hw₂ hlt => by
    simp only [neg_lt_neg_iff]
    by_contra hc
    push Not at hc
    have := hTanti.antitoneOn (hX w₁ hw₁).1 (hX w₂ hw₂).1 hc
    rw [(hX w₁ hw₁).2, (hX w₂ hw₂).2] at this
    linarith
  have himage : Ioo (-x₂) (-xi) ⊆ (fun w => -X w) '' Ioi (T x₂) := fun w hw => by
    have hwJ : -w ∈ Ioo xi x₁ := ⟨by linarith [hw.2], by linarith [hw.1, hx₂.2]⟩
    refine ⟨T (-w), ?_, by simp only [hXleft (-w) hwJ, neg_neg]⟩
    exact hTanti hwJ hx₂J (by linarith [hw.1])
  have hcont : ContinuousAt (fun w => -X w) v :=
    hmono.continuousAt_of_image_mem_nhds hnhds (Filter.mem_of_superset
      (Ioo_mem_nhds (by linarith [hXlt v hv₂]) (by linarith [hXJ.1])) himage)
  have hXc : ContinuousAt X v := by simpa using hcont.neg
  have hfg : ∀ᶠ w in 𝓝 v, T (X w) = w := Filter.mem_of_superset hnhds fun w hw => (hX w hw).2
  have hd := HasDerivAt.of_local_left_inverse hXc (hT' (X v) hXJ)
    (neg_ne_zero.2 (inv_ne_zero (hspos (X v) hXJ).ne')) hfg
  rwa [inv_neg, inv_inv] at hd

end Travel

end Rate


/-! ### Existence -/

theorem exists_isSolution (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
    {x₀ y₀ z₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hz₀ : 0 ≤ z₀) (hsum : x₀ + y₀ + z₀ = 1) :
    ∃ x y z : ℝ → ℝ, IsSolution b a γ x y z ∧ x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ := by
  rcases eq_or_lt_of_le hy₀ with hy₀' | hy₀'
  · -- No infection: the state is an equilibrium.
    subst hy₀'
    refine ⟨fun _ => x₀, fun _ => 0, fun _ => z₀, fun t _ => ⟨⟨hx₀, by linarith⟩, ?_, ?_, ?_⟩,
      rfl, rfl, rfl⟩ <;>
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) _ using 1
      simp
  rcases eq_or_lt_of_le hx₀ with hx₀' | hx₀'
  · -- No susceptibles: the infection decays exponentially.
    subst hx₀'
    refine ⟨fun _ => 0, fun t => y₀ * exp (-γ * t), fun t => z₀ + y₀ - y₀ * exp (-γ * t),
      fun t _ => ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩, rfl, by simp, by simp⟩
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
      simp
    · have := (((hasDerivAt_id' t).const_mul (-γ)).exp.const_mul y₀).hasDerivWithinAt
        (s := Ici (0 : ℝ))
      convert this using 1
      ring
    · have := ((((hasDerivAt_id' t).const_mul (-γ)).exp.const_mul y₀).const_sub
        (z₀ + y₀)).hasDerivWithinAt (s := Ici (0 : ℝ))
      convert this using 1
      ring
  -- The general case: invert the travel time along the level set of the invariant.
  have hx₀1 : x₀ < 1 := by linarith
  have hx₀I : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hx₀', hx₀1⟩
  obtain ⟨c, hc⟩ : ∃ c, c = invariant b a γ x₀ y₀ := ⟨_, rfl⟩
  have hc₀ : profile b a γ c x₀ = y₀ := hc ▸ profile_invariant x₀ y₀
  obtain ⟨xi, hxi, hzero, hgt⟩ := exists_lastZero hb_pos hb_diff hb_mono ha hγ hx₀I
    (hc₀ ▸ hy₀')
  obtain ⟨x₁, hx₁, hright⟩ := exists_right hb_pos hb_diff (a := a) (γ := γ) c hx₀I
    (hc₀ ▸ hy₀')
  have hpos : ∀ x ∈ Ioc xi x₁, 0 < profile b a γ c x := fun x hx => by
    rcases le_total x x₀ with hle | hle
    · exact hgt x ⟨hx.1, hle⟩
    · exact hright x ⟨hle, hx.2⟩
  obtain ⟨-, hTanti, X, hX⟩ := exists_inverse hb_pos hb_diff hb_mono ha hxi hx₁ hzero hpos
  have hXI : ∀ t, 0 ≤ t → X t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨hxi.1.trans (hX t ht).1.1, (hX t ht).1.2.trans_lt hx₀1⟩
  have hX0 : X 0 = x₀ := by
    have hJ : X 0 ∈ Ioo xi x₁ := ⟨(hX 0 le_rfl).1.1, (hX 0 le_rfl).1.2.trans_lt hx₁.1⟩
    refine hTanti.injOn hJ ⟨hxi.2, hx₁.1⟩ ?_
    rw [(hX 0 le_rfl).2.1]
    exact intervalIntegral.integral_same.symm
  have hYpos : ∀ t, 0 ≤ t → 0 < profile b a γ c (X t) := fun t ht =>
    hpos _ ⟨(hX t ht).1.1, (hX t ht).1.2.trans hx₁.1.le⟩
  have hYd : ∀ t, 0 ≤ t → HasDerivAt (fun t => profile b a γ c (X t))
      (b (X t) / (1 + a * profile b a γ c (X t)) * X t * profile b a γ c (X t) -
        γ * profile b a γ c (X t)) t := fun t ht => by
    have hd := (hasDerivAt_profile (a := a) (γ := γ) hb_pos hb_diff c (hXI t ht)).comp t
      (hX t ht).2.2
    refine hd.congr_deriv ?_
    have hXt := (hXI t ht).1
    have hbX := hb_pos _ (Ioo_subset_Icc_self (hXI t ht))
    have hY := hYpos t ht
    have hG : 0 < 1 + a * profile b a γ c (X t) := by positivity
    simp only [speed]
    field_simp
    ring
  refine ⟨X, fun t => profile b a γ c (X t),
    fun t => z₀ + x₀ + y₀ - X t - profile b a γ c (X t),
    fun t ht => ⟨Ioo_subset_Icc_self (hXI t ht), ?_, (hYd t ht).hasDerivWithinAt, ?_⟩, hX0,
    by simp only [hX0, hc₀], ?_⟩
  · refine (hX t ht).2.2.hasDerivWithinAt.congr_deriv ?_
    simp only [speed]
    ring
  · have hd := (((hX t ht).2.2.const_sub (z₀ + x₀ + y₀)).sub (hYd t ht)).hasDerivWithinAt
      (s := Ici (0 : ℝ))
    refine hd.congr_deriv ?_
    simp only [speed]
    ring
  · simp only [hX0, hc₀]
    ring

/-! ### Uniqueness -/

namespace IsSolution

variable {x y z : ℝ → ℝ}

theorem susceptible_eq_of_infected_eq_zero (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : y 0 = 0) {t : ℝ} (ht : 0 ≤ t) : x t = x 0 := by
  have hy : ∀ s, 0 ≤ s → y s = 0 := fun s hs => h.infected_eq_zero ha hb hy0 hs
  rw [h.susceptible_eq_mul_exp ha hb hy0.ge ht]
  have : ∫ s in (0 : ℝ)..t, -(b (x s) / (1 + a * y s) * y s) = 0 := by
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le ht] at hs
    simp [hy s hs.1]
  rw [this, exp_zero, mul_one]

theorem infected_eq_of_susceptible_eq_zero (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) (hx0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    y t = y 0 * exp (-γ * t) := by
  rw [h.infected_eq_mul_exp ha hb hy0 ht]
  have : ∫ s in (0 : ℝ)..t, (b (x s) / (1 + a * y s) * x s - γ) = -γ * t := by
    rw [intervalIntegral.integral_congr (g := fun _ => -γ) fun s hs => ?_]
    · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    · rw [uIcc_of_le ht] at hs
      simp [h.susceptible_eq_zero ha hb hy0 hx0 hs.1]
  rw [this]

-- Along a solution with `x(0) > 0` and `y(0) > 0`, the travel time from `x(0)` to `x(t)` is `t`.
private theorem travelTime_eq (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) {xi x₁ : ℝ} (hxi : xi ∈ Ioo 0 (x 0))
    (hx₁ : x₁ ∈ Ioo (x 0) 1) (hzero : profile b a γ (invariant b a γ (x 0) (y 0)) xi = 0)
    (hpos : ∀ s ∈ Ioc xi x₁, 0 < profile b a γ (invariant b a γ (x 0) (y 0)) s)
    (hy0 : 0 < y 0) (hsum : x 0 + y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Ioc xi (x 0) ∧ travelTime b a γ (invariant b a γ (x 0) (y 0)) (x 0) (x t) = t := by
  have hb := continuousOn_rate hb_diff
  set c := invariant b a γ (x 0) (y 0)
  have hx0 : 0 < x 0 := hxi.1.trans hxi.2
  have hprof : ∀ s, 0 ≤ s → y s = profile b a γ c (x s) := fun s hs =>
    invariant_eq_iff.1 (h.invariant_eq ha hb_pos hb_diff hy0.le hx0 hsum hs)
  have hanti := h.antitoneOn_susceptible ha hb_pos hb hy0.le
  have hmem : ∀ s, 0 ≤ s → x s ∈ Ioc xi (x 0) := fun s hs => by
    refine ⟨?_, hanti (mem_Ici.2 le_rfl) hs hs⟩
    by_contra hc
    push Not at hc
    obtain ⟨r, hr, hxr⟩ := intermediate_value_Icc' hs
      (h.continuousOn_susceptible.mono Icc_subset_Ici_self) ⟨hc, hxi.2.le⟩
    have := h.infected_pos ha hb hy0 hr.1
    rw [hprof r hr.1, hxr, hzero] at this
    exact lt_irrefl 0 this
  obtain ⟨hT', -, -⟩ := exists_inverse hb_pos hb_diff hb_mono ha hxi hx₁ hzero hpos
  refine ⟨hmem t ht, ?_⟩
  have hd : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt
      (fun s => travelTime b a γ c (x 0) (x s) - s) 0 (Ici s) s := fun s hs => by
    have hJ : x s ∈ Ioo xi x₁ := ⟨(hmem s hs.1).1, (hmem s hs.1).2.trans_lt hx₁.1⟩
    have hc := ((hT' (x s) hJ).comp_hasDerivWithinAt s (h s hs.1).2.1).sub
      (hasDerivWithinAt_id s (Ici 0))
    refine (hc.mono (Ici_subset_Ici.2 hs.1)).congr_deriv ?_
    have hsp := speed_pos hb_pos ha hxi hx₁ hpos ⟨hJ.1, hJ.2.le⟩
    have heq : speed b a γ c (x s) = b (x s) / (1 + a * y s) * x s * y s := by
      simp only [speed, ← hprof s hs.1]
      ring
    rw [← heq, neg_mul_neg, inv_mul_cancel₀ hsp.ne', sub_self]
  have hcont : ContinuousOn (fun s => travelTime b a γ c (x 0) (x s) - s) (Icc 0 t) := by
    intro s hs
    have hJ : x s ∈ Ioo xi x₁ := ⟨(hmem s hs.1).1, (hmem s hs.1).2.trans_lt hx₁.1⟩
    exact ((hT' (x s) hJ).continuousAt.comp_continuousWithinAt
      ((h.continuousOn_susceptible s hs.1).mono Icc_subset_Ici_self)).sub
      continuousWithinAt_id
  have := constant_of_has_deriv_right_zero hcont hd t ⟨ht, le_rfl⟩
  rw [show travelTime b a γ c (x 0) (x 0) = 0 from intervalIntegral.integral_same] at this
  linarith

-- Two solutions with the same initial state agree on `[0, ∞)`.
theorem unique {x' y' z' : ℝ → ℝ} (h : IsSolution b a γ x y z) (h' : IsSolution b a γ x' y' z')
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
    (hy0 : 0 ≤ y 0) (hsum : x 0 + y 0 ≤ 1) (hx : x' 0 = x 0) (hy : y' 0 = y 0)
    (hz : z' 0 = z 0) {t : ℝ} (ht : 0 ≤ t) : x' t = x t ∧ y' t = y t ∧ z' t = z t := by
  have hb := continuousOn_rate hb_diff
  have hy0' : 0 ≤ y' 0 := hy ▸ hy0
  suffices hxy : x' t = x t ∧ y' t = y t by
    refine ⟨hxy.1, hxy.2, ?_⟩
    have h1 := h.add_add_eq ht
    have h2 := h'.add_add_eq ht
    rw [hx, hy, hz, hxy.1, hxy.2] at h2
    linarith
  rcases eq_or_lt_of_le hy0 with hy0z | hy0p
  · refine ⟨?_, ?_⟩
    · rw [h'.susceptible_eq_of_infected_eq_zero ha hb (hy.trans hy0z.symm) ht,
        h.susceptible_eq_of_infected_eq_zero ha hb hy0z.symm ht, hx]
    · rw [h'.infected_eq_zero ha hb (hy.trans hy0z.symm) ht, h.infected_eq_zero ha hb
        hy0z.symm ht]
  rcases eq_or_lt_of_le (h 0 le_rfl).1.1 with hx0z | hx0p
  · refine ⟨?_, ?_⟩
    · rw [h'.susceptible_eq_zero ha hb hy0' (hx.trans hx0z.symm) ht,
        h.susceptible_eq_zero ha hb hy0 hx0z.symm ht]
    · rw [h'.infected_eq_of_susceptible_eq_zero ha hb hy0' (hx.trans hx0z.symm) ht,
        h.infected_eq_of_susceptible_eq_zero ha hb hy0 hx0z.symm ht, hy]
  have hx01 : x 0 < 1 := by linarith
  have hx0I : x 0 ∈ Ioo (0 : ℝ) 1 := ⟨hx0p, hx01⟩
  set c := invariant b a γ (x 0) (y 0) with hc
  have hc₀ : profile b a γ c (x 0) = y 0 := profile_invariant (x 0) (y 0)
  obtain ⟨xi, hxi, hzero, hgt⟩ := exists_lastZero hb_pos hb_diff hb_mono ha hγ hx0I
    (hc₀ ▸ hy0p)
  obtain ⟨x₁, hx₁, hright⟩ := exists_right hb_pos hb_diff (a := a) (γ := γ) c hx0I
    (hc₀ ▸ hy0p)
  have hpos : ∀ s ∈ Ioc xi x₁, 0 < profile b a γ c s := fun s hs => by
    rcases le_total s (x 0) with hle | hle
    · exact hgt s ⟨hs.1, hle⟩
    · exact hright s ⟨hle, hs.2⟩
  have hsum' : x' 0 + y' 0 ≤ 1 := by rw [hx, hy]; exact hsum
  have hT := h.travelTime_eq ha hb_pos hb_diff hb_mono hxi hx₁ hzero hpos hy0p hsum ht
  have hT' := h'.travelTime_eq ha hb_pos hb_diff hb_mono (hx ▸ hxi) (hx ▸ hx₁)
    (by rw [hx, hy]; exact hzero) (by rw [hx, hy]; exact hpos) (hy ▸ hy0p) hsum' ht
  rw [hx, hy] at hT'
  obtain ⟨-, hTanti, -⟩ := exists_inverse hb_pos hb_diff hb_mono ha hxi hx₁ hzero hpos
  have hxeq : x' t = x t := by
    exact hTanti.injOn ⟨hT'.1.1, hT'.1.2.trans_lt hx₁.1⟩ ⟨hT.1.1, hT.1.2.trans_lt hx₁.1⟩
      (hT'.2.trans hT.2.symm)
  refine ⟨hxeq, ?_⟩
  have hp := invariant_eq_iff.1 (h.invariant_eq ha hb_pos hb_diff hy0 hx0p hsum ht)
  have hp' := invariant_eq_iff.1 (h'.invariant_eq ha hb_pos hb_diff hy0' (hx ▸ hx0p) hsum' ht)
  rw [hx, hy] at hp'
  rw [hp, hp', hxeq]

end IsSolution

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
