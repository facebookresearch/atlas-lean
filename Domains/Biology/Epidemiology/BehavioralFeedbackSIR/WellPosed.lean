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

For the behavioral-feedback SIR model of `Basic.lean` (M. Alutto, L. Cianfanelli, G. Como and
F. Fagnani, *Behavioral-feedback SIR epidemic model: analysis and control*, CDC 2025,
Lemma 1), every initial state in the simplex has exactly one solution on `[0, ∞)`.

The transmission rate `b` is only assumed differentiable on `[0, 1]`, so the vector field need
not be locally Lipschitz and the Picard–Lindelöf theorem does not apply. The proof uses the
invariant of motion instead. Along a solution with `x(0) > 0` and `y(0) > 0`, `ψ(x, y) = c`
gives `y = Y(x)` for an explicit profile `Y`, so `x` solves the scalar equation
`x' = -H(x)`, `H(x) = x b(x) Y(x) / (1 + a Y(x))`, and `H > 0` between `x(0)` and the largest
zero `x∞` of `Y` below `x(0)`. The time `T(x) = ∫ₓ^{x(0)} 1 / H` that a solution needs to go
from `x(0)` to `x` is finite on `(x∞, x(0)]` and tends to `∞` at `x∞`, since `H` vanishes at
`x∞` at most linearly. Every solution satisfies `T(x(t)) = t`, which gives uniqueness, and the
inverse of `T` is a solution, which gives existence.

## Main results

* `exists_isSolution`: through every state of the simplex there is a solution.
* `IsSolution.eqOn`: two solutions with the same initial state agree on `[0, ∞)`.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

variable {b : ℝ → ℝ} {a γ : ℝ}

/-! ### The profile `y = Y(x)` of a level set of `ψ` -/

/-- The integral term `∫₁ˣ e^{-g(s)} (-1 + γ / (s b(s))) ds` of `ψ`. -/
private noncomputable def invariantIntegral (b : ℝ → ℝ) (a γ x : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..x, exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s))

/-- The level set `ψ(x, y) = c` as a graph `y = Y(x)`. -/
private noncomputable def profile (b : ℝ → ℝ) (a γ c x : ℝ) : ℝ :=
  exp (integratingExponent b a γ x) * (c + invariantIntegral b a γ x)

/-- The speed `H(x) = x b(x) Y(x) / (1 + a Y(x))` of the susceptible fraction on the level set. -/
private noncomputable def speed (b : ℝ → ℝ) (a γ c x : ℝ) : ℝ :=
  x * b x * profile b a γ c x / (1 + a * profile b a γ c x)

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
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hy₀ : 0 < y₀) :
    ∃ xi ∈ Ioo 0 x₀, profile b a γ (invariant b a γ x₀ y₀) xi = 0 ∧
      ∀ x ∈ Ioc xi x₀, 0 < profile b a γ (invariant b a γ x₀ y₀) x := by
  set c := invariant b a γ x₀ y₀
  have hc₀ : profile b a γ c x₀ = y₀ := profile_invariant x₀ y₀
  obtain ⟨x', hx', hneg⟩ := exists_profile_neg hb_pos hb_diff hb_mono ha hγ c
    (x₀ := x₀) ⟨hx₀.1, hx₀.2.le⟩
  have hcont : ContinuousOn (profile b a γ c) (Icc x' 1) :=
    continuousOn_profile hb_pos hb_diff c ⟨hx'.1, (hx'.2.trans hx₀.2).le⟩
  set S : Set ℝ := Icc x' x₀ ∩ profile b a γ c ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := (hcont.mono (Icc_subset_Icc le_rfl hx₀.2.le)).preimage_isClosed_of_isClosed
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
private theorem exists_le_travelTime (hb_mono : MonotoneOn b (Icc 0 1)) (ha : 0 ≤ a) {c xi x₀ x₁ : ℝ} (hxi : xi ∈ Ioo 0 x₀)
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

end Travel

end Rate

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
