/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Orlicz spaces on a probability space

An Orlicz space is the subspace of almost-everywhere equivalence classes with finite
modular at some positive scale. The Luxemburg gauge uses the unit sublevel of that modular.

## References

* [Biagini and Frittelli, *A unified framework for utility maximization problems: an Orlicz
  space approach* (§2.1, electronic reprint pp. 8–9)][biagini2008orlicz].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- A Young function is nonnegative, even and convex, vanishes at the origin, is finite in a
neighborhood of the origin, and tends to infinity at infinity. The convexity clause uses the
extended nonnegative multiplication convention `0 * ∞ = 0`.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1, electronic reprint pp. 8–9)][biagini2008orlicz]. -/
structure IsOrliczYoungFunction (ψ : ℝ → ℝ≥0∞) : Prop where
  /-- Measurability for the nonnegative integral. -/
  measurable : Measurable ψ
  /-- Symmetry about zero. -/
  even : Function.Even ψ
  /-- Value at the origin. -/
  zero : ψ 0 = 0
  /-- Convexity with extended nonnegative values. -/
  convex : ∀ (x y a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ψ (a * x + b * y) ≤ ENNReal.ofReal a * ψ x + ENNReal.ofReal b * ψ y
  /-- Finiteness on a neighborhood of zero. -/
  finiteNearZero : ∃ ε > 0, ∀ x, |x| < ε → ψ x < ∞
  /-- Divergence at positive infinity. -/
  tendstoTop : Filter.Tendsto ψ Filter.atTop (nhds ∞)

namespace IsOrliczYoungFunction

variable {ψ : ℝ → ℝ≥0∞} (hψ : IsOrliczYoungFunction ψ)

/-- Contracting the argument by a factor in `[0,1]` contracts the modular integrand by at least
that factor.

Source: derived from [Biagini and Frittelli, *A unified framework for utility maximization
problems: an Orlicz space approach* (§2.1, convexity, reprint pp. 8–9)][biagini2008orlicz]. -/
lemma contract (hψ : IsOrliczYoungFunction ψ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    ψ (a * x) ≤ ENNReal.ofReal a * ψ x := by
  simpa [hψ.zero] using hψ.convex x 0 a (1-a) ha (sub_nonneg.mpr ha') (by ring)

/-- The modular integrand is increasing in the absolute value of the argument.

Source: derived from [Biagini and Frittelli, *A unified framework for utility maximization
problems: an Orlicz space approach* (§2.1, evenness and convexity, pp. 8–9)][biagini2008orlicz]. -/
lemma le_of_abs_le (hψ : IsOrliczYoungFunction ψ) {x y : ℝ} (h : |x| ≤ |y|) : ψ x ≤ ψ y := by
  have he (z : ℝ) : ψ |z| = ψ z := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz, hψ.even z]
  rcases eq_or_lt_of_le (abs_nonneg y) with h0 | h0
  · have hx : |x| = 0 := le_antisymm (h.trans h0.ge) (abs_nonneg _)
    rw [← he x, ← he y, hx, ← h0]
  · have ha := div_nonneg (abs_nonneg x) h0.le
    have hb := (div_le_one h0).mpr h
    have hc := hψ.contract ha hb |y|
    rw [div_mul_cancel₀ _ h0.ne', he x, he y] at hc
    exact hc.trans <| by
      simpa only [mul_comm (ψ y), one_mul] using mul_le_mul_right
        (ENNReal.ofReal_le_one.mpr hb) (ψ y)

end IsOrliczYoungFunction

namespace Orlicz

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℝ → ℝ≥0∞}

/-- The Orlicz modular at scale `a`, calculated on almost-everywhere equivalence classes.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1, definition of LΨ, electronic reprint p. 9)][biagini2008orlicz]. -/
noncomputable def modular (P : Measure Ω) (ψ : ℝ → ℝ≥0∞) (a : ℝ) (f : Ω →ₘ[P] ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ψ (a * f ω) ∂P

/-- Membership in `LΨ` means the modular is finite at some strictly positive scale.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1, definition of LΨ, electronic reprint p. 9)][biagini2008orlicz]. -/
def HasFiniteModular (P : Measure Ω) (ψ : ℝ → ℝ≥0∞) (f : Ω →ₘ[P] ℝ) : Prop :=
  ∃ a > 0, modular P ψ a f < ∞

/-- The Luxemburg gauge `inf {c > 0 : E[Ψ(f/c)] ≤ 1}`. It is computed in `ℝ≥0∞` before taking
any real-valued norm. In particular, the infimum of an empty defining set is infinite.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1, Luxemburg norm, electronic reprint p. 9)][biagini2008orlicz]. -/
noncomputable def luxemburgGauge (P : Measure Ω) (ψ : ℝ → ℝ≥0∞) (f : Ω →ₘ[P] ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℝ) (_ : 0 < c) (_ : modular P ψ c⁻¹ f ≤ 1), ENNReal.ofReal c

private lemma modular_zero (hψ : IsOrliczYoungFunction ψ) :
    modular P ψ 1 0 = 0 := by
  calc
    _ = ∫⁻ _ : Ω, 0 ∂P := lintegral_congr_ae <| by
      filter_upwards [AEEqFun.coeFn_zero (μ := P) (β := ℝ)] with ω hω
      simp [hω, hψ.zero]
    _ = 0 := lintegral_zero

private lemma modular_smul (hψ : IsOrliczYoungFunction ψ) (a r : ℝ) (f : Ω →ₘ[P] ℝ) :
    modular P ψ a (r • f) = modular P ψ (a * |r|) f := by
  apply lintegral_congr_ae
  filter_upwards [AEEqFun.coeFn_smul r f] with ω hω
  rw [hω]
  change ψ (a * (r * f ω)) = _
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, mul_assoc]
  · rw [abs_of_neg hr, mul_neg, neg_mul, ← mul_assoc, hψ.even]

private lemma modular_add_le (hψ : IsOrliczYoungFunction ψ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (f g : Ω →ₘ[P] ℝ) :
    modular P ψ (a*b/(a+b)) (f + g) ≤ modular P ψ a f + modular P ψ b g := by
  let c := b / (a+b)
  let d := a / (a+b)
  have hpos : 0 < a+b := add_pos ha hb
  have hc : 0 ≤ c := div_nonneg hb.le hpos.le
  have hd : 0 ≤ d := div_nonneg ha.le hpos.le
  have hsum : c+d = 1 := by dsimp [c,d]; rw [← add_div, add_comm b a, div_self hpos.ne']
  have h1 : ENNReal.ofReal c ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    linarith
  have h2 : ENNReal.ofReal d ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    linarith
  have hm : Measurable (fun ω => ψ (a * f ω)) := hψ.measurable.comp
    (measurable_const.mul f.stronglyMeasurable.measurable)
  calc
    modular P ψ (a*b/(a+b)) (f + g) ≤ ∫⁻ ω, ψ (a * f ω) + ψ (b * g ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [AEEqFun.coeFn_add f g] with ω hω
      have heq : a*b/(a+b) * (f ω + g ω) = c * (a * f ω) + d * (b * g ω) := by
        dsimp [c,d]
        field_simp [hpos.ne']
      change ψ (a*b/(a+b) * (f + g) ω) ≤ _
      rw [hω]
      change ψ (a*b/(a+b) * (f ω + g ω)) ≤ _
      rw [heq]
      exact (hψ.convex _ _ c d hc hd hsum).trans <| add_le_add
        (by simpa only [mul_comm (ψ (a*f ω)), one_mul] using mul_le_mul_right h1 (ψ (a*f ω)))
        (by simpa only [mul_comm (ψ (b*g ω)), one_mul] using mul_le_mul_right h2 (ψ (b*g ω)))
    _ = _ := lintegral_add_left hm _

/-- The Orlicz space as a linear subspace of `L⁰(P)`, with no choice of representatives in
its carrier or linear operations.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1, linear structure of LΨ, p. 9)][biagini2008orlicz]. -/
noncomputable def space (P : Measure Ω) (ψ : ℝ → ℝ≥0∞) (hψ : IsOrliczYoungFunction ψ) :
    Submodule ℝ (Ω →ₘ[P] ℝ) where
  carrier := {f | HasFiniteModular P ψ f}
  zero_mem' := ⟨1, zero_lt_one, by rw [modular_zero hψ]; exact ENNReal.zero_lt_top⟩
  add_mem' := by
    rintro f g ⟨a, ha, haf⟩ ⟨b, hb, hbg⟩
    exact ⟨a*b/(a+b), by positivity,
      (modular_add_le hψ ha hb f g).trans_lt (ENNReal.add_lt_top.mpr ⟨haf, hbg⟩)⟩
  smul_mem' := by
    rintro r f ⟨a, ha, haf⟩
    by_cases h : r = 0
    · subst r
      rw [zero_smul]
      exact ⟨1, zero_lt_one, by rw [modular_zero hψ]; exact ENNReal.zero_lt_top⟩
    · have hr : 0 < |r| := abs_pos.mpr h
      exact ⟨a/|r|, by positivity, by rw [modular_smul hψ, div_mul_cancel₀ _ hr.ne']; exact haf⟩

/-- On the Orlicz space the Luxemburg gauge is finite. A scale with finite modular can be
contracted until its modular is at most one.

Source: derived from [Biagini and Frittelli, *A unified framework for utility maximization
problems: an Orlicz space approach* (§2.1, Luxemburg norm, p. 9)][biagini2008orlicz]. -/
lemma luxemburgGauge_lt_top (hψ : IsOrliczYoungFunction ψ) {f : Ω →ₘ[P] ℝ}
    (hf : HasFiniteModular P ψ f) : luxemburgGauge P ψ f < ∞ := by
  obtain ⟨a, ha, hf⟩ := hf
  let v := modular P ψ a f
  let k : ℝ := (1 + v.toReal)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := by
    change (1 + v.toReal)⁻¹ ≤ 1
    exact (inv_le_one₀ (by positivity : 0 < 1 + v.toReal)).mpr
      (le_add_of_nonneg_right v.toReal_nonneg)
  have hm : modular P ψ (k*a) f ≤ 1 := by
    calc
      modular P ψ (k*a) f ≤ ∫⁻ ω, ENNReal.ofReal k * ψ (a * f ω) ∂P := by
        apply lintegral_mono
        intro ω
        simpa only [mul_assoc] using hψ.contract hk.le hk1 (a * f ω)
      _ = ENNReal.ofReal k * v := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ 1 := by
        have hv : v ≠ ∞ := hf.ne
        rw [← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_mul hk.le, ENNReal.ofReal_le_one]
        change (1 + v.toReal)⁻¹ * v.toReal ≤ 1
        rw [inv_mul_eq_div, div_le_one (by positivity)]
        exact le_add_of_nonneg_left zero_le_one
  have hc : 0 < (k*a)⁻¹ := by positivity
  have hle : luxemburgGauge P ψ f ≤ ENNReal.ofReal (k*a)⁻¹ := by
    unfold luxemburgGauge
    exact iInf_le_of_le (k*a)⁻¹ <| iInf_le_of_le hc <| iInf_le _ (by simpa using hm)
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Any essentially bounded function belongs to the Orlicz space on a finite measure space.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1, the bounded-function inclusion, p. 9)][biagini2008orlicz]. -/
lemma hasFiniteModular_of_bounded [IsFiniteMeasure P] (hψ : IsOrliczYoungFunction ψ)
    {f : Ω →ₘ[P] ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ᵐ ω ∂P, |f ω| ≤ B) :
    HasFiniteModular P ψ f := by
  obtain ⟨ε, hε, hfinite⟩ := hψ.finiteNearZero
  let c := ε / (B + 1)
  have hc : 0 < c := div_pos hε (by linarith)
  have hsmall : |c * B| < ε := by
    rw [abs_of_nonneg (mul_nonneg hc.le hB)]
    change ε / (B + 1) * B < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < B + 1)]
    nlinarith
  refine ⟨c, hc, ?_⟩
  calc
    modular P ψ c f ≤ ∫⁻ _ : Ω, ψ (c * B) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hf] with ω hω
      apply hψ.le_of_abs_le
      rw [abs_mul, abs_mul, abs_of_nonneg hc.le, abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_left hω hc.le
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (hfinite _ hsmall) (measure_lt_top _ _)

/-- The constant one equivalence class lies in the Orlicz space on a finite measure space.

Source: derived from [Biagini and Frittelli, *A unified framework for utility maximization
problems: an Orlicz space approach* (§2.1, bounded-function inclusion, p. 9)][biagini2008orlicz]. -/
lemma one_mem_space [IsFiniteMeasure P] (hψ : IsOrliczYoungFunction ψ) :
    (1 : Ω →ₘ[P] ℝ) ∈ space P ψ hψ := by
  apply hasFiniteModular_of_bounded hψ zero_le_one
  filter_upwards [AEEqFun.coeFn_one (μ := P) (β := ℝ)] with ω hω
  simp [hω]

end Orlicz

end MeasureTheory
