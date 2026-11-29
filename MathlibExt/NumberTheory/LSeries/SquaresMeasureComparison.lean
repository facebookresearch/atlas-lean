/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Comparing the squares with a continuous measure

Let `ν = ∑_{n ≥ 1} δ_n` and `ν' = δ_1 + λ_{[1, ∞)}`, with `λ` Lebesgue measure, and let `μ`, `μ'` be
their images under `t ↦ t^2`. Then `ν((0, t]) ≤ ν'((0, t])` and `μ((0, t]) ≤ μ'((0, t])` for
`t > 0`, so the integrated distribution functions compare too; `t^{-σ}` is integrable for `μ` and
`μ'` when `σ > 1/2`; and `μ̂(s) = ζ(2s)`, `μ̂'(s) = s/(s - 1/2)` for `Re s > 1/2`. These are the
measures of Oesterlé's second example after Lemme 3 of §3.3.

## Proof

`ν((0, t]) = ⌊t⌋ ≤ t = ν'((0, t])` for `t ≥ 1`, and both measures give no mass to `(-∞, 0]`, so
`μ((0, t]) = ν((0, √t])`. The transforms come from Mathlib's
`zeta_eq_tsum_one_div_nat_add_one_cpow` and `integral_Ioi_cpow_of_lt`, through `integral_map`,
`integral_sum_measure` and `integral_add_measure`.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 2) (p. 316).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set
open scoped ENNReal

namespace SquaresMeasureComparison

-- `ν = ∑_{n ≥ 1} δ_n`.
private noncomputable def nu : Measure ℝ := Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)

-- `ν' = δ_1 + λ_{[1, ∞)}`.
private noncomputable def nu' : Measure ℝ := Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))

private theorem nu_apply {S : Set ℝ} (hS : MeasurableSet S) :
    nu S = ∑' n : ℕ, S.indicator 1 ((n : ℝ) + 1) := by
  simp only [nu, Measure.sum_apply _ hS, Measure.dirac_apply' _ hS]

private theorem nu'_apply {S : Set ℝ} (hS : MeasurableSet S) :
    nu' S = S.indicator 1 (1 : ℝ) + volume (S ∩ Ici 1) := by
  simp only [nu', FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hS,
    Measure.restrict_apply hS]

private theorem nu_Iic : nu (Iic 0) = 0 := by
  rw [nu_apply measurableSet_Iic]
  exact tsum_eq_zero_iff.2 fun n =>
    indicator_of_notMem (by simp only [mem_Iic, not_le]; positivity) _

private theorem nu'_Iic : nu' (Iic 0) = 0 := by
  have h : Iic (0 : ℝ) ∩ Ici 1 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  rw [nu'_apply measurableSet_Iic, h, measure_empty, add_zero]
  exact indicator_of_notMem (by norm_num) _

-- The distribution functions: `ν((0, t]) ≤ ν'((0, t])` for `t > 0`.
private theorem nu_Ioc_le {t : ℝ} (ht : 0 < t) : nu (Ioc 0 t) ≤ nu' (Ioc 0 t) := by
  rw [nu_apply measurableSet_Ioc, nu'_apply measurableSet_Ioc]
  rcases lt_or_ge t 1 with h1 | h1
  · rw [tsum_eq_zero_iff.2 fun n => indicator_of_notMem (fun hn => by
      have : (1 : ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
      exact absurd hn.2 (by linarith)) _]
    exact bot_le
  · have hI : Ioc 0 t ∩ Ici 1 = Icc 1 t := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨by linarith, h⟩, h'⟩
    have hmem : ∀ n : ℕ, (n : ℝ) + 1 ∈ Ioc 0 t ↔ n ∈ Finset.range ⌊t⌋₊ := by
      intro n
      rw [Finset.mem_range, mem_Ioc, Nat.lt_iff_add_one_le, Nat.le_floor_iff ht.le]
      push_cast
      exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩
    have hsum : ∑' n : ℕ, (Ioc 0 t).indicator 1 ((n : ℝ) + 1) = (⌊t⌋₊ : ℝ≥0∞) := by
      have hind : ∀ n : ℕ, (Ioc 0 t).indicator (1 : ℝ → ℝ≥0∞) ((n : ℝ) + 1) =
          if n ∈ Finset.range ⌊t⌋₊ then 1 else 0 := fun n => by
        simp only [indicator_apply, hmem, Pi.one_apply]
      simp_rw [hind]
      rw [tsum_eq_sum (s := Finset.range ⌊t⌋₊)
          fun n hn => ite_eq_right_iff.2 (fun h => absurd h hn),
        Finset.sum_ite_mem,
        Finset.inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, hI, Real.volume_Icc, indicator_of_mem (show (1 : ℝ) ∈ Ioc 0 t from ⟨one_pos, h1⟩)]
    calc (⌊t⌋₊ : ℝ≥0∞) = ENNReal.ofReal ⌊t⌋₊ := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal (Nat.floor_le ht.le)
      _ = ENNReal.ofReal (1 + (t - 1)) := by ring_nf
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (t - 1) := ENNReal.ofReal_add_le
      _ = _ := by simp

-- A measure without mass on `(-∞, 0]` is its own restriction to `(0, ∞)`.
private theorem restrict_Ioi_eq {ρ : Measure ℝ} (hρ : ρ (Iic 0) = 0) :
    ρ.restrict (Ioi 0) = ρ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by
    rw [show {a : ℝ | ¬ a ∈ Ioi 0} = Iic 0 by ext; simp]; exact hρ))

private theorem map_sq_Iic {ρ : Measure ℝ} (hρ : ρ (Iic 0) = 0) :
    ρ.map (fun u : ℝ => u ^ 2) (Iic 0) = 0 := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  exact measure_mono_null (fun u hu => by
    simp only [mem_preimage, mem_Iic] at hu ⊢; nlinarith [sq_nonneg u]) hρ

private theorem map_sq_Ioc {ρ : Measure ℝ} (hρ : ρ (Iic 0) = 0) {t : ℝ} :
    ρ.map (fun u : ℝ => u ^ 2) (Ioc 0 t) = ρ (Ioc 0 (Real.sqrt t)) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioc,
    ← measure_inter_conull (t := Ioi 0) (by rwa [compl_Ioi])]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨⟨-, h2⟩, hu⟩; exact ⟨hu, (Real.le_sqrt' hu).2 h2⟩
  · rintro ⟨hu, h2⟩; exact ⟨⟨by positivity, (Real.le_sqrt' hu).1 h2⟩, hu⟩

-- `(x^2)^{-σ} = 1 / x^{2σ}` for `x ≥ 0`.
private theorem sq_rpow_neg {x : ℝ} (hx : 0 ≤ x) (σ : ℝ) :
    (x ^ 2) ^ (-σ) = 1 / x ^ (2 * σ) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
    show ((2 : ℕ) : ℝ) * -σ = -(2 * σ) by push_cast; ring, Real.rpow_neg hx, one_div]

-- `(x^2)^{-s} = x^{-2s}` for `x > 0`, complex powers.
private theorem sq_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (((x ^ 2 : ℝ)) : ℂ) ^ (-s) = (x : ℂ) ^ (-(2 * s)) := by
  have him : (Complex.log (x : ℂ) * 2).im = 0 := by
    rw [← Complex.ofReal_log hx.le]; simp
  rw [Complex.ofReal_pow, ← Complex.cpow_ofNat, ← Complex.cpow_mul _
    (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos.le)]
  ring_nf

-- `t^{-σ}` is integrable for `ν` and `ν'` after the substitution `t = u^2`, for `σ > 1/2`.
private theorem integrable_nu {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable (fun u : ℝ => (u ^ 2) ^ (-σ)) nu := by
  refine integrable_sum_measure (fun n => (integrable_const _).congr (ae_eq_dirac _).symm) ?_
  simp only [integral_dirac, Real.norm_eq_abs]
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by linarith : 1 < 2 * σ))
  refine h.congr fun n => ?_
  rw [abs_of_nonneg (by positivity), sq_rpow_neg (by positivity)]
  push_cast; rfl

private theorem integrable_nu' {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable (fun u : ℝ => (u ^ 2) ^ (-σ)) nu' := by
  refine ((integrable_const _).congr (ae_eq_dirac _).symm).add_measure ?_
  refine (integrableOn_Ici_iff_integrableOn_Ioi).2 ?_
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * σ) < -1) one_pos).congr_fun
    (fun u hu => ?_) measurableSet_Ioi
  have hu : 0 < u := one_pos.trans hu
  rw [sq_rpow_neg hu.le, one_div, ← Real.rpow_neg hu.le]

private theorem integrableOn_map {ρ : Measure ℝ} (hρ : ρ (Iic 0) = 0) {σ : ℝ}
    (h : Integrable (fun u : ℝ => (u ^ 2) ^ (-σ)) ρ) :
    IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ρ.map fun u : ℝ => u ^ 2) := by
  rw [IntegrableOn, restrict_Ioi_eq (map_sq_Iic hρ)]
  exact (integrable_map_measure
    (measurable_id.pow_const (-σ)).aestronglyMeasurable (by fun_prop)).2 h

private theorem integrable_cpow_map {ρ : Measure ℝ} (hρ : ρ (Iic 0) = 0) {s : ℂ}
    (h : Integrable (fun u : ℝ => (u ^ 2) ^ (-s.re)) ρ) :
    Integrable (fun t : ℝ => (t : ℂ) ^ (-s)) (ρ.map fun u : ℝ => u ^ 2) := by
  have hI := integrableOn_map hρ h
  rw [IntegrableOn, restrict_Ioi_eq (map_sq_Iic hρ)] at hI
  refine hI.mono' (Complex.measurable_ofReal.pow_const (-s)).aestronglyMeasurable ?_
  have hae : ∀ᵐ t ∂(ρ.map fun u : ℝ => u ^ 2), 0 < t := by
    rw [ae_iff, show {a : ℝ | ¬ 0 < a} = Iic 0 by ext; simp]; exact map_sq_Iic hρ
  filter_upwards [hae] with t ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, neg_re]

end SquaresMeasureComparison

open SquaresMeasureComparison

/-- **Comparing the squares with a continuous measure.** Let `ν = ∑_{n ≥ 1} δ_n`, where `δ_n` is
the Dirac measure at `n`, let `ν' = δ_1 + λ_{[1, ∞)}`, where `λ_{[1, ∞)}` is Lebesgue measure on
`[1, ∞)`, and let `μ` and `μ'` be the images of `ν` and `ν'` under `t ↦ t^2`. Then for every
`t > 0`
$$\nu((0, t]) \le \nu'((0, t]) \qquad\text{and}\qquad \mu((0, t]) \le \mu'((0, t]),$$
so that `∫_0^x μ((0, t]) dt ≤ ∫_0^x μ'((0, t]) dt` for every `x ≥ 0`. For `σ > 1/2` the function
`t^{-σ}` is integrable on `(0, ∞)` for `μ` and for `μ'`, and for `Re s > 1/2`
$$\hat\mu(s) = \int t^{-s}\,d\mu(t) = \zeta(2s), \qquad
  \hat\mu'(s) = \int t^{-s}\,d\mu'(t) = \frac{s}{s - 1/2}.$$

Here `ν` is `Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)`, `ν'` is
`Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))`, the images are
`Measure.map (fun u => u ^ 2)`, the
integrals of the distribution functions are lower Lebesgue integrals over `Ioc 0 x`, and `ζ` is
Mathlib's `riemannZeta`. Oesterlé states the integrability and the transforms for `σ > 1`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 2) (p. 316). -/
theorem squares_measure_comparison :
    (∀ t : ℝ, 0 < t →
      (Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)) (Ioc 0 t) ≤
        (Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))) (Ioc 0 t)) ∧
    (∀ t : ℝ, 0 < t →
      (Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map (fun u : ℝ => u ^ 2)
          (Ioc 0 t) ≤
        (Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))).map (fun u : ℝ => u ^ 2)
          (Ioc 0 t)) ∧
    (∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ioc 0 x, (Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map
          (fun u : ℝ => u ^ 2) (Ioc 0 t) ≤
        ∫⁻ t in Ioc 0 x, (Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))).map
          (fun u : ℝ => u ^ 2) (Ioc 0 t)) ∧
    (∀ σ : ℝ, 1 / 2 < σ →
      IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0)
          ((Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map fun u : ℝ => u ^ 2) ∧
        IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0)
          ((Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))).map fun u : ℝ => u ^ 2)) ∧
    (∀ s : ℂ, 1 / 2 < s.re →
      ∫ t in Ioi 0, (t : ℂ) ^ (-s)
          ∂((Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map fun u : ℝ => u ^ 2) =
        riemannZeta (2 * s) ∧
      ∫ t in Ioi 0, (t : ℂ) ^ (-s)
          ∂((Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))).map fun u : ℝ => u ^ 2) =
        s / (s - 1 / 2)) := by
  have hnu : (Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)) = nu := rfl
  have hnu' : (Measure.dirac 1 + volume.restrict (Ici (1 : ℝ))) = nu' := rfl
  rw [hnu, hnu']
  refine ⟨fun t ht => nu_Ioc_le ht, fun t ht => ?_, fun x _ => ?_, fun σ hσ =>
    ⟨integrableOn_map nu_Iic (integrable_nu hσ), integrableOn_map nu'_Iic (integrable_nu' hσ)⟩,
    fun s hs => ⟨?_, ?_⟩⟩
  · rw [map_sq_Ioc nu_Iic, map_sq_Ioc nu'_Iic]
    exact nu_Ioc_le (Real.sqrt_pos.2 ht)
  · refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
    rw [map_sq_Ioc nu_Iic, map_sq_Ioc nu'_Iic]
    exact nu_Ioc_le (Real.sqrt_pos.2 ht.1)
  · -- `μ̂(s) = ζ(2s)`.
    have hint := integrable_cpow_map nu_Iic (integrable_nu (σ := s.re) hs)
    rw [restrict_Ioi_eq (map_sq_Iic nu_Iic), integral_map (by fun_prop)
      (Complex.measurable_ofReal.pow_const (-s)).aestronglyMeasurable]
    have hint' : Integrable (fun u : ℝ => (((u ^ 2 : ℝ)) : ℂ) ^ (-s)) nu := by
      have h := (integrable_map_measure
        (Complex.measurable_ofReal.pow_const (-s)).aestronglyMeasurable (by fun_prop)).1 hint
      exact h
    rw [nu, integral_sum_measure hint']
    simp only [integral_dirac]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith)]
    refine tsum_congr fun n => ?_
    rw [sq_cpow_neg (by positivity), Complex.cpow_neg, one_div]
    push_cast; rfl
  · -- `μ̂'(s) = s / (s - 1/2)`.
    have hint := integrable_cpow_map nu'_Iic (integrable_nu' (σ := s.re) hs)
    rw [restrict_Ioi_eq (map_sq_Iic nu'_Iic), integral_map (by fun_prop)
      (Complex.measurable_ofReal.pow_const (-s)).aestronglyMeasurable]
    have hint' : Integrable (fun u : ℝ => (((u ^ 2 : ℝ)) : ℂ) ^ (-s)) nu' :=
      (integrable_map_measure
        (Complex.measurable_ofReal.pow_const (-s)).aestronglyMeasurable (by fun_prop)).1 hint
    have h1 : Integrable (fun u : ℝ => (((u ^ 2 : ℝ)) : ℂ) ^ (-s)) (Measure.dirac 1) :=
      hint'.mono_measure (Measure.le_add_right le_rfl)
    have h2 : Integrable (fun u : ℝ => (((u ^ 2 : ℝ)) : ℂ) ^ (-s)) (volume.restrict (Ici 1)) :=
      hint'.mono_measure (Measure.le_add_left le_rfl)
    rw [nu', integral_add_measure h1 h2, integral_dirac, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi (fun u hu => sq_cpow_neg (one_pos.trans hu) s),
      integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
    have hs1 : (1 : ℂ) - 2 * s ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s - 1 / 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    simp only [Complex.ofReal_one, Complex.one_cpow, one_pow]
    rw [show -(2 * s) + 1 = 1 - 2 * s by ring, one_add_div hs1, div_eq_div_iff hs1 hs2]
    ring

end MetaMathlibExt
