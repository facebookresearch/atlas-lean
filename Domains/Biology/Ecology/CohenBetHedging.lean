/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cohen's bet-hedging germination: dormancy is favored if and only if `s E[1/Y] > 1`

A seed bank grows by `n(t + 1) = (H Yₜ + (1 - H) s) n(t)`, where a fraction `H ∈ [0, 1]` of seeds
germinates and yields `Yₜ` seeds each, the rest stays dormant with survival `0 < s < 1`, and the
yields `Yₜ` are independent and identically distributed. The long-run growth rate is
`ρ(H) = E[log(H Y + (1 - H) s)]`.

Under the hypotheses that `μ` is a probability measure, `0 < s < 1`, `Y > 0` is measurable, and
`log Y` and `Y⁻¹` are integrable, we prove:

* `full_germination_optimal_iff`: full germination (`H = 1`) maximizes `ρ` on `[0, 1]` if and only
  if `s E[1/Y] ≤ 1`.
* `growthRate_strictConcaveOn`: if `Y` is not almost surely equal to `s`, then `ρ` is strictly
  concave on `[0, 1]`.

## References

* D. Cohen, "Optimizing reproduction in a randomly varying environment", Journal of Theoretical
  Biology 12 (1966), pp. 119–129, https://doi.org/10.1016/0022-5193(66)90188-3.
-/

@[expose] public section

namespace Domains.Biology.Ecology.CohenBetHedging

open MeasureTheory Filter Topology

/-- **Long-run growth rate.** The long-run growth rate `ρ(H) = E[log(H Y + (1 - H) s)]` of the seed
bank with germination fraction `H`, dormant survival `s`, and random yield `Y`. -/
noncomputable def growthRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (s H : ℝ) : ℝ :=
  ∫ ω, Real.log (H * Y ω + (1 - H) * s) ∂μ

private lemma mix_pos {s y H : ℝ} (hs : 0 < s) (hy : 0 < y) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 < H * y + (1 - H) * s := by
  rcases eq_or_lt_of_le hH0 with rfl | hHpos
  · linarith
  · linarith [mul_pos hHpos hy, mul_nonneg (sub_nonneg.mpr hH1) hs.le]

private lemma log_mix_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s H : ℝ} (hs₀ : 0 < s) (hH0 : 0 ≤ H) (hH1 : H ≤ 1)
    {Y : Ω → ℝ} (hY : Measurable Y) (hpos : ∀ ω, 0 < Y ω)
    (hlog : Integrable (fun ω => Real.log (Y ω)) μ)
    (hinv : Integrable (fun ω => (Y ω)⁻¹) μ) :
    Integrable (fun ω => Real.log (H * Y ω + (1 - H) * s)) μ := by
  have hbound_int : Integrable (fun ω => |Real.log s| + |Real.log (Y ω)| + s * (Y ω)⁻¹) μ :=
    ((integrable_const _).add hlog.abs).add (hinv.const_mul s)
  refine hbound_int.mono'
    (((measurable_const.mul hY).add measurable_const).log).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hy := hpos ω
  have hmix := mix_pos hs₀ hy hH0 hH1
  have hs_inv_nn : 0 ≤ s * (Y ω)⁻¹ := mul_nonneg hs₀.le (inv_nonneg.mpr hy.le)
  constructor
  · rcases le_total (Y ω) s with hys | hsy
    · have hle : Y ω ≤ H * Y ω + (1 - H) * s := by nlinarith
      have hlog_le : Real.log (Y ω) ≤ Real.log (H * Y ω + (1 - H) * s) :=
        Real.log_le_log hy hle
      linarith [neg_abs_le (Real.log (Y ω)), abs_nonneg (Real.log s)]
    · have hle : s ≤ H * Y ω + (1 - H) * s := by nlinarith
      have hlog_le : Real.log s ≤ Real.log (H * Y ω + (1 - H) * s) :=
        Real.log_le_log hs₀ hle
      linarith [neg_abs_le (Real.log s), abs_nonneg (Real.log (Y ω))]
  · have hle : H * Y ω + (1 - H) * s ≤ Y ω * (1 + s * (Y ω)⁻¹) := by
      have hmul : Y ω * (1 + s * (Y ω)⁻¹) = Y ω + s := by field_simp [hy.ne']
      rw [hmul]
      nlinarith
    have hlog_le : Real.log (H * Y ω + (1 - H) * s) ≤ Real.log (Y ω) + s * (Y ω)⁻¹ := by
      calc
        Real.log (H * Y ω + (1 - H) * s) ≤ Real.log (Y ω * (1 + s * (Y ω)⁻¹)) :=
          Real.log_le_log hmix hle
        _ = Real.log (Y ω) + Real.log (1 + s * (Y ω)⁻¹) :=
          Real.log_mul hy.ne' (by linarith)
        _ ≤ Real.log (Y ω) + s * (Y ω)⁻¹ := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + s * (Y ω)⁻¹ by linarith)]
    linarith [le_abs_self (Real.log (Y ω)), abs_nonneg (Real.log s)]

private lemma log_one_add_bounds {t u : ℝ} (ht : 0 < t) (h1tu : 0 < 1 + t * u) :
    u / (1 + t * u) ≤ Real.log (1 + t * u) / t ∧ Real.log (1 + t * u) / t ≤ u := by
  constructor
  · have hinv : Real.log (1 + t * u)⁻¹ ≤ (1 + t * u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1tu)
    rw [Real.log_inv] at hinv
    have hsub : t * u / (1 + t * u) ≤ Real.log (1 + t * u) := by
      have hid : 1 - (1 + t * u)⁻¹ = t * u / (1 + t * u) := by field_simp [h1tu.ne']; ring
      linarith
    rw [le_div_iff₀ ht]
    calc
      u / (1 + t * u) * t = t * u / (1 + t * u) := by ring
      _ ≤ Real.log (1 + t * u) := hsub
  · have hle : Real.log (1 + t * u) ≤ t * u := by
      linarith [Real.log_le_sub_one_of_pos h1tu]
    exact (div_le_iff₀ ht).mpr (by linarith)

/-- **Germination optimality criterion.** Let `μ` be a probability measure, `0 < s < 1`, and `Y` a
measurable yield with `Y > 0` everywhere such that `log Y` and `1 / Y` are integrable. Then full
germination maximizes the long-run growth rate, i.e. `ρ(H) ≤ ρ(1)` for every `H ∈ [0, 1]`, if and
only if `s E[1/Y] ≤ 1`. Equivalently, some germination fraction `H < 1` does strictly better than
`H = 1` if and only if `s E[1/Y] > 1`. This exact criterion is derived directly from the left
derivative `1 - s E[1/Y]` of the concave function `ρ(H) = E[log(H Y + (1 - H) s)]` at `H = 1` in
Cohen's seed-bank model.

Source: Model provenance — D. Cohen, "Optimizing reproduction in a randomly varying environment",
J. Theor. Biol. 12 (1966) 119–129, doi:10.1016/0022-5193(66)90188-3; criterion derived from the
left derivative at `H = 1`. -/
theorem full_germination_optimal_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1) (Y : Ω → ℝ)
    (hY : Measurable Y) (hpos : ∀ ω, 0 < Y ω) (hlog : Integrable (fun ω => Real.log (Y ω)) μ)
    (hinv : Integrable (fun ω => (Y ω)⁻¹) μ) :
    (∀ H : ℝ, 0 ≤ H → H ≤ 1 → growthRate μ Y s H ≤ growthRate μ Y s 1) ↔
      s * ∫ ω, (Y ω)⁻¹ ∂μ ≤ 1 := by
  have _modelBound : s < 1 := hs₁
  have hrho1 : growthRate μ Y s 1 = ∫ ω, Real.log (Y ω) ∂μ := by
    simp [growthRate]
  have hu_int : Integrable (fun ω => s * (Y ω)⁻¹ - 1) μ :=
    (hinv.const_mul s).sub (integrable_const 1)
  have hlog_split (H : ℝ) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (ω : Ω) :
      Real.log (H * Y ω + (1 - H) * s) - Real.log (Y ω) =
        Real.log (1 + (1 - H) * (s * (Y ω)⁻¹ - 1)) := by
    have hy := hpos ω
    have hfactor : H * Y ω + (1 - H) * s = Y ω * (1 + (1 - H) * (s * (Y ω)⁻¹ - 1)) := by
      field_simp [hy.ne']
      ring
    have hpos_r : 0 < 1 + (1 - H) * (s * (Y ω)⁻¹ - 1) := by
      have hmix := mix_pos hs₀ hy hH0 hH1
      rw [hfactor] at hmix
      exact pos_of_mul_pos_right hmix hy.le
    rw [hfactor, Real.log_mul hy.ne' hpos_r.ne', add_sub_cancel_left]
  constructor
  · intro hopt
    let t : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 2)
    have ht_pos (n : ℕ) : 0 < t n := by positivity
    have ht_le_half (n : ℕ) : t n ≤ 1 / 2 := by
      dsimp only [t]
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by norm_num) hn
    have h1tu_pos (n : ℕ) (ω : Ω) : 0 < 1 + t n * (s * (Y ω)⁻¹ - 1) := by
      have h1 : 0 < s * (Y ω)⁻¹ := mul_pos hs₀ (inv_pos.mpr (hpos ω))
      have ht1 : t n ≤ 1 := (ht_le_half n).trans (by norm_num)
      nlinarith [ht_pos n]
    let g : ℕ → Ω → ℝ := fun n ω => Real.log (1 + t n * (s * (Y ω)⁻¹ - 1)) / t n
    have hg_int_le (n : ℕ) : ∫ ω, g n ω ∂μ ≤ 0 := by
      have hH0 : 0 ≤ 1 - t n := by linarith [ht_le_half n]
      have hH1 : 1 - t n ≤ 1 := by linarith [ht_pos n]
      have hle : growthRate μ Y s (1 - t n) - growthRate μ Y s 1 ≤ 0 :=
        sub_nonpos.mpr (hopt (1 - t n) hH0 hH1)
      have hdiff : growthRate μ Y s (1 - t n) - growthRate μ Y s 1 =
          ∫ ω, Real.log (1 + t n * (s * (Y ω)⁻¹ - 1)) ∂μ := by
        rw [growthRate, hrho1, ← integral_sub (log_mix_integrable μ hs₀ hH0 hH1 hY hpos hlog hinv)
          hlog]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simpa only [sub_sub_cancel] using hlog_split (1 - t n) hH0 hH1 ω
      have hg_eq : ∫ ω, g n ω ∂μ = (growthRate μ Y s (1 - t n) - growthRate μ Y s 1) / t n := by
        rw [hdiff, ← integral_div]
      rw [hg_eq]
      exact div_nonpos_of_nonpos_of_nonneg hle (ht_pos n).le
    have hbound_int : Integrable (fun ω => s * (Y ω)⁻¹ + 2) μ :=
      (hinv.const_mul s).add (integrable_const 2)
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have hlim_int : Tendsto (fun n => ∫ ω, g n ω ∂μ) atTop (𝓝 (∫ ω, (s * (Y ω)⁻¹ - 1) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => s * (Y ω)⁻¹ + 2)
        (fun n => ((((measurable_const.mul ((measurable_const.mul hY.inv).sub
          measurable_const)).const_add 1).log).div_const (t n)).aestronglyMeasurable)
        hbound_int (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
      · rw [Real.norm_eq_abs, abs_le]
        have hbd := log_one_add_bounds (ht_pos n) (h1tu_pos n ω)
        have hsy : 0 < s * (Y ω)⁻¹ := mul_pos hs₀ (inv_pos.mpr (hpos ω))
        constructor
        · set u := s * (Y ω)⁻¹ - 1
          have hden : 1 / 2 ≤ 1 + t n * u := by
            have h1 : -1 < u := by linarith
            nlinarith [ht_pos n, ht_le_half n]
          have hlow : -2 ≤ u / (1 + t n * u) := by
            rw [le_div_iff₀ (h1tu_pos n ω)]
            have h1 : -1 < u := by linarith
            nlinarith [ht_pos n, ht_le_half n]
          linarith [hbd.1]
        · linarith [hbd.2]
      · set u := s * (Y ω)⁻¹ - 1
        have hlow : Tendsto (fun n => u / (1 + t n * u)) atTop (𝓝 u) := by
          have hden : Tendsto (fun n => 1 + t n * u) atTop (𝓝 (1 + 0 * u)) :=
            tendsto_const_nhds.add (ht_lim.mul_const u)
          have hdiv : Tendsto (fun n => u / (1 + t n * u)) atTop (𝓝 (u / (1 + 0 * u))) :=
            tendsto_const_nhds.div hden (by norm_num : (1 : ℝ) + 0 * u ≠ 0)
          simpa only [zero_mul, add_zero, div_one] using hdiv
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun n => (log_one_add_bounds (ht_pos n) (h1tu_pos n ω)).1)
          (fun n => (log_one_add_bounds (ht_pos n) (h1tu_pos n ω)).2)
    have hnonpos : ∫ ω, (s * (Y ω)⁻¹ - 1) ∂μ ≤ 0 :=
      le_of_tendsto hlim_int (Eventually.of_forall hg_int_le)
    rw [integral_sub (hinv.const_mul s) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hnonpos
    linarith
  · intro hle H hH0 hH1
    have hintH := log_mix_integrable μ hs₀ hH0 hH1 hY hpos hlog hinv
    have hdiff_le : growthRate μ Y s H - growthRate μ Y s 1 ≤
        (1 - H) * (s * ∫ ω, (Y ω)⁻¹ ∂μ - 1) := by
      rw [growthRate, hrho1, ← integral_sub hintH hlog]
      have hrhs : (1 - H) * (s * ∫ ω, (Y ω)⁻¹ ∂μ - 1) =
          ∫ ω, (1 - H) * (s * (Y ω)⁻¹ - 1) ∂μ := by
        rw [integral_const_mul, integral_sub (hinv.const_mul s) (integrable_const 1),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [hrhs]
      refine integral_mono (hintH.sub hlog) (hu_int.const_mul (1 - H)) fun ω => ?_
      rw [hlog_split H hH0 hH1 ω]
      have hpos_r : 0 < 1 + (1 - H) * (s * (Y ω)⁻¹ - 1) := by
        have h1 : 0 < s * (Y ω)⁻¹ := mul_pos hs₀ (inv_pos.mpr (hpos ω))
        rcases eq_or_lt_of_le hH0 with rfl | hHpos
        · linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr hH1) h1.le]
      linarith [Real.log_le_sub_one_of_pos hpos_r]
    have hprod_le : (1 - H) * (s * ∫ ω, (Y ω)⁻¹ ∂μ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hH1) (sub_nonpos.mpr hle)
    linarith

/-- **Strict concavity of the long-run growth rate.** In Cohen's 1966 seed-bank model (a derived
property), under the hypotheses of the criterion (`μ` a probability measure, `0 < s < 1`, `Y`
measurable with `Y > 0` and `log Y`, `1 / Y` integrable), if moreover `Y` is not almost surely equal
to the dormant survival `s` (it is not the case that `Y = s` almost everywhere), then
`ρ(H) = E[log(H Y + (1 - H) s)]` is strictly concave on `[0, 1]`. (If `Y = s` almost surely, `ρ` is
the constant `log s`.)

Source: Model provenance — D. Cohen, "Optimizing reproduction in a randomly varying environment",
J. Theor. Biol. 12 (1966) 119–129, doi:10.1016/0022-5193(66)90188-3; strict concavity derived
from strict concavity of `log`. -/
theorem growthRate_strictConcaveOn {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1) (Y : Ω → ℝ)
    (hY : Measurable Y) (hpos : ∀ ω, 0 < Y ω) (hlog : Integrable (fun ω => Real.log (Y ω)) μ)
    (hinv : Integrable (fun ω => (Y ω)⁻¹) μ) (hns : ¬ Y =ᵐ[μ] fun _ => s) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (growthRate μ Y s) := by
  have _modelBound : s < 1 := hs₁
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hz : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hx hy ha.le hb.le hab
  have hint_x := log_mix_integrable μ hs₀ hx.1 hx.2 hY hpos hlog hinv
  have hint_y := log_mix_integrable μ hs₀ hy.1 hy.2 hY hpos hlog hinv
  have hint_z := log_mix_integrable μ hs₀ hz.1 hz.2 hY hpos hlog hinv
  let f : Ω → ℝ := fun ω =>
    Real.log ((a * x + b * y) * Y ω + (1 - (a * x + b * y)) * s) -
      (a * Real.log (x * Y ω + (1 - x) * s) + b * Real.log (y * Y ω + (1 - y) * s))
  have hf_int : Integrable f μ := hint_z.sub ((hint_x.const_mul a).add (hint_y.const_mul b))
  have hcomb (ω : Ω) :
      (a * x + b * y) * Y ω + (1 - (a * x + b * y)) * s =
        a * (x * Y ω + (1 - x) * s) + b * (y * Y ω + (1 - y) * s) := by
    have : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linarith
    rw [this]
    ring
  have hf_nn : 0 ≤ f := fun ω => by
    dsimp only [f]
    rw [hcomb ω]
    have hux := mix_pos hs₀ (hpos ω) hx.1 hx.2
    have huy := mix_pos hs₀ (hpos ω) hy.1 hy.2
    have hle := strictConcaveOn_log_Ioi.concaveOn.2 hux huy ha.le hb.le hab
    simp only [smul_eq_mul] at hle
    change 0 ≤ _
    linarith
  have hf_int_pos : 0 < ∫ ω, f ω ∂μ := by
    by_contra hle
    have hle' : ∫ ω, f ω ∂μ ≤ 0 := not_lt.mp hle
    have hzero : ∫ ω, f ω ∂μ = 0 := le_antisymm hle' (integral_nonneg hf_nn)
    have hae : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hzero
    apply hns
    filter_upwards [hae] with ω hω
    by_contra hne
    have hux := mix_pos hs₀ (hpos ω) hx.1 hx.2
    have huy := mix_pos hs₀ (hpos ω) hy.1 hy.2
    have hune : x * Y ω + (1 - x) * s ≠ y * Y ω + (1 - y) * s := by
      intro heq
      have hmul : (x - y) * (Y ω - s) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact hxy (sub_eq_zero.mp h1)
      · exact hne (sub_eq_zero.mp h2)
    have hlt := strictConcaveOn_log_Ioi.2 hux huy hune ha hb hab
    simp only [smul_eq_mul] at hlt
    have hf_pos : 0 < f ω := by
      dsimp only [f]
      rw [hcomb ω]
      linarith
    have hω0 : f ω = 0 := hω
    linarith
  have hint_xy : Integrable (fun ω =>
      a * Real.log (x * Y ω + (1 - x) * s) + b * Real.log (y * Y ω + (1 - y) * s)) μ :=
    (hint_x.const_mul a).add (hint_y.const_mul b)
  have hint_eq : ∫ ω, f ω ∂μ =
      growthRate μ Y s (a * x + b * y) - (a * growthRate μ Y s x + b * growthRate μ Y s y) := by
    dsimp only [f, growthRate]
    rw [integral_sub hint_z hint_xy,
      integral_add (hint_x.const_mul a) (hint_y.const_mul b),
      integral_const_mul, integral_const_mul]
  simp only [smul_eq_mul]
  linarith

end Domains.Biology.Ecology.CohenBetHedging
