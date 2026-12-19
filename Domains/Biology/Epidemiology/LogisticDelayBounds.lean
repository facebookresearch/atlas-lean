/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LogisticDelayEpidemic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds and limits for the logistic delay epidemic equation

Use only the right derivatives in the definition of a solution. On a finite interval
the per-capita growth rate has a lower bound. An exponential barrier then keeps the
solution positive. Applying an integrating factor to its reciprocal gives the strict
logistic comparison, without assuming the initial value lies below the logistic ceiling.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.LogisticDelayEpidemic

open Real Set Filter
open scoped Topology

private theorem rise {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∃ v, HasDerivWithinAt u v (Ici x) x ∧ 0 < v) : u a < u b := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hu
  have step (s : ℝ) (hs : s ∈ Ico a b) : ∃ y ∈ Icc a b, u s < u y := by
    obtain ⟨v, hv, hpos⟩ := hd s hs
    have he := hv.neg.liminf_right_slope_le (neg_neg_of_pos hpos)
    have hy' : ∀ᶠ y in 𝓝[>] s, s < y ∧ y < b :=
      Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2))
    obtain ⟨y, hy, hsy, hyb⟩ := (he.and_eventually hy').exists
    refine ⟨y, ⟨hs.1.trans (le_of_lt hsy), le_of_lt hyb⟩, ?_⟩
    rw [slope_def_field] at hy
    have hn := (div_lt_iff₀ (sub_pos.mpr hsy)).mp hy
    simp only [Pi.neg_apply, zero_mul] at hn
    linarith
  have hxb : x = b := by
    by_contra h
    obtain ⟨y, hy, hxy⟩ := step x ⟨hx.1, lt_of_le_of_ne hx.2 h⟩
    exact hxy.not_ge (hmax hy)
  subst x
  obtain ⟨y, hy, hay⟩ := step a ⟨le_rfl, hab⟩
  exact hay.trans_le (hmax hy)

private theorem no_growth {u v : ℝ → ℝ} {L D : ℝ} (hu : ContinuousOn u (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt u (v t) (Ici t) t)
    (hl : Tendsto u atTop (𝓝 L)) (hv : Tendsto v atTop (𝓝 D)) : D ≤ 0 := by
  by_contra! h
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((hv.eventually_const_lt (show D / 2 < D by linarith)).and
      ((hl.eventually_const_lt (show L - D / 4 < L by linarith)).and
        (hl.eventually_lt_const (show L < L + D / 4 by linarith)))))
  have h₀ := hT T le_rfl
  have h₁ := hT (T + 1) (by linarith)
  have hinc : u T - D / 2 * T < u (T + 1) - D / 2 * (T + 1) := by
    apply rise (u := fun x => u x - D / 2 * x) (by linarith)
    · exact (hu.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr h₀.1))).sub
        (continuousOn_const.mul continuousOn_id)
    · intro x hx
      obtain ⟨hx0, hxv, _⟩ := hT x hx.1
      exact ⟨_, (hd x hx0).sub (((hasDerivAt_id' x).const_mul (D / 2)).hasDerivWithinAt),
        by linarith⟩
  linarith [h₀.2.2.1, h₁.2.2.2]

/-- For positive rates and delay, any nonzero limit of a solution of the unscaled
logistic delay equation is the endemic equilibrium. The history need not be positive. -/
theorem IsSolution.delay_limit_eq {β γ τ L : ℝ} {Φ F : ℝ → ℝ} (hF : IsSolution β γ τ Φ F)
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) (hl : Tendsto F atTop (𝓝 L)) (hne : L ≠ 0) :
    L = β / (β + γ) := by
  have hc := hF.continuousOn.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ.le))
  have hshift : Tendsto (fun t => F (t - τ)) atTop (𝓝 L) := by
    simpa only [sub_eq_add_neg, Function.comp_def, id_eq] using
      hl.comp (tendsto_atTop_add_const_right atTop (-τ) tendsto_id)
  have hv := hl.mul ((((tendsto_const_nhds (x := (1 : ℝ))).sub hl).const_mul β).sub
    (hshift.const_mul γ))
  have h₁ := no_growth hc hF.hasDerivWithinAt hl hv
  have h₂ := no_growth hc.neg (fun t ht => (hF.hasDerivWithinAt t ht).neg) hl.neg hv.neg
  have he : L * (β * (1 - L) - γ * L) = 0 := by linarith
  apply (eq_div_iff (add_pos hβ hγ).ne').mpr
  linarith [(mul_eq_zero.mp he).resolve_left hne]

variable {β γ τ : ℝ} {φ f : ℝ → ℝ}

private theorem positive (hf : IsScaledSolution β γ τ φ f) (h₀ : 0 < f 0)
    {T : ℝ} (hT : 0 ≤ T) : 0 < f T := by
  let r (t : ℝ) := β * τ * (1 - β / (β + γ) * f t - γ / (β + γ) * f (t - 1))
  have hc : ContinuousOn f (Icc 0 T) := hf.continuousOn.mono fun x hx => by
    exact (show (-1 : ℝ) ≤ 0 by norm_num).trans hx.1
  have hc' : ContinuousOn (fun t => f (t - 1)) (Icc 0 T) :=
    hf.continuousOn.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => show -1 ≤ x - 1 by linarith [hx.1])
  have hr : ContinuousOn r (Icc 0 T) := continuousOn_const.mul
    ((continuousOn_const.sub (continuousOn_const.mul hc)).sub (continuousOn_const.mul hc'))
  obtain ⟨l, hl⟩ := isCompact_Icc.bddBelow_image hr
  let B (x : ℝ) := -f 0 * exp ((l - 1) * x)
  have hB (x : ℝ) : HasDerivAt B ((l - 1) * B x) x := by
    refine ((((hasDerivAt_id' x).const_mul (l - 1)).exp).const_mul (-f 0)).congr_deriv ?_
    dsimp [B]; ring
  have h := image_le_of_liminf_slope_right_lt_deriv_boundary (f := -f)
    (f' := fun x => -(f x * r x)) hc.neg (fun x hx _ hv => by
      apply (hf.hasDerivWithinAt x hx.1).neg.liminf_right_slope_le
      dsimp [r] at hv
      linarith) (show (-f) 0 ≤ B 0 by simp [B]) hB (fun x hx he => by
        have hx' := hl (mem_image_of_mem r (show x ∈ Icc 0 T from ⟨hx.1, hx.2.le⟩))
        have hn : B x < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos h₀) (exp_pos _)
        change -f x = B x at he
        rw [← he] at hn ⊢
        nlinarith) (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)
  exact neg_neg_iff_pos.mp
    (lt_of_le_of_lt h (mul_neg_of_neg_of_pos (neg_neg_of_pos h₀) (exp_pos _)))

/-- With positive rates and delay and a positive history on `[-1,0]`, every scaled
solution stays positive and, at every positive time, lies strictly below the undelayed
logistic comparison curve starting at the same initial value. -/
theorem IsScaledSolution.strict_logistic_bound (hf : IsScaledSolution β γ τ φ f)
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) (hφ : ∀ s ∈ Icc (-1 : ℝ) 0, 0 < φ s)
    {T : ℝ} (hT : 0 < T) :
    0 < f T ∧ f T < φ 0 / (β / (β + γ) * φ 0 + (1 - β / (β + γ) * φ 0) * exp (-(β * τ * T))) := by
  have h0 : (0 : ℝ) ∈ Icc (-1) 0 := by simp
  have hf0 := hf.eqOn_history h0
  have hpos : ∀ x, 0 ≤ x → 0 < f x := fun _ hx => positive hf (hf0.symm ▸ hφ 0 h0) hx
  let a := β * τ
  let b := β / (β + γ)
  have ha : 0 < a := mul_pos hβ hτ
  have hb : 0 < b := div_pos hβ (add_pos hβ hγ)
  have hinc : exp (a * 0) * ((f 0)⁻¹ - b) < exp (a * T) * ((f T)⁻¹ - b) := by
    apply rise (u := fun x => exp (a * x) * ((f x)⁻¹ - b)) hT
    · have hc : ContinuousOn f (Icc 0 T) := hf.continuousOn.mono fun x hx =>
        (show (-1 : ℝ) ≤ 0 by norm_num).trans hx.1
      exact (continuous_const.mul continuous_id).rexp.continuousOn.mul
        ((hc.inv₀ fun x hx => (hpos x hx.1).ne').sub continuousOn_const)
    · intro x hx
      have hx0 := hpos x hx.1
      have hprev : 0 < f (x - 1) := by
        rcases le_total 0 (x - 1) with h | h
        · exact hpos _ h
        · have hm : x - 1 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx.1], h⟩
          rw [hf.eqOn_history hm]; exact hφ _ hm
      refine ⟨_, (((hasDerivAt_id' x).const_mul a).exp.hasDerivWithinAt).fun_mul
        (((hf.hasDerivWithinAt x hx.1).fun_inv hx0.ne').sub_const b), ?_⟩
      have he : 0 < exp (a * x) * a * (γ / (β + γ)) * f (x - 1) / f x := by positivity
      convert he using 1
      dsimp [a, b]
      field_simp
      ring
  refine ⟨hpos T hT.le, ?_⟩
  rw [← hf0]
  have hu := hpos 0 le_rfl
  have hv := hpos T hT.le
  have hw : 0 < exp (a * T) := exp_pos _
  have h1 := one_le_exp_iff.mpr (mul_nonneg ha.le hT.le)
  change f T < f 0 / (b * f 0 + (1 - b * f 0) * exp (-(a * T)))
  rw [exp_neg, lt_div_iff₀]
  · simp only [mul_zero, exp_zero, one_mul] at hinc
    field_simp at hinc ⊢
    linarith
  · field_simp
    nlinarith [mul_nonneg (mul_pos hb hu).le (sub_nonneg.mpr h1)]

/-- For positive rates and delay and a positive history, the scaled solution is strictly
below the larger of its initial value and the logistic ceiling at positive times. It is
eventually below any strictly larger ceiling, and any finite limit must be one. -/
theorem IsScaledSolution.scaled_logistic_bounds (hf : IsScaledSolution β γ τ φ f)
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) (hφ : ∀ s ∈ Icc (-1 : ℝ) 0, 0 < φ s) :
    (∀ t, 0 < t → f t < max (φ 0) (β / (β + γ))⁻¹) ∧
    (∀ δ, 0 < δ → ∀ᶠ t in atTop, f t < (β / (β + γ))⁻¹ + δ) ∧
    ∀ L, Tendsto f atTop (𝓝 L) → L = 1 := by
  let b := β / (β + γ)
  have hb : 0 < b := div_pos hβ (add_pos hβ hγ)
  have h0 := hφ 0 (by simp)
  have ha := mul_pos hβ hτ
  have hcomp {t : ℝ} (ht : 0 < t) := hf.strict_logistic_bound hβ hγ hτ hφ ht
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    apply (hcomp ht).2.trans_le
    let e := exp (-(β * τ * t))
    have he : 0 < e := exp_pos _
    have he' : e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos ha ht).le)
    change φ 0 / (b * φ 0 + (1 - b * φ 0) * e) ≤ max (φ 0) b⁻¹
    rcases le_total (b * φ 0) 1 with h | h
    · apply le_trans _ (le_max_right _ _)
      have hd := mul_nonneg (sub_nonneg.mpr h) he.le
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
    · apply le_trans _ (le_max_left _ _)
      have hd : 1 ≤ b * φ 0 + (1 - b * φ 0) * e := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he')]
      exact div_le_self h0.le hd
  · intro δ hδ
    have he : Tendsto (fun t => exp (-(β * τ * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    have hd := (he.const_mul (1 - b * φ 0)).const_add (b * φ 0)
    have hlim : Tendsto (fun t => φ 0 / (b * φ 0 + (1 - b * φ 0) * exp (-(β * τ * t))))
        atTop (𝓝 b⁻¹) := by
      have hl := (tendsto_const_nhds (x := φ 0)).div hd (by simp [hb.ne', h0.ne'])
      simp only [mul_zero, add_zero, show φ 0 / (b * φ 0) = b⁻¹ by field_simp] at hl
      exact hl
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually_lt_const (lt_add_of_pos_right _ hδ)] with t ht hu
    exact (hcomp ht).2.trans hu
  · intro L hl
    have hne : L ≠ 0 := by
      intro he
      subst L
      have hs : Tendsto (fun t => f (t - 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
          hl.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
      have hv := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl.const_mul b)).sub
        (hs.const_mul (γ / (β + γ)))
      obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and
        (hv.eventually_const_lt (show 0 < 1 - b * 0 - γ / (β + γ) * 0 by simp)))
      obtain ⟨t, ht, hlt⟩ := ((eventually_gt_atTop T).and
        (hl.eventually_lt_const (hcomp (hT T le_rfl).1).1)).exists
      apply hlt.not_ge
      refine (rise ht (hf.continuousOn.mono fun x hx => ?_) ?_).le
      · exact (show (-1 : ℝ) ≤ 0 by norm_num).trans (hT x hx.1).1.le
      · intro x hx
        obtain ⟨hx0, hxv⟩ := hT x hx.1
        exact ⟨_, hf.hasDerivWithinAt x hx0.le, mul_pos (mul_pos ha (hcomp hx0).1) hxv⟩
    have hs : Tendsto (fun u => f (τ⁻¹ * u)) atTop (𝓝 L) :=
      hl.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hτ))
    have he := (hf.isSolution hβ hγ hτ).delay_limit_eq hβ hγ hτ (hs.const_mul b)
      (mul_ne_zero hb.ne' hne)
    exact mul_left_cancel₀ hb.ne' (he.trans (mul_one b).symm)

end Domains.Biology.Epidemiology.LogisticDelayEpidemic
