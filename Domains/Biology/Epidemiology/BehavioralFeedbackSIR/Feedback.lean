/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Control
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The behavioral-feedback SIR model: a feedback policy under a capacity constraint

For the behavioral-feedback SIR model with control
`x' = -(1 - u) (b x / (1 + a y)) x y`, `y' = (1 - u) (b x / (1 + a y)) x y - γ y`
(M. Alutto, L. Cianfanelli, G. Como and F. Fagnani, *Behavioral-feedback SIR epidemic model:
analysis and control*, CDC 2025, Section 4: the policy (33)–(34) and Proposition 4), this file
studies the feedback policy that applies no control below a capacity `ȳ` and the control
`u = ρ(x, ȳ)` on `y = ȳ` while `x > x̄`, where `x̄ = susceptibleAtThreshold b a γ ybar`. Every
closed-loop solution stays below the capacity; it costs nothing from `D⁻_ȳ`, and from `D⁺_ȳ` it
holds `y = ȳ` until `x` reaches `x̄` and costs `(1 / (γ ȳ)) ∫_{x̄}^{h(x(0), y(0))} ρ(x, ȳ) dx`.

## Main definitions

* `IsControlledSolution`: a solution of the controlled model for a control `u : ℝ → ℝ`, with
  right derivatives at every `t ≥ 0`.
* `capacityFeedback`: the policy `μ(x, y) = ρ(x, ȳ)` if `y = ȳ` and `x > x̄`, and `0` otherwise.

## Main results

* `IsControlledSolution.safe`: from `D⁻_ȳ`, a closed-loop solution applies no control and stays
  in `D⁻_ȳ`.
* `IsControlledSolution.unsafe`: from `D⁺_ȳ`, a closed-loop solution stays below the capacity,
  holds `y = ȳ` until `x` reaches `x̄`, and costs `(1 / (γ ȳ)) ∫_{x̄}^{h} ρ(x, ȳ) dx`.
* `exists_isControlledSolution`: from every state of `D_ȳ` there is a closed-loop solution.
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

/-- **Solution of the controlled behavioral-feedback SIR model.** For a control `u : ℝ → ℝ`,
the curves `x` and `y` are continuous on `[0, ∞)`, `x t` lies in `[0, 1]` (the domain of `b`)
for every `t ≥ 0`, and at every `t ≥ 0` they have the right derivatives
`x' = -(1 - u) (b x / (1 + a y)) x y` and `y' = (1 - u) (b x / (1 + a y)) x y - γ y`. -/
def IsControlledSolution (b : ℝ → ℝ) (a γ : ℝ) (u x y : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ContinuousOn y (Ici 0) ∧ ∀ t, 0 ≤ t → x t ∈ Icc (0 : ℝ) 1 ∧
    HasDerivWithinAt x (-((1 - u t) * (b (x t) / (1 + a * y t)) * x t * y t)) (Ici t) t ∧
    HasDerivWithinAt y ((1 - u t) * (b (x t) / (1 + a * y t)) * x t * y t - γ * y t) (Ici t) t

/-- **Feedback policy under a capacity.** `μ(x, y) = ρ(x, ȳ)` if `y = ȳ` and `x̄ < x`, and
`μ(x, y) = 0` otherwise, where `ρ = rho b a γ` and `x̄ = susceptibleAtThreshold b a γ ybar`. -/
noncomputable def capacityFeedback (b : ℝ → ℝ) (a γ ybar x y : ℝ) : ℝ :=
  if y = ybar ∧ susceptibleAtThreshold b a γ ybar < x then rho b a γ x ybar else 0

variable {b : ℝ → ℝ} {a γ ybar : ℝ}

/-! ### Right derivatives -/

theorem monotoneOn_of_hasDerivWithinAt_Ici {f f' : ℝ → ℝ} {s t : ℝ}
    (hf : ContinuousOn f (Icc s t)) (hf' : ∀ r ∈ Ico s t, HasDerivWithinAt f (f' r) (Ici r) r)
    (hnn : ∀ r ∈ Ico s t, 0 ≤ f' r) : MonotoneOn f (Icc s t) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hsub : Icc r₁ r₂ ⊆ Icc s t := Icc_subset_Icc hr₁.1 hr₂.2
  have := image_le_of_deriv_right_le_deriv_boundary (f := fun r => -f r) (f' := fun r => -f' r)
    (B := fun _ => -f r₁) (B' := fun _ => 0) (hf.mono hsub).neg
    (fun r hr => (hf' r ⟨hr₁.1.trans hr.1, hr.2.trans_le hr₂.2⟩).neg) le_rfl
    continuousOn_const (fun r _ => hasDerivWithinAt_const r _ _)
    (fun r hr => neg_nonpos.2 (hnn r ⟨hr₁.1.trans hr.1, hr.2.trans_le hr₂.2⟩))
    ⟨hle, le_rfl⟩
  simpa using this

theorem antitoneOn_of_hasDerivWithinAt_Ici {f f' : ℝ → ℝ} {s t : ℝ}
    (hf : ContinuousOn f (Icc s t)) (hf' : ∀ r ∈ Ico s t, HasDerivWithinAt f (f' r) (Ici r) r)
    (hnp : ∀ r ∈ Ico s t, f' r ≤ 0) : AntitoneOn f (Icc s t) := by
  have := monotoneOn_of_hasDerivWithinAt_Ici (f := fun r => -f r) (f' := fun r => -f' r)
    hf.neg (fun r hr => (hf' r hr).neg) fun r hr => neg_nonneg.2 (hnp r hr)
  intro r₁ hr₁ r₂ hr₂ hle
  simpa using this hr₁ hr₂ hle

-- A continuous right derivative is a derivative.
theorem hasDerivWithinAt_Icc_of_Ici {f f' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) (hf' : ∀ r ∈ Ico s t, HasDerivWithinAt f (f' r) (Ici r) r)
    (hc : ContinuousOn f' (Icc s t)) : ∀ r ∈ Icc s t, HasDerivWithinAt f (f' r) (Icc s t) r := by
  set g : ℝ → ℝ := fun r => f' (max s (min t r)) with hg
  have hgc : Continuous g := hc.comp_continuous (by fun_prop)
    fun r => ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩
  have hgeq : ∀ r ∈ Icc s t, g r = f' r := fun r hr => by
    simp only [hg, min_eq_right hr.2, max_eq_right hr.1]
  have hfeq : ∀ r ∈ Icc s t, f r = f s + ∫ q in s..r, g q := fun r hr => by
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1 (hf.mono
      (Icc_subset_Icc le_rfl hr.2)) (fun q hq => ((hf' q ⟨hq.1.le, hq.2.trans_le hr.2⟩).mono
        Ioi_subset_Ici_self).congr_deriv (hgeq q ⟨hq.1.le, hq.2.le.trans hr.2⟩).symm)
      (hgc.intervalIntegrable _ _)
    linarith
  intro r hr
  have hd : HasDerivAt (fun r => f s + ∫ q in s..r, g q) (g r) r :=
    (hgc.integral_hasStrictDerivAt s r).hasDerivAt.const_add _
  rw [← hgeq r hr]
  exact hd.hasDerivWithinAt.congr (fun q hq => hfeq q hq) (hfeq r hr)

theorem hasDerivWithinAt_Ici_of_Ici {f f' : ℝ → ℝ} {s : ℝ} (hf : ContinuousOn f (Ici s))
    (hf' : ∀ r ∈ Ici s, HasDerivWithinAt f (f' r) (Ici r) r) (hc : ContinuousOn f' (Ici s)) :
    ∀ r ∈ Ici s, HasDerivWithinAt f (f' r) (Ici s) r := by
  intro r hr
  have hsr : s ≤ r + 1 := (mem_Ici.1 hr).trans (by linarith)
  have h := hasDerivWithinAt_Icc_of_Ici hsr (hf.mono Icc_subset_Ici_self)
    (fun q hq => hf' q hq.1) (hc.mono Icc_subset_Ici_self) r ⟨hr, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iio (r + 1), isOpen_Iio, by simp, fun q hq => ⟨hq.2, hq.1.le⟩⟩


theorem hasDerivWithinAt_shift {f : ℝ → ℝ} {f' t₀ s : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t₀) (t₀ + s)) :
    HasDerivWithinAt (fun s => f (t₀ + s)) f' (Ici 0) s := by
  have hh : HasDerivWithinAt (fun s => t₀ + s) 1 (Ici 0) s :=
    ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
  have := hf.comp s hh fun r hr => by simpa using (mem_Ici.1 hr)
  rw [mul_one] at this
  exact this

-- Gluing a curve on `[0, s₁]` to a curve started at `s₁`.
theorem hasDerivWithinAt_glue {f g F G : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hf : ∀ t ∈ Icc 0 s₁, HasDerivWithinAt f (F t) (Icc 0 s₁) t)
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (G t) (Ici 0) t)
    (h0 : f s₁ = g 0) (hF : F s₁ = G 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => if t ≤ s₁ then f t else g (t - s₁))
      (if t ≤ s₁ then F t else G (t - s₁)) (Ici 0) t := by
  set k : ℝ → ℝ := fun t => if t ≤ s₁ then f t else g (t - s₁) with hk
  -- The shifted curve has derivative `G (t - s₁)` within `[s₁, ∞)`.
  have hg' : ∀ t, s₁ ≤ t → HasDerivWithinAt (fun t => g (t - s₁)) (G (t - s₁)) (Ici s₁) t :=
    fun t hts => by
      have hh : HasDerivWithinAt (fun t => t - s₁) 1 (Ici s₁) t :=
        ((hasDerivAt_id t).sub_const s₁).hasDerivWithinAt
      have := (hg (t - s₁) (sub_nonneg.2 hts)).comp t hh fun r hr => by
        simpa using (mem_Ici.1 hr)
      rw [mul_one] at this
      exact this
  rcases lt_trichotomy t s₁ with hlt | heq | hgt
  · simp only [hlt.le, ite_true]
    have hmem : Icc 0 s₁ ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.2 ⟨Iio s₁, isOpen_Iio, hlt, fun r hr => ⟨hr.2, hr.1.le⟩⟩
    refine ((hf t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
      (by simp [hk, hlt.le])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r hr
    simp [hk, (mem_Iio.1 hr).le]
  · subst heq
    simp only [le_refl, ite_true]
    have hright : HasDerivWithinAt k (F t) (Ici t) t := by
      rw [hF]
      refine ((hg' t le_rfl).congr_of_mem (fun r hr => ?_) (mem_Ici.2 le_rfl)).congr_deriv
        (by simp)
      rcases eq_or_lt_of_le (mem_Ici.1 hr) with he | hlt
      · simp [hk, ← he, h0]
      · simp [hk, not_le.2 hlt]
    rcases eq_or_lt_of_le ht with h0' | hpos
    · subst h0'
      exact hright
    · have hleft : HasDerivWithinAt k (F t) (Iic t) t := by
        have hmem : Icc 0 t ∈ 𝓝[Iic t] t :=
          mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hpos, fun r hr => ⟨(mem_Ioi.1 hr.1).le, hr.2⟩⟩
        exact ((hf t ⟨ht, le_rfl⟩).mono_of_mem_nhdsWithin hmem).congr
          (fun r hr => by simp [hk, mem_Iic.1 hr]) (by simp [hk])
      have := hleft.union hright
      rw [Iic_union_Ici] at this
      exact this.hasDerivAt Filter.univ_mem |>.hasDerivWithinAt
  · simp only [not_le.2 hgt, ite_false]
    have hd := (hg' t hgt.le).hasDerivAt (Ici_mem_nhds hgt) |>.hasDerivWithinAt (s := Ici 0)
    refine hd.congr_of_eventuallyEq ?_ (by simp [hk, not_le.2 hgt])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with r hr
    simp [hk, not_le.2 (mem_Ioi.1 hr)]


/-! ### Uncontrolled stretches -/

theorem continuousOn_field {x y : ℝ → ℝ} {S : Set ℝ} (ha : 0 ≤ a) (hb : ContinuousOn b (Icc 0 1))
    (hxc : ContinuousOn x S) (hyc : ContinuousOn y S) (hxI : ∀ t ∈ S, x t ∈ Icc (0 : ℝ) 1)
    (hy : ∀ t ∈ S, 0 ≤ y t) :
    ContinuousOn (fun t => -(b (x t) / (1 + a * y t) * x t * y t)) S ∧
      ContinuousOn (fun t => b (x t) / (1 + a * y t) * x t * y t - γ * y t) S := by
  have hβ : ContinuousOn (fun t => b (x t) / (1 + a * y t)) S :=
    (hb.comp hxc hxI).div (continuousOn_const.add (continuousOn_const.mul hyc)) fun t ht => by
      have := hy t ht
      positivity
  exact ⟨((hβ.mul hxc).mul hyc).neg, ((hβ.mul hxc).mul hyc).sub (continuousOn_const.mul hyc)⟩

-- An uncontrolled stretch on `[0, s₁]` extends to a solution on `[0, ∞)`.
theorem exists_isSolution_extend (hγ : 0 < γ) (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) {x y : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hxc : ContinuousOn x (Icc 0 s₁)) (hyc : ContinuousOn y (Icc 0 s₁))
    (hx : ∀ t ∈ Ico 0 s₁,
      HasDerivWithinAt x (-(b (x t) / (1 + a * y t) * x t * y t)) (Ici t) t)
    (hy : ∀ t ∈ Ico 0 s₁,
      HasDerivWithinAt y (b (x t) / (1 + a * y t) * x t * y t - γ * y t) (Ici t) t)
    (hmem : ∀ t ∈ Icc 0 s₁, x t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ y t) (hsum : x s₁ + y s₁ ≤ 1) :
    ∃ X Y Z : ℝ → ℝ, IsSolution b a γ X Y Z ∧ (∀ t ∈ Icc 0 s₁, X t = x t ∧ Y t = y t) ∧
      ∀ t, Z t = 1 - X t - Y t := by
  have hb := continuousOn_rate hb_diff
  have hs₁mem := hmem s₁ ⟨hs₁, le_rfl⟩
  obtain ⟨X', Y', Z', hsol, hX0, hY0, -⟩ := exists_isSolution hγ ha hb_pos hb_diff hb_mono
    hs₁mem.1.1 hs₁mem.2 (by linarith : 0 ≤ 1 - x s₁ - y s₁) (by ring)
  obtain ⟨hFx, hFy⟩ := continuousOn_field (γ := γ) ha hb hxc hyc (fun t ht => (hmem t ht).1)
    fun t ht => (hmem t ht).2
  have hxd := hasDerivWithinAt_Icc_of_Ici hs₁ hxc hx hFx
  have hyd := hasDerivWithinAt_Icc_of_Ici hs₁ hyc hy hFy
  set X : ℝ → ℝ := fun t => if t ≤ s₁ then x t else X' (t - s₁) with hXdef
  set Y : ℝ → ℝ := fun t => if t ≤ s₁ then y t else Y' (t - s₁) with hYdef
  have hXd : ∀ t, 0 ≤ t → HasDerivWithinAt X (-(b (X t) / (1 + a * Y t) * X t * Y t))
      (Ici 0) t := fun t ht => by
    have := hasDerivWithinAt_glue hs₁ hxd (fun r hr => (hsol r hr).2.1) hX0.symm
      (by simp only [hX0, hY0]) ht
    refine this.congr_deriv ?_
    by_cases hts : t ≤ s₁ <;> simp [hXdef, hYdef, hts]
  have hYd : ∀ t, 0 ≤ t → HasDerivWithinAt Y
      (b (X t) / (1 + a * Y t) * X t * Y t - γ * Y t) (Ici 0) t := fun t ht => by
    have := hasDerivWithinAt_glue hs₁ hyd (fun r hr => (hsol r hr).2.2.1) hY0.symm
      (by simp only [hX0, hY0]) ht
    refine this.congr_deriv ?_
    by_cases hts : t ≤ s₁ <;> simp [hXdef, hYdef, hts]
  refine ⟨X, Y, fun t => 1 - X t - Y t, fun t ht => ⟨?_, hXd t ht, hYd t ht, ?_⟩,
    fun t ht => ⟨by simp [hXdef, ht.2], by simp [hYdef, ht.2]⟩, fun t => rfl⟩
  · by_cases hts : t ≤ s₁
    · simpa [hXdef, hts] using (hmem t ⟨ht, hts⟩).1
    · simpa [hXdef, hts] using (hsol (t - s₁) (by linarith [not_le.1 hts])).1
  · exact (((hXd t ht).const_sub 1).sub (hYd t ht)).congr_deriv (by ring)

namespace IsControlledSolution

variable {u x y : ℝ → ℝ}

-- A closed-loop stretch with no control on `[t₀, ∞)` is a solution of the uncontrolled model.
theorem isSolution_shift (h : IsControlledSolution b a γ u x y) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu : ∀ t, t₀ ≤ t → u t = 0)
    (hy : ∀ t, t₀ ≤ t → 0 ≤ y t) :
    IsSolution b a γ (fun s => x (t₀ + s)) (fun s => y (t₀ + s))
      (fun s => 1 - x (t₀ + s) - y (t₀ + s)) := by
  obtain ⟨hxc, hyc, hd⟩ := h
  have hsub : Ici t₀ ⊆ Ici 0 := Ici_subset_Ici.2 ht₀
  obtain ⟨hFx, hFy⟩ := continuousOn_field (γ := γ) ha hb (hxc.mono hsub) (hyc.mono hsub)
    (fun t ht => (hd t (ht₀.trans ht)).1) fun t ht => hy t ht
  have hxd := hasDerivWithinAt_Ici_of_Ici (hxc.mono hsub) (fun t ht =>
    ((hd t (ht₀.trans ht)).2.1).congr_deriv (by simp [hu t ht])) hFx
  have hyd := hasDerivWithinAt_Ici_of_Ici (hyc.mono hsub) (fun t ht =>
    ((hd t (ht₀.trans ht)).2.2).congr_deriv (by simp [hu t ht])) hFy
  intro s hs
  have hts : t₀ ≤ t₀ + s := le_add_of_nonneg_right hs
  refine ⟨(hd _ (ht₀.trans hts)).1, hasDerivWithinAt_shift (hxd _ hts),
    hasDerivWithinAt_shift (hyd _ hts), ?_⟩
  have := hasDerivWithinAt_shift (((hxd _ hts).const_sub 1).sub (hyd _ hts))
  exact this.congr_deriv (by ring)

end IsControlledSolution

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
