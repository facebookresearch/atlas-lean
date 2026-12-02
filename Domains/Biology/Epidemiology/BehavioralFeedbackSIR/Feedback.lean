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
`x' = -(1 - u) (b(x) / (1 + a y)) x y`, `y' = (1 - u) (b(x) / (1 + a y)) x y - γ y`
(M. Alutto, L. Cianfanelli, G. Como, F. Fagnani and F. Parise, *Behavioral-feedback SIR epidemic
model: analysis and control*, CDC 2025, Section 4: the policy (33)–(34) and Proposition 4), this
file studies the feedback policy that applies no control below a capacity `ȳ` and the control
`u = ρ(x, ȳ)` on `y = ȳ` while `x > x̄`, where `x̄ = susceptibleAtThreshold b a γ ybar`. Every
closed-loop solution stays below the capacity; it costs nothing from `D⁻_ȳ`, and from `D⁺_ȳ` it
holds `y = ȳ` until `x` reaches `x̄` and costs `(1 / (γ ȳ)) ∫_{x̄}^{h(x(0), y(0))} ρ(x, ȳ) dx`.

## Main definitions

* `IsControlledSolution`: a solution of the controlled model for a control `u : ℝ → ℝ`, with
  right derivatives at every `t ≥ 0`.
* `capacityFeedback`: the policy `μ(x, y) = ρ(x, ȳ)` if `y = ȳ` and `x > x̄`, and `0` otherwise.

## Main results

* `IsControlledSolution.of_mem_safeRegion`: from `D⁻_ȳ`, a closed-loop solution applies no
  control and stays in `D⁻_ȳ`.
* `IsControlledSolution.of_mem_unsafeRegion`: from `D⁺_ȳ`, a closed-loop solution stays below
  the capacity and holds `y = ȳ` until `x` reaches `x̄`.
* `IsControlledSolution.integral_of_mem_unsafeRegion`: from `D⁺_ȳ`, its cost is
  `(1 / (γ ȳ)) ∫_{x̄}^{h(x(0), y(0))} ρ(x, ȳ) dx`.
* `exists_isControlledSolution`: from every state of `D_ȳ` there is a closed-loop solution.
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

/-- **Solution of the controlled behavioral-feedback SIR model.** For a control `u : ℝ → ℝ`,
the curves `x` and `y` are continuous on `[0, ∞)`, `x t` lies in `[0, 1]` (the domain of `b`)
for every `t ≥ 0`, and at every `t ≥ 0` they have the right derivatives
`x' = -(1 - u) (b(x) / (1 + a y)) x y` and `y' = (1 - u) (b(x) / (1 + a y)) x y - γ y`. -/
def IsControlledSolution (b : ℝ → ℝ) (a γ : ℝ) (u x y : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ContinuousOn y (Ici 0) ∧ ∀ t, 0 ≤ t → x t ∈ Icc (0 : ℝ) 1 ∧
    HasDerivWithinAt x (-((1 - u t) * (b (x t) / (1 + a * y t)) * x t * y t)) (Ici t) t ∧
    HasDerivWithinAt y ((1 - u t) * (b (x t) / (1 + a * y t)) * x t * y t - γ * y t) (Ici t) t

/-- **Capacity feedback policy of the behavioral-feedback SIR model.** For a capacity `ȳ` (the
argument `ybar`), `μ(x, y) = ρ(x, ȳ)` if `y = ȳ` and `x̄ < x`, and `μ(x, y) = 0` otherwise,
where `ρ = rho b a γ` and `x̄ = susceptibleAtThreshold b a γ ybar`. -/
noncomputable def capacityFeedback (b : ℝ → ℝ) (a γ ybar x y : ℝ) : ℝ :=
  if y = ybar ∧ susceptibleAtThreshold b a γ ybar < x then rho b a γ x ybar else 0

variable {b : ℝ → ℝ} {a γ ybar : ℝ}

/-! ### Right derivatives -/

private theorem monotoneOn_of_hasDerivWithinAt_Ici {f f' : ℝ → ℝ} {s t : ℝ}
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

private theorem antitoneOn_of_hasDerivWithinAt_Ici {f f' : ℝ → ℝ} {s t : ℝ}
    (hf : ContinuousOn f (Icc s t)) (hf' : ∀ r ∈ Ico s t, HasDerivWithinAt f (f' r) (Ici r) r)
    (hnp : ∀ r ∈ Ico s t, f' r ≤ 0) : AntitoneOn f (Icc s t) := by
  have := monotoneOn_of_hasDerivWithinAt_Ici (f := fun r => -f r) (f' := fun r => -f' r)
    hf.neg (fun r hr => (hf' r hr).neg) fun r hr => neg_nonneg.2 (hnp r hr)
  intro r₁ hr₁ r₂ hr₂ hle
  simpa using this hr₁ hr₂ hle

-- A continuous right derivative is a derivative.
private theorem hasDerivWithinAt_Icc_of_Ici {f f' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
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

private theorem hasDerivWithinAt_Ici_of_Ici {f f' : ℝ → ℝ} {s : ℝ} (hf : ContinuousOn f (Ici s))
    (hf' : ∀ r ∈ Ici s, HasDerivWithinAt f (f' r) (Ici r) r) (hc : ContinuousOn f' (Ici s)) :
    ∀ r ∈ Ici s, HasDerivWithinAt f (f' r) (Ici s) r := by
  intro r hr
  have hsr : s ≤ r + 1 := (mem_Ici.1 hr).trans (by linarith)
  have h := hasDerivWithinAt_Icc_of_Ici hsr (hf.mono Icc_subset_Ici_self)
    (fun q hq => hf' q hq.1) (hc.mono Icc_subset_Ici_self) r ⟨hr, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iio (r + 1), isOpen_Iio, by simp, fun q hq => ⟨hq.2, hq.1.le⟩⟩


-- A curve with right derivative `u' = k u` on `[t₀, T)`, `k` continuous, is `u(t₀) e^{∫ k}`.
private theorem eq_mul_exp_integral_of_right {u k : ℝ → ℝ} {t₀ T : ℝ}
    (hk : ContinuousOn k (Icc t₀ T)) (huc : ContinuousOn u (Icc t₀ T))
    (hu : ∀ t ∈ Ico t₀ T, HasDerivWithinAt u (k t * u t) (Ici t) t) :
    ∀ t ∈ Icc t₀ T, u t = u t₀ * exp (∫ s in t₀..t, k s) := by
  intro t ht
  have hT : t₀ ≤ T := ht.1.trans ht.2
  set k' : ℝ → ℝ := fun s => k (max t₀ (min T s)) with hk'
  have hk'c : Continuous k' := hk.comp_continuous (by fun_prop)
    fun s => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hk'eq : ∀ s ∈ Icc t₀ T, k' s = k s := fun s hs => by
    simp only [hk', min_eq_right hs.2, max_eq_right hs.1]
  set G : ℝ → ℝ := fun t => ∫ s in t₀..t, k' s with hG
  have hGd : ∀ s, HasDerivAt G (k' s) s := fun s =>
    (hk'c.integral_hasStrictDerivAt t₀ s).hasDerivAt
  have hFd : ∀ s ∈ Ico t₀ T,
      HasDerivWithinAt (fun s => u s * exp (-G s)) 0 (Ici s) s := fun s hs => by
    have h1 := (hu s hs).mul ((hGd s).neg.exp.hasDerivWithinAt (s := Ici s))
    convert h1 using 1
    rw [hk'eq s (Ico_subset_Icc_self hs)]
    ring
  have hcont : ContinuousOn (fun s => u s * exp (-G s)) (Icc t₀ T) := fun s hs =>
    (huc s hs).mul ((hGd s).neg.exp.continuousAt.continuousWithinAt)
  have hconst := constant_of_has_deriv_right_zero hcont hFd t ht
  have hG0 : G t₀ = 0 := intervalIntegral.integral_same
  have hGt : G t = ∫ s in t₀..t, k s := intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le ht.1] at hs
    exact hk'eq s ⟨hs.1, hs.2.trans ht.2⟩
  simp only [hG0, neg_zero, exp_zero, mul_one] at hconst
  rw [← hGt, ← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

private theorem hasDerivWithinAt_shift {f : ℝ → ℝ} {f' t₀ s : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t₀) (t₀ + s)) :
    HasDerivWithinAt (fun s => f (t₀ + s)) f' (Ici 0) s := by
  have hh : HasDerivWithinAt (fun s => t₀ + s) 1 (Ici 0) s :=
    ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
  have := hf.comp s hh fun r hr => by simpa using (mem_Ici.1 hr)
  rw [mul_one] at this
  exact this

-- Gluing a curve on `[0, s₁]` to a curve started at `s₁`.
private theorem hasDerivWithinAt_glue {f g F G : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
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


-- Gluing right derivatives at `s₁`.
private theorem hasDerivWithinAt_Ici_glue {f g F G : ℝ → ℝ} {s₁ t : ℝ}
    (hf : ∀ t ∈ Ico 0 s₁, HasDerivWithinAt f (F t) (Ici t) t)
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (G t) (Ici t) t) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => if t < s₁ then f t else g (t - s₁))
      (if t < s₁ then F t else G (t - s₁)) (Ici t) t := by
  by_cases hts : t < s₁
  · simp only [hts, ite_true]
    refine (hf t ⟨ht, hts⟩).congr_of_eventuallyEq ?_ (by simp [hts])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)] with r hr
    simp [mem_Iio.1 hr]
  · simp only [hts, ite_false]
    push Not at hts
    have hh : HasDerivWithinAt (fun t => t - s₁) 1 (Ici t) t :=
      ((hasDerivAt_id t).sub_const s₁).hasDerivWithinAt
    have hc := (hg (t - s₁) (sub_nonneg.2 hts)).comp t hh fun r hr => by
      simpa using (mem_Ici.1 hr)
    rw [mul_one] at hc
    refine hc.congr_of_mem (fun r hr => ?_) (mem_Ici.2 le_rfl)
    simp [not_lt.2 (hts.trans (mem_Ici.1 hr))]

private theorem continuousOn_Ici_glue {f g : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hf : ContinuousOn f (Icc 0 s₁)) (hg : ContinuousOn g (Ici 0)) (h0 : f s₁ = g 0) :
    ContinuousOn (fun t => if t < s₁ then f t else g (t - s₁)) (Ici 0) := by
  have h1 : ContinuousOn (fun t => if t < s₁ then f t else g (t - s₁)) (Icc 0 s₁) :=
    hf.congr fun t ht => by
      rcases eq_or_lt_of_le ht.2 with he | hlt
      · simp [he, h0]
      · simp [hlt]
  have h2 : ContinuousOn (fun t => if t < s₁ then f t else g (t - s₁)) (Ici s₁) := by
    have : ContinuousOn (fun t => g (t - s₁)) (Ici s₁) :=
      hg.comp (continuous_sub_right s₁).continuousOn fun t ht => by
        simpa using (mem_Ici.1 ht)
    exact this.congr fun t ht => by simp [not_lt.2 (mem_Ici.1 ht)]
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  rwa [Icc_union_Ici_eq_Ici hs₁] at this

/-! ### Uncontrolled stretches -/

private theorem continuousOn_field {x y : ℝ → ℝ} {S : Set ℝ} (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1))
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
theorem exists_isSolution_extend (ha : 0 ≤ a) (hγ : 0 < γ)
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
  obtain ⟨X', Y', Z', hsol, hX0, hY0, -⟩ := exists_isSolution ha hγ hb_pos hb_diff hb_mono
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

section Feedback

variable (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
  (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
  (hybar : ybar ∈ Ioo (0 : ℝ) 1) (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar)
include ha hγ hb_pos hb_diff hb_mono hybar hR

theorem capacityFeedback_mem {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ capacityFeedback b a γ ybar x y ∧ capacityFeedback b a γ ybar x y < 1 := by
  obtain ⟨-, -, ⟨hxbarpos, hxbarlt⟩, hxbar, -⟩ :=
    threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  simp only [capacityFeedback]
  split_ifs with hc
  · have hxbarI : susceptibleAtThreshold b a γ ybar ∈ Icc (0 : ℝ) 1 :=
      ⟨hxbarpos.le, by linarith [hybar.1]⟩
    have hf := strictMonoOn_mul_rate hb_pos hb_mono hxbarI hx hc.2
    simp only at hf
    rw [hxbar] at hf
    have hG : 0 < γ * (1 + a * ybar) := by have := hybar.1; positivity
    have hxb : 0 < x * b x := hG.trans hf
    rw [rho_eq]
    constructor
    · rw [sub_nonneg, div_le_one hxb]
      exact hf.le
    · have : 0 < γ * (1 + a * ybar) / (x * b x) := div_pos hG hxb
      linarith
  · exact ⟨le_rfl, one_pos⟩

end Feedback

theorem one_sub_rho_mul {x : ℝ} (hx : 0 < x * b x) (hG : 0 < 1 + a * ybar) :
    (1 - rho b a γ x ybar) * (b x / (1 + a * ybar)) * x * ybar = γ * ybar := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hx.ne'
  have hbx : b x ≠ 0 := right_ne_zero_of_mul hx.ne'
  rw [rho_eq]
  field_simp
  ring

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


theorem continuousOn_x (h : IsControlledSolution b a γ u x y) : ContinuousOn x (Ici 0) := h.1

theorem continuousOn_y (h : IsControlledSolution b a γ u x y) : ContinuousOn y (Ici 0) := h.2.1

theorem mem_Icc (h : IsControlledSolution b a γ u x y) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Icc (0 : ℝ) 1 := (h.2.2 t ht).1

theorem hasDerivWithinAt_x (h : IsControlledSolution b a γ u x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (-((1 - u t) * (b (x t) / (1 + a * y t)) * x t * y t)) (Ici t) t :=
  (h.2.2 t ht).2.1

theorem hasDerivWithinAt_y (h : IsControlledSolution b a γ u x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt y ((1 - u t) * (b (x t) / (1 + a * y t)) * x t * y t - γ * y t) (Ici t) t :=
  (h.2.2 t ht).2.2

-- Under the capacity feedback, the infected fraction stays nonnegative.
theorem y_nonneg (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y)
    (hybar : 0 < ybar) (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    0 ≤ y t₁ := by
  by_contra hneg
  push Not at hneg
  set S : Set ℝ := Icc 0 t₁ ∩ y ⁻¹' Ici 0 with hS
  have hSc : IsClosed S :=
    (h.continuousOn_y.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁⟩, hy0⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
  set s₀ := sSup S with hs₀def
  have hs₀ : s₀ ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSbdd
  have hs₀t₁ : s₀ < t₁ := lt_of_le_of_ne hs₀.1.2 fun he => not_le.2 hneg (he ▸ hs₀.2)
  have hlt : ∀ s ∈ Ioc s₀ t₁, y s < 0 := fun s hs => by
    by_contra hc
    push Not at hc
    exact not_le.2 hs.1 (le_csSup hSbdd ⟨⟨hs₀.1.1.trans hs.1.le, hs.2⟩, hc⟩)
  have hcont₀ : ContinuousWithinAt y (Ici s₀) s₀ :=
    (h.continuousOn_y s₀ hs₀.1.1).mono (Ici_subset_Ici.2 hs₀.1.1)
  have hys₀ : y s₀ = 0 := by
    refine le_antisymm ?_ hs₀.2
    have htend : Tendsto y (𝓝[>] s₀) (𝓝 (y s₀)) :=
      hcont₀.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact le_of_tendsto htend (Filter.mem_of_superset (Ioc_mem_nhdsGT hs₀t₁)
      fun s hs => (hlt s hs).le)
  -- Near `s₀`, `y` is far from `ȳ` (so there is no control) and `1 + a y > 0`.
  have hev : ∀ᶠ s in 𝓝[≥] s₀, 0 < 1 + a * y s ∧ y s < ybar := by
    have h1 : Tendsto (fun s => 1 + a * y s) (𝓝[≥] s₀) (𝓝 (1 + a * y s₀)) :=
      tendsto_const_nhds.add (hcont₀.tendsto.const_mul a)
    rw [hys₀, mul_zero, add_zero] at h1
    have h2 : Tendsto y (𝓝[≥] s₀) (𝓝 0) := hys₀ ▸ hcont₀.tendsto
    exact (h1.eventually (lt_mem_nhds one_pos)).and (h2.eventually (gt_mem_nhds hybar))
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  set T := min v t₁ with hTdef
  have hs₀T : s₀ < T := lt_min hv hs₀t₁
  have hsubI : Icc s₀ T ⊆ Ici 0 := fun s hs => hs₀.1.1.trans hs.1
  have hk : ContinuousOn (fun s => b (x s) / (1 + a * y s) * x s - γ) (Icc s₀ T) := by
    refine (((hb.comp (h.continuousOn_x.mono hsubI) fun s hs => h.mem_Icc (hsubI hs)).div
      (continuousOn_const.add (continuousOn_const.mul (h.continuousOn_y.mono hsubI)))
      fun s hs => ?_).mul (h.continuousOn_x.mono hsubI)).sub continuousOn_const
    exact (hsub ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).1.ne'
  have hexp := eq_mul_exp_integral_of_right hk (h.continuousOn_y.mono hsubI) (fun s hs => by
    have hu : capacityFeedback b a γ ybar (x s) (y s) = 0 := by
      simp only [capacityFeedback]
      refine ite_eq_right_iff.2 fun hc => absurd hc.1 ?_
      exact (hsub ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩).2.ne
    exact (h.hasDerivWithinAt_y (hsubI (Ico_subset_Icc_self hs))).congr_deriv
      (by rw [hu]; ring)) T ⟨hs₀T.le, le_rfl⟩
  rw [hys₀, zero_mul] at hexp
  exact (hlt T ⟨hs₀T, min_le_right _ _⟩).ne hexp


section ClosedLoop

variable (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
  (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
  (hybar : ybar ∈ Ioo (0 : ℝ) 1) (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar)
include ha hγ hb_pos hb_diff hb_mono hybar hR

theorem antitoneOn_x (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y) (hy0 : 0 ≤ y 0) :
    AntitoneOn x (Ici 0) := by
  have hb := continuousOn_rate hb_diff
  intro r₁ hr₁ r₂ hr₂ hle
  refine antitoneOn_of_hasDerivWithinAt_Ici (h.continuousOn_x.mono
    (Icc_subset_Ici_iff hle |>.2 hr₁)) (fun r hr => h.hasDerivWithinAt_x
      (hr₁.trans hr.1)) (fun r hr => ?_) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hr0 : 0 ≤ r := (mem_Ici.1 hr₁).trans hr.1
  have hμ := capacityFeedback_mem ha hγ hb_pos hb_diff hb_mono hybar hR (y := y r)
    (h.mem_Icc hr0)
  have hxr := (h.mem_Icc hr0).1
  have hyr := h.y_nonneg hybar.1 hb hy0 hr0
  have hbr := hb_pos _ (h.mem_Icc hr0)
  rw [neg_nonpos]
  have : 0 ≤ 1 - capacityFeedback b a γ ybar (x r) (y r) := by linarith [hμ.2]
  positivity

omit ha hb_pos hb_mono hR in
theorem antitoneOn_x_add_y (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y) (hy0 : 0 ≤ y 0) :
    AntitoneOn (fun t => x t + y t) (Ici 0) := by
  have hb := continuousOn_rate hb_diff
  intro r₁ hr₁ r₂ hr₂ hle
  refine antitoneOn_of_hasDerivWithinAt_Ici (f' := fun r => -(γ * y r))
    ((h.continuousOn_x.add h.continuousOn_y).mono (Icc_subset_Ici_iff hle |>.2 hr₁))
    (fun r hr => ((h.hasDerivWithinAt_x (hr₁.trans hr.1)).add
      (h.hasDerivWithinAt_y (hr₁.trans hr.1))).congr_deriv (by ring)) (fun r hr => ?_)
    ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hyr := h.y_nonneg hybar.1 hb hy0 ((mem_Ici.1 hr₁).trans hr.1)
  rw [neg_nonpos]
  exact mul_nonneg hγ.le hyr


-- The right derivative of `y` on `y = ȳ`, `x > x̄` vanishes.
theorem hasDerivWithinAt_y_of_eq (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y) {t : ℝ} (ht : 0 ≤ t)
    (hy : y t = ybar) (hx : susceptibleAtThreshold b a γ ybar < x t) :
    HasDerivWithinAt y 0 (Ici t) t := by
  obtain ⟨-, -, ⟨hxbarpos, -⟩, -, -⟩ := threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  have hxt := hxbarpos.trans hx
  have hxb : 0 < x t * b (x t) := mul_pos hxt (hb_pos _ (h.mem_Icc ht))
  have hG : 0 < 1 + a * ybar := by have := hybar.1; positivity
  have hμ : capacityFeedback b a γ ybar (x t) (y t) = rho b a γ (x t) ybar := by
    simp only [capacityFeedback, hy, true_and, hx, ite_true]
  refine (h.hasDerivWithinAt_y ht).congr_deriv ?_
  rw [hμ, hy, one_sub_rho_mul hxb hG, sub_self]

-- Off `y = ȳ` the policy applies no control.
omit ha hγ hb_pos hb_diff hb_mono hybar hR in
theorem capacityFeedback_of_ne {x y : ℝ} (hy : y ≠ ybar) : capacityFeedback b a γ ybar x y = 0 := by
  simp only [capacityFeedback]
  exact ite_eq_right_iff.2 fun hc => absurd hc.1 hy

omit ha hγ hb_pos hb_diff hb_mono hybar hR in
theorem capacityFeedback_of_le {x y : ℝ} (hx : x ≤ susceptibleAtThreshold b a γ ybar) :
    capacityFeedback b a γ ybar x y = 0 := by
  simp only [capacityFeedback]
  exact ite_eq_right_iff.2 fun hc => absurd hx (not_le.2 hc.2)

-- Once on `y = ȳ` with `x > x̄`, a closed-loop solution stays on `y = ȳ` for a while.
theorem exists_eqOn_ybar (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hy : y t₁ = ybar) (hx : susceptibleAtThreshold b a γ ybar < x t₁) :
    ∃ δ > 0, ∀ t ∈ Icc t₁ (t₁ + δ), y t = ybar := by
  have hb := continuousOn_rate hb_diff
  obtain ⟨-, -, ⟨hxbarpos, hxbarlt⟩, hxbar, -⟩ :=
    threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  set xbar := susceptibleAtThreshold b a γ ybar
  have hG : 0 < γ * (1 + a * ybar) := by have := hybar.1; positivity
  -- The reproduction number along the solution exceeds `1` at `t₁`.
  set r : ℝ → ℝ := fun t => reproductionNumber b a γ (x t) (y t) with hrdef
  have hr₁ : 1 < r t₁ := by
    have hxbarI : xbar ∈ Icc (0 : ℝ) 1 := ⟨hxbarpos.le, by linarith [hybar.1]⟩
    have hf := strictMonoOn_mul_rate hb_pos hb_mono hxbarI (h.mem_Icc ht₁) hx
    simp only at hf
    simp only [hrdef, reproductionNumber, hy]
    rw [one_lt_div hG, ← hxbar]
    exact hf
  set ε := (r t₁ - 1) / 2 with hεdef
  have hε : 0 < ε := by linarith
  have hrc : ContinuousWithinAt r (Ici t₁) t₁ := by
    have hsub : Ici t₁ ⊆ Ici 0 := Ici_subset_Ici.2 ht₁
    have hxc := (h.continuousOn_x t₁ ht₁).mono hsub
    have hyc := (h.continuousOn_y t₁ ht₁).mono hsub
    have hbc : ContinuousWithinAt (fun t => b (x t)) (Ici t₁) t₁ :=
      ((hb (x t₁) (h.mem_Icc ht₁)).comp hxc fun t ht => h.mem_Icc (ht₁.trans ht))
    refine (hxc.mul hbc).div (continuousWithinAt_const.mul (continuousWithinAt_const.add
      (continuousWithinAt_const.mul hyc))) ?_
    rw [hy]
    exact hG.ne'
  have hev : ∀ᶠ t in 𝓝[≥] t₁, xbar < x t ∧ 1 + ε < r t ∧ ybar / 2 < y t := by
    have h1 : ∀ᶠ t in 𝓝[≥] t₁, xbar < x t :=
      (((h.continuousOn_x t₁ ht₁).mono (Ici_subset_Ici.2 ht₁)).tendsto).eventually
        (lt_mem_nhds hx)
    have h2 : ∀ᶠ t in 𝓝[≥] t₁, 1 + ε < r t :=
      hrc.tendsto.eventually (lt_mem_nhds (by linarith))
    have h3 : ∀ᶠ t in 𝓝[≥] t₁, ybar / 2 < y t :=
      (((h.continuousOn_y t₁ ht₁).mono (Ici_subset_Ici.2 ht₁)).tendsto).eventually
        (lt_mem_nhds (by rw [hy]; linarith [hybar.1]))
    exact h1.and (h2.and h3)
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  refine ⟨v - t₁, sub_pos.2 hv, ?_⟩
  rw [add_sub_cancel]
  have hW : ∀ t ∈ Icc t₁ v, 0 ≤ t := fun t ht => ht₁.trans ht.1
  set c := ε * γ * (ybar / 2) with hcdef
  have hc : 0 < c := by have := hybar.1; positivity
  -- On the window, the right derivative `F` of `y` is `0` on `y = ȳ` and exceeds `c` elsewhere.
  set F : ℝ → ℝ := fun t => (1 - capacityFeedback b a γ ybar (x t) (y t)) *
    (b (x t) / (1 + a * y t)) * x t * y t - γ * y t with hFdef
  have hFd : ∀ t ∈ Icc t₁ v, HasDerivWithinAt y (F t) (Ici t) t := fun t ht =>
    h.hasDerivWithinAt_y (hW t ht)
  have hF : ∀ t ∈ Icc t₁ v, (y t = ybar → F t = 0) ∧ (y t ≠ ybar → c < F t) := fun t ht => by
    obtain ⟨hxt, hrt, hyt⟩ := hsub ht
    refine ⟨fun hyt' => ?_, fun hyt' => ?_⟩
    · have hxb : 0 < x t * b (x t) := mul_pos (hxbarpos.trans hxt) (hb_pos _ (h.mem_Icc (hW t ht)))
      have hG1 : 0 < 1 + a * ybar := by have := hybar.1; positivity
      have hμ : capacityFeedback b a γ ybar (x t) (y t) = rho b a γ (x t) ybar := by
        simp only [capacityFeedback, hyt', true_and]
        exact ite_eq_left_iff.2 fun hc => absurd hxt hc
      simp only [hFdef]
      rw [hμ, hyt', one_sub_rho_mul hxb hG1, sub_self]
    · simp only [hFdef]
      rw [capacityFeedback_of_ne hyt', sub_zero, one_mul]
      have hG' := mul_pos hγ (show 0 < 1 + a * y t by have := hW t ht; nlinarith [hybar.1])
      have heq : b (x t) / (1 + a * y t) * x t * y t - γ * y t = (r t - 1) * γ * y t := by
        simp only [hrdef, reproductionNumber]
        field_simp
      rw [heq]
      have h1 : ε < r t - 1 := by linarith
      have h3 : 0 < ybar / 2 := by linarith [hybar.1]
      calc c = ε * γ * (ybar / 2) := rfl
        _ < (r t - 1) * γ * (ybar / 2) := by gcongr
        _ < (r t - 1) * γ * y t := mul_lt_mul_of_pos_left hyt (mul_pos (by linarith) hγ)
  have hFnn : ∀ t ∈ Icc t₁ v, 0 ≤ F t := fun t ht => by
    by_cases hyt : y t = ybar
    · exact ((hF t ht).1 hyt).ge
    · exact hc.le.trans ((hF t ht).2 hyt).le
  have hyc : ContinuousOn y (Icc t₁ v) := h.continuousOn_y.mono fun t ht => hW t ht
  have hmono : MonotoneOn y (Icc t₁ v) := monotoneOn_of_hasDerivWithinAt_Ici hyc
    (fun t ht => hFd t (Ico_subset_Icc_self ht)) fun t ht => hFnn t (Ico_subset_Icc_self ht)
  have hge : ∀ t ∈ Icc t₁ v, ybar ≤ y t := fun t ht =>
    hy ▸ hmono (left_mem_Icc.2 hv.le) ht ht.1
  intro t₂ ht₂
  by_contra hne
  have hgt₂ : ybar < y t₂ := lt_of_le_of_ne (hge t₂ ht₂) (Ne.symm hne)
  -- The last time before `t₂` on `y = ȳ`.
  set A : Set ℝ := Icc t₁ t₂ ∩ y ⁻¹' Iic ybar with hA
  have hAc : IsClosed A := (hyc.mono (Icc_subset_Icc le_rfl ht₂.2)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic
  have ht₁A : t₁ ∈ A := ⟨left_mem_Icc.2 ht₂.1, hy.le⟩
  have hAbdd : BddAbove A := ⟨t₂, fun t ht => ht.1.2⟩
  set rr := sSup A with hrrdef
  have hrr : rr ∈ A := hAc.csSup_mem ⟨t₁, ht₁A⟩ hAbdd
  have hrrW : rr ∈ Icc t₁ v := ⟨hrr.1.1, hrr.1.2.trans ht₂.2⟩
  have hyrr : y rr = ybar := le_antisymm hrr.2 (hge rr hrrW)
  have hrrt₂ : rr < t₂ := lt_of_le_of_ne hrr.1.2 fun he => by
    rw [he] at hyrr
    exact hne hyrr
  have habove : ∀ t ∈ Ioc rr t₂, ybar < y t := fun t ht => by
    by_contra hc'
    push Not at hc'
    exact not_le.2 ht.1 (le_csSup hAbdd ⟨⟨hrr.1.1.trans ht.1.le, ht.2⟩, hc'⟩)
  -- Above `ȳ`, `y` grows at rate at least `c`.
  have hbound : ∀ t ∈ Ioc rr t₂, c * (t - rr) ≤ y t - ybar := fun t ht => by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < y t - ybar := sub_pos.2 (habove t ht)
    set η := (c * (t - rr) - (y t - ybar)) / (2 * c) with hηdef
    have hη : 0 < η := div_pos (by linarith) (by linarith)
    have hηlt : η < t - rr := by
      rw [hηdef, div_lt_iff₀ (by linarith)]
      nlinarith
    have hsubW : Icc (rr + η) t ⊆ Icc t₁ v := fun q hq =>
      ⟨hrr.1.1.trans (by linarith [hq.1]), hq.2.trans (ht.2.trans ht₂.2)⟩
    have hmono' : MonotoneOn (fun q => y q - c * q) (Icc (rr + η) t) := by
      refine monotoneOn_of_hasDerivWithinAt_Ici ((hyc.mono hsubW).sub (by fun_prop))
        (fun q hq => (hFd q (hsubW (Ico_subset_Icc_self hq))).sub
          ((hasDerivAt_id' q).const_mul c).hasDerivWithinAt) fun q hq => ?_
      have hq' : q ∈ Ioc rr t₂ := ⟨by linarith [hq.1], hq.2.le.trans ht.2⟩
      have := (hF q (hsubW (Ico_subset_Icc_self hq))).2 (habove q hq').ne'
      linarith
    have h1 := hmono' (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith)
    have h2 : ybar ≤ y (rr + η) := hge _ (hsubW (left_mem_Icc.2 (by linarith)))
    simp only at h1
    have : c * (t - rr) - c * η ≤ y t - ybar := by nlinarith
    have hcη : c * η = (c * (t - rr) - (y t - ybar)) / 2 := by
      rw [hηdef]
      field_simp
    linarith
  -- This contradicts the vanishing right derivative at `rr`.
  have hd0 : HasDerivWithinAt y 0 (Ici rr) rr := by
    have := hFd rr hrrW
    rwa [(hF rr hrrW).1 hyrr] at this
  have htend := hasDerivWithinAt_iff_tendsto_slope.1 (hd0.mono Ioi_subset_Ici_self)
  rw [sdiff_singleton_eq_self (fun h' => lt_irrefl rr h')] at htend
  have hev' : ∀ᶠ t in 𝓝[>] rr, c ≤ slope y rr t :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT hrrt₂) fun t ht => by
      change c ≤ slope y rr t
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 ht.1), hyrr]
      exact hbound t ht
  have := ge_of_tendsto htend hev'
  linarith



-- The state of a closed-loop solution stays in the simplex.
omit ha hb_pos hb_mono hR in
theorem mem_simplex (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y) (hy0 : 0 ≤ y 0)
    (hsum : x 0 + y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t ∧ 0 ≤ y t ∧ x t + y t ≤ 1 :=
  ⟨(h.mem_Icc ht).1, h.y_nonneg hybar.1 (continuousOn_rate hb_diff) hy0 ht,
    ((h.antitoneOn_x_add_y hγ hb_diff hybar hy0) (mem_Ici.2 le_rfl) ht ht).trans hsum⟩

-- Where the policy applies no control, a closed-loop solution solves the uncontrolled model.
omit ha hγ hb_pos hb_diff hb_mono hybar hR in
theorem hasDerivWithinAt_of_eq_zero (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y) {t : ℝ} (ht : 0 ≤ t)
    (hu : capacityFeedback b a γ ybar (x t) (y t) = 0) :
    HasDerivWithinAt x (-(b (x t) / (1 + a * y t) * x t * y t)) (Ici t) t ∧
      HasDerivWithinAt y (b (x t) / (1 + a * y t) * x t * y t - γ * y t) (Ici t) t :=
  ⟨(h.hasDerivWithinAt_x ht).congr_deriv (by rw [hu]; ring),
    (h.hasDerivWithinAt_y ht).congr_deriv (by rw [hu]; ring)⟩

-- A closed-loop stretch on `[0, s₁]` with no control on `[0, s₁)` is the start of a solution
-- of the uncontrolled model.
omit hR in
theorem exists_isSolution_eqOn (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y) (hy0 : 0 ≤ y 0)
    (hsum : x 0 + y 0 ≤ 1) {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hu : ∀ t ∈ Ico 0 s₁, capacityFeedback b a γ ybar (x t) (y t) = 0) :
    ∃ X Y Z : ℝ → ℝ, IsSolution b a γ X Y Z ∧ (∀ t ∈ Icc 0 s₁, X t = x t ∧ Y t = y t) ∧
      ∀ t, Z t = 1 - X t - Y t := by
  have hmem : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ x t + y t ≤ 1 := fun t ht =>
    h.mem_simplex hγ hb_diff hybar hy0 hsum ht
  exact exists_isSolution_extend ha hγ hb_pos hb_diff hb_mono hs₁
    (h.continuousOn_x.mono Icc_subset_Ici_self) (h.continuousOn_y.mono Icc_subset_Ici_self)
    (fun t ht => (h.hasDerivWithinAt_of_eq_zero ht.1 (hu t ht)).1)
    (fun t ht => (h.hasDerivWithinAt_of_eq_zero ht.1 (hu t ht)).2)
    (fun t ht => ⟨h.mem_Icc ht.1, (hmem t ht.1).2.1⟩) (hmem s₁ hs₁).2.2

-- No state on `y = ȳ`, `x > x̄` lies in `D⁻_ȳ`.
theorem not_mem_safeRegion {x : ℝ} (hx : susceptibleAtThreshold b a γ ybar < x) (hx1 : x ≤ 1) :
    (x, ybar) ∉ safeRegion b a γ ybar := by
  obtain ⟨-, -, ⟨hxbarpos, hxbarlt⟩, hxbar, -⟩ :=
    threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  rintro ⟨-, hd⟩
  simp only at hd
  have hxbarI : susceptibleAtThreshold b a γ ybar ∈ Icc (0 : ℝ) 1 :=
    ⟨hxbarpos.le, by linarith [hybar.1]⟩
  have hG : 0 < γ * (1 + a * ybar) := by have := hybar.1; positivity
  rcases hd with h1 | h1 | h1
  · have hf := strictMonoOn_mul_rate hb_pos hb_mono hxbarI ⟨hxbarpos.le.trans hx.le, hx1⟩ hx
    simp only at hf
    simp only [reproductionNumber] at h1
    rw [div_le_one hG, ← hxbar] at h1
    linarith
  · exact hybar.1.ne' h1
  · have := strictMonoOn_invariant_threshold ha hγ hb_pos hb_diff hb_mono hybar hR
      (left_mem_Icc.2 (hxbarlt.le.trans (by linarith [hybar.1]))) ⟨hx.le, hx1⟩ hx
    simp only at this
    linarith

theorem of_mem_safeRegion (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y)
    (h0 : (x 0, y 0) ∈ safeRegion b a γ ybar) {t : ℝ} (ht : 0 ≤ t) :
    capacityFeedback b a γ ybar (x t) (y t) = 0 ∧ (x t, y t) ∈ safeRegion b a γ ybar ∧
      y t ≤ ybar := by
  have hb := continuousOn_rate hb_diff
  have hy0 : 0 ≤ y 0 := h0.1.2.1
  have hsum : x 0 + y 0 ≤ 1 := h0.1.2.2.1
  set xbar := susceptibleAtThreshold b a γ ybar with hxbardef
  set Seg : Set ℝ := {t | 0 ≤ t ∧ y t = ybar ∧ xbar < x t} with hSeg
  have hu_off : ∀ t, t ∉ Seg → 0 ≤ t → capacityFeedback b a γ ybar (x t) (y t) = 0 :=
    fun t ht ht0 => by
      by_cases hyt : y t = ybar
      · exact capacityFeedback_of_le (not_lt.1 fun hc => ht ⟨ht0, hyt, hc⟩)
      · exact capacityFeedback_of_ne hyt
  have hanti := h.antitoneOn_x ha hγ hb_pos hb_diff hb_mono hybar hR hy0
  have hSeg_empty : Seg = ∅ := by
    by_contra hne
    obtain ⟨t₀, ht₀⟩ := nonempty_iff_ne_empty.2 hne
    have hbdd : BddBelow Seg := ⟨0, fun t ht => ht.1⟩
    set s₁ := sInf Seg with hs₁def
    have hs₁0 : 0 ≤ s₁ := le_csInf ⟨t₀, ht₀⟩ fun t ht => ht.1
    have hu : ∀ t ∈ Ico 0 s₁, capacityFeedback b a γ ybar (x t) (y t) = 0 := fun t ht =>
      hu_off t (fun hc => not_le.2 ht.2 (csInf_le hbdd hc)) ht.1
    obtain ⟨X, Y, Z, hsol, hXY, hZ⟩ :=
      h.exists_isSolution_eqOn ha hγ hb_pos hb_diff hb_mono hybar hy0 hsum hs₁0 hu
    have hX0 := hXY 0 ⟨le_rfl, hs₁0⟩
    have hXs₁ := hXY s₁ ⟨hs₁0, le_rfl⟩
    have h0' : (X 0, Y 0) ∈ safeRegion b a γ ybar := by rw [hX0.1, hX0.2]; exact h0
    have hsafe := (hsol.mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR
      (by rw [hZ 0]; ring) h0' hs₁0).1
    rw [hXs₁.1, hXs₁.2] at hsafe
    -- `s₁` lies in the closure of `Seg`, so `y(s₁) = ȳ` and `x(s₁) ≥ x̄`.
    have hC : IsClosed {t | 0 ≤ t ∧ y t = ybar ∧ xbar ≤ x t} := by
      have h1 := h.continuousOn_y.preimage_isClosed_of_isClosed isClosed_Ici
        (isClosed_singleton (x := ybar))
      have h2 := h.continuousOn_x.preimage_isClosed_of_isClosed isClosed_Ici
        (isClosed_Ici (a := xbar))
      convert h1.inter h2 using 1
      ext t
      constructor
      · rintro ⟨h0, hy, hx⟩
        exact ⟨⟨h0, hy⟩, h0, hx⟩
      · rintro ⟨⟨h0, hy⟩, -, hx⟩
        exact ⟨h0, hy, hx⟩
    have hcl : s₁ ∈ {t | 0 ≤ t ∧ y t = ybar ∧ xbar ≤ x t} :=
      closure_minimal (show Seg ⊆ {t | 0 ≤ t ∧ y t = ybar ∧ xbar ≤ x t} from
        fun t ht => ⟨ht.1, ht.2.1, ht.2.2.le⟩) hC
        (csInf_mem_closure ⟨t₀, ht₀⟩ hbdd)
    obtain ⟨-, hys₁, hxs₁⟩ := hcl
    rw [hys₁] at hsafe
    rcases eq_or_lt_of_le hxs₁ with he | hlt
    · -- `x(s₁) = x̄`: afterwards `x ≤ x̄`, so `Seg` is empty.
      have hle : ∀ t ∈ Seg, x t ≤ xbar := fun t ht =>
        he ▸ hanti (mem_Ici.2 hs₁0) (mem_Ici.2 ht.1) (csInf_le hbdd ht)
      exact not_le.2 ht₀.2.2 (hle t₀ ht₀)
    · exact not_mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hlt
        (h.mem_Icc hs₁0).2 hsafe
  have hu : ∀ t, 0 ≤ t → capacityFeedback b a γ ybar (x t) (y t) = 0 := fun t ht =>
    hu_off t (by rw [hSeg_empty]; exact Set.notMem_empty t) ht
  have hsol := h.isSolution_shift ha hb le_rfl (fun t ht => hu t ht)
    fun t ht => h.y_nonneg hybar.1 hb hy0 ht
  simp only [zero_add] at hsol
  have := hsol.mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR (by ring) h0 ht
  exact ⟨hu t ht, this⟩


theorem of_mem_unsafeRegion (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y)
    (h0 : (x 0, y 0) ∈ unsafeRegion b a γ ybar) :
    ∃ s₁, 0 ≤ s₁ ∧
      (∀ t ∈ Ico 0 s₁, y t < ybar ∧ capacityFeedback b a γ ybar (x t) (y t) = 0) ∧
      (∀ t ∈ Icc s₁ (s₁ + (susceptibleAtCapacity b a γ ybar (x 0) (y 0) -
          susceptibleAtThreshold b a γ ybar) / (γ * ybar)),
        y t = ybar ∧ x t = susceptibleAtCapacity b a γ ybar (x 0) (y 0) - γ * ybar * (t - s₁)) ∧
      (∀ t ∈ Ico s₁ (s₁ + (susceptibleAtCapacity b a γ ybar (x 0) (y 0) -
          susceptibleAtThreshold b a γ ybar) / (γ * ybar)),
        capacityFeedback b a γ ybar (x t) (y t) = rho b a γ (x t) ybar) ∧
      (∀ t, s₁ + (susceptibleAtCapacity b a γ ybar (x 0) (y 0) -
          susceptibleAtThreshold b a γ ybar) / (γ * ybar) ≤ t →
        capacityFeedback b a γ ybar (x t) (y t) = 0 ∧ y t ≤ ybar) := by
  have hb := continuousOn_rate hb_diff
  obtain ⟨hx0, hy0p, hsum, hyb0, hr0, hψ0⟩ := unsafeRegion_spec h0
  simp only at hx0 hy0p hsum hyb0 hr0 hψ0
  obtain ⟨-, -, ⟨hxbarpos, hxbarlt⟩, hxbar, hRbar⟩ :=
    threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  set xbar := susceptibleAtThreshold b a γ ybar with hxbardef
  set hcap := susceptibleAtCapacity b a γ ybar (x 0) (y 0) with hcapdef
  have hanti := h.antitoneOn_x ha hγ hb_pos hb_diff hb_mono hybar hR hy0p.le
  have hmem : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ x t + y t ≤ 1 := fun t ht =>
    h.mem_simplex hγ hb_diff hybar hy0p.le hsum ht
  -- The capacity is reached.
  set S' : Set ℝ := Ici 0 ∩ y ⁻¹' Ici ybar with hS'
  have hS'ne : S'.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hlt : ∀ t, 0 ≤ t → y t < ybar := fun t ht => by
      by_contra hc
      push Not at hc
      have : t ∈ S' := ⟨ht, hc⟩
      rw [hne] at this
      exact this
    have hsol := h.isSolution_shift ha hb le_rfl
      (fun t ht => capacityFeedback_of_ne (hlt t ht).ne) fun t ht => (hmem t ht).2.1
    simp only [zero_add] at hsol
    obtain ⟨t, ht, hyt⟩ :=
      hsol.exists_capacity_lt ha hγ hb_pos hb_diff hb_mono hybar hR (by ring) h0
    exact lt_irrefl _ ((hlt t ht).trans hyt)
  have hS'c : IsClosed S' :=
    h.continuousOn_y.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hS'bdd : BddBelow S' := ⟨0, fun t ht => ht.1⟩
  set s₁ := sInf S' with hs₁def
  have hs₁ : s₁ ∈ S' := hS'c.csInf_mem hS'ne hS'bdd
  have hlt₁ : ∀ t ∈ Ico 0 s₁, y t < ybar := fun t ht => by
    by_contra hc
    push Not at hc
    exact not_le.2 ht.2 (csInf_le hS'bdd ⟨ht.1, hc⟩)
  have hys₁ : y s₁ = ybar := by
    refine le_antisymm ?_ hs₁.2
    rcases eq_or_lt_of_le hs₁.1 with he | hpos
    · rw [← he]; exact hyb0
    · have htend : Tendsto y (𝓝[<] s₁) (𝓝 (y s₁)) :=
        ((h.continuousOn_y s₁ hs₁.1).continuousAt (Ici_mem_nhds hpos)).tendsto.mono_left
          nhdsWithin_le_nhds
      exact le_of_tendsto htend (Filter.mem_of_superset (Ico_mem_nhdsLT hpos)
        fun t ht => (hlt₁ t ht).le)
  have hu₁ : ∀ t ∈ Ico 0 s₁, capacityFeedback b a γ ybar (x t) (y t) = 0 := fun t ht =>
    capacityFeedback_of_ne (hlt₁ t ht).ne
  -- Before `s₁` the solution is uncontrolled, so it reaches `ȳ` at `x = h(x(0), y(0))`.
  obtain ⟨X, Y, Z, hsol, hXY, hZ⟩ :=
    h.exists_isSolution_eqOn ha hγ hb_pos hb_diff hb_mono hybar hy0p.le hsum hs₁.1 hu₁
  have hX0 := hXY 0 ⟨le_rfl, hs₁.1⟩
  have h0' : (X 0, Y 0) ∈ unsafeRegion b a γ ybar := by rw [hX0.1, hX0.2]; exact h0
  obtain ⟨ts, hts0, hYts, hYlt, hXts, hcapmem⟩ :=
    hsol.exists_first_hit ha hγ hb_pos hb_diff hb_mono hybar hR (by rw [hZ 0]; ring) h0'
  rw [hX0.1, hX0.2] at hXts hcapmem
  have htss₁ : ts = s₁ := by
    rcases lt_trichotomy ts s₁ with hlt | heq | hgt
    · have := hlt₁ ts ⟨hts0, hlt⟩
      rw [← (hXY ts ⟨hts0, hlt.le⟩).2, hYts] at this
      exact absurd this (lt_irrefl _)
    · exact heq
    · have := hYlt s₁ ⟨hs₁.1, hgt⟩
      rw [(hXY s₁ ⟨hs₁.1, le_rfl⟩).2, hys₁] at this
      exact absurd this (lt_irrefl _)
  have hxs₁ : x s₁ = hcap := by
    rw [← (hXY s₁ ⟨hs₁.1, le_rfl⟩).1, ← htss₁]
    exact hXts
  -- The sliding phase.
  set L := (hcap - xbar) / (γ * ybar) with hLdef
  have hγyb : 0 < γ * ybar := mul_pos hγ hybar.1
  have hL : 0 < L := div_pos (sub_pos.2 hcapmem.1) hγyb
  have hγL : γ * ybar * L = hcap - xbar := by rw [hLdef]; exact mul_div_cancel₀ _ hγyb.ne'
  set s₂ := s₁ + L with hs₂def
  have hG1 : 0 < 1 + a * ybar := by have := hybar.1; positivity
  -- The right derivative of `x + γ ȳ t` on `y = ȳ`.
  set G : ℝ → ℝ := fun t => -((1 - capacityFeedback b a γ ybar (x t) (y t)) *
    (b (x t) / (1 + a * y t)) * x t * y t) + γ * ybar * 1 with hGdef
  have hGd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => x t + γ * ybar * t) (G t) (Ici t) t :=
    fun t ht => (h.hasDerivWithinAt_x ht).add
      ((hasDerivAt_id' t).const_mul (γ * ybar)).hasDerivWithinAt
  have hG0 : ∀ t, 0 ≤ t → y t = ybar → xbar < x t → G t = 0 := fun t ht hyt hxt => by
    have hxb : 0 < x t * b (x t) := mul_pos (hxbarpos.trans hxt) (hb_pos _ (h.mem_Icc ht))
    have hμ : capacityFeedback b a γ ybar (x t) (y t) = rho b a γ (x t) ybar := by
      simp only [capacityFeedback, hyt, true_and]
      exact ite_eq_left_iff.2 fun hc => absurd hxt hc
    simp only [hGdef]
    rw [hμ, hyt, one_sub_rho_mul hxb hG1]
    ring
  have hGnn : ∀ t, 0 ≤ t → y t = ybar → 0 ≤ G t := fun t ht hyt => by
    by_cases hxt : xbar < x t
    · exact (hG0 t ht hyt hxt).ge
    · push Not at hxt
      have hxI := h.mem_Icc ht
      have hf : x t * b (x t) ≤ γ * (1 + a * ybar) := by
        rw [← hxbar]
        exact (strictMonoOn_mul_rate hb_pos hb_mono).monotoneOn hxI
          ⟨hxbarpos.le, by linarith [hybar.1]⟩ hxt
      simp only [hGdef]
      rw [capacityFeedback_of_le hxt, hyt, sub_zero, one_mul]
      have : b (x t) / (1 + a * ybar) * x t * ybar ≤ γ * ybar := by
        have h1 : b (x t) / (1 + a * ybar) * x t = x t * b (x t) / (1 + a * ybar) := by ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ hybar.1.le
        rw [div_le_iff₀ hG1]
        linarith
      linarith
  set A : Set ℝ := {t | t ∈ Icc s₁ s₂ ∧ ∀ r ∈ Icc s₁ t, y r = ybar} with hA
  have hs₁A : s₁ ∈ A := ⟨⟨le_rfl, by linarith⟩, fun r hr => by
    rw [le_antisymm hr.2 hr.1]; exact hys₁⟩
  have hAbdd : BddAbove A := ⟨s₂, fun t ht => ht.1.2⟩
  set τ := sSup A with hτdef
  have hτs₁ : s₁ ≤ τ := le_csSup hAbdd hs₁A
  have hτs₂ : τ ≤ s₂ := csSup_le ⟨s₁, hs₁A⟩ fun t ht => ht.1.2
  have hyτ : ∀ r ∈ Icc s₁ τ, y r = ybar := by
    have hbefore : ∀ r ∈ Ico s₁ τ, y r = ybar := fun r hr => by
      obtain ⟨a', ha', hra'⟩ := exists_lt_of_lt_csSup ⟨s₁, hs₁A⟩ hr.2
      exact ha'.2 r ⟨hr.1, hra'.le⟩
    intro r hr
    rcases eq_or_lt_of_le hr.2 with he | hlt
    · rw [he]
      rcases eq_or_lt_of_le hτs₁ with he' | hlt'
      · rw [← he']; exact hys₁
      · have hτ0 : 0 < τ := hs₁.1.trans_lt hlt'
        have htend : Tendsto y (𝓝[<] τ) (𝓝 (y τ)) :=
          ((h.continuousOn_y τ hτ0.le).continuousAt (Ici_mem_nhds hτ0)).tendsto.mono_left
            nhdsWithin_le_nhds
        refine tendsto_nhds_unique htend (tendsto_const_nhds.congr' ?_)
        exact Filter.mem_of_superset (Ico_mem_nhdsLT hlt') fun q hq => (hbefore q hq).symm
    · exact hbefore r ⟨hr.1, hlt⟩
  have hlow : ∀ t ∈ Icc s₁ τ, hcap - γ * ybar * (t - s₁) ≤ x t := fun t ht => by
    have hmono := monotoneOn_of_hasDerivWithinAt_Ici (f := fun t => x t + γ * ybar * t)
      ((h.continuousOn_x.add (by fun_prop)).mono fun q hq => hs₁.1.trans hq.1)
      (fun q hq => hGd q (hs₁.1.trans hq.1))
      (fun q hq => hGnn q (hs₁.1.trans hq.1) (hyτ q (Ico_subset_Icc_self hq)))
      (left_mem_Icc.2 hτs₁) ht ht.1
    simp only at hmono
    rw [hxs₁] at hmono
    linarith
  have hτeq : τ = s₂ := by
    by_contra hne
    have hτlt : τ < s₂ := lt_of_le_of_ne hτs₂ hne
    have hxτ : xbar < x τ := by
      have h1 := hlow τ ⟨hτs₁, le_rfl⟩
      have h2 : γ * ybar * (τ - s₁) < γ * ybar * L := by
        apply mul_lt_mul_of_pos_left _ hγyb
        linarith
      linarith
    obtain ⟨δ, hδ, hδy⟩ := h.exists_eqOn_ybar ha hγ hb_pos hb_diff hb_mono hybar hR
      (hs₁.1.trans hτs₁) (hyτ τ ⟨hτs₁, le_rfl⟩) hxτ
    set t' := min (τ + δ) s₂ with ht'def
    have ht'A : t' ∈ A := by
      refine ⟨⟨hτs₁.trans (le_min (by linarith) hτs₂), min_le_right _ _⟩, fun r hr => ?_⟩
      rcases le_total r τ with hrτ | hrτ
      · exact hyτ r ⟨hr.1, hrτ⟩
      · exact hδy r ⟨hrτ, hr.2.trans (min_le_left _ _)⟩
    have := le_csSup hAbdd ht'A
    have : τ < t' := lt_min (by linarith) hτlt
    linarith
  rw [hτeq] at hyτ hlow
  have hxgt : ∀ t ∈ Ico s₁ s₂, xbar < x t := fun t ht => by
    have h1 := hlow t (Ico_subset_Icc_self ht)
    have h2 : γ * ybar * (t - s₁) < γ * ybar * L := by
      apply mul_lt_mul_of_pos_left _ hγyb
      linarith [ht.2]
    linarith
  have hslide : ∀ t ∈ Icc s₁ s₂, x t = hcap - γ * ybar * (t - s₁) := fun t ht => by
    have hconst := constant_of_has_deriv_right_zero (f := fun t => x t + γ * ybar * t)
      ((h.continuousOn_x.add (by fun_prop)).mono fun q hq => hs₁.1.trans hq.1)
      (fun q hq => by
        have := hGd q (hs₁.1.trans hq.1)
        rwa [hG0 q (hs₁.1.trans hq.1) (hyτ q (Ico_subset_Icc_self hq)) (hxgt q hq)] at this)
      t ht
    rw [hxs₁] at hconst
    linarith
  have hxs₂ : x s₂ = xbar := by
    rw [hslide s₂ ⟨by linarith, le_rfl⟩, hs₂def, add_sub_cancel_left, hγL]
    ring
  have hys₂ : y s₂ = ybar := hyτ s₂ ⟨by linarith, le_rfl⟩
  -- After the sliding phase, `x ≤ x̄`, so the policy applies no control.
  have hu₂ : ∀ t, s₂ ≤ t → capacityFeedback b a γ ybar (x t) (y t) = 0 := fun t ht => by
    have := hanti (mem_Ici.2 (by linarith [hs₁.1])) (mem_Ici.2 (by linarith [hs₁.1])) ht
    rw [hxs₂] at this
    exact capacityFeedback_of_le this
  have hs₂0 : 0 ≤ s₂ := by linarith [hs₁.1]
  have hsol₂ := h.isSolution_shift ha hb hs₂0 hu₂ fun t ht => (hmem t (hs₂0.trans ht)).2.1
  have hy₂ : ∀ t, s₂ ≤ t → y t ≤ ybar := fun t ht => by
    have hanti₂ := hsol₂.strictAntiOn_infected ha hγ hb_pos hb_diff hb_mono
      (by simp only [add_zero]; rw [hys₂]; exact hybar.1)
      (by simp only [add_zero]; exact (hmem s₂ hs₂0).2.2) le_rfl
      (by simp only [add_zero]; rw [hxs₂, hys₂, hRbar])
    have := hanti₂.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (sub_nonneg.2 ht))
      (sub_nonneg.2 ht)
    simp only [add_zero, add_sub_cancel] at this
    rw [hys₂] at this
    exact this
  refine ⟨s₁, hs₁.1, fun t ht => ⟨hlt₁ t ht, hu₁ t ht⟩, fun t ht => ⟨hyτ t ht, hslide t ht⟩,
    fun t ht => ?_, fun t ht => ⟨hu₂ t ht, hy₂ t ht⟩⟩
  simp only [capacityFeedback, hyτ t (Ico_subset_Icc_self ht), true_and]
  exact ite_eq_left_iff.2 fun hc => absurd (hxgt t ht) hc


-- The cost of the policy from `D⁺_ȳ`.
theorem integral_of_mem_unsafeRegion (h : IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y)
    (h0 : (x 0, y 0) ∈ unsafeRegion b a γ ybar) :
    IntegrableOn (fun t => capacityFeedback b a γ ybar (x t) (y t)) (Ici 0) ∧
      ∫ t in Ici 0, capacityFeedback b a γ ybar (x t) (y t) =
        1 / (γ * ybar) * ∫ s in susceptibleAtThreshold b a γ ybar..susceptibleAtCapacity b a γ
          ybar (x 0) (y 0), rho b a γ s ybar := by
  have hb := continuousOn_rate hb_diff
  obtain ⟨s₁, hs₁0, h1, h2, h3, h4⟩ :=
    h.of_mem_unsafeRegion ha hγ hb_pos hb_diff hb_mono hybar hR h0
  obtain ⟨-, -, ⟨hxbarpos, hxbarlt⟩, -, -⟩ :=
    threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  obtain ⟨hx0, hy0p, hsum, -, -, -⟩ := unsafeRegion_spec h0
  simp only at hx0 hy0p hsum
  set xbar := susceptibleAtThreshold b a γ ybar with hxbardef
  set hcap := susceptibleAtCapacity b a γ ybar (x 0) (y 0) with hcapdef
  have hcapmem : hcap ∈ Ioc xbar (1 - ybar) := by
    obtain ⟨X, Y, Z, hsol, hX0, hY0, hZ0⟩ := exists_isSolution ha hγ hb_pos hb_diff hb_mono
      hx0 hy0p.le (by linarith : 0 ≤ 1 - x 0 - y 0) (by ring)
    have h0' : (X 0, Y 0) ∈ unsafeRegion b a γ ybar := by rw [hX0, hY0]; exact h0
    obtain ⟨-, -, -, -, -, hmem⟩ :=
      hsol.exists_first_hit ha hγ hb_pos hb_diff hb_mono hybar hR (by rw [hX0, hY0, hZ0]; ring) h0'
    rwa [hX0, hY0] at hmem
  have hγyb : 0 < γ * ybar := mul_pos hγ hybar.1
  set L := (hcap - xbar) / (γ * ybar) with hLdef
  have hL : 0 < L := div_pos (sub_pos.2 hcapmem.1) hγyb
  have hγL : γ * ybar * L = hcap - xbar := by rw [hLdef]; exact mul_div_cancel₀ _ hγyb.ne'
  set s₂ := s₁ + L with hs₂def
  set g : ℝ → ℝ := fun t => rho b a γ (hcap - γ * ybar * (t - s₁)) ybar with hgdef
  -- The control is `g` on `[s₁, s₂)` and `0` elsewhere.
  have heq : EqOn (fun t => capacityFeedback b a γ ybar (x t) (y t)) ((Ico s₁ s₂).indicator g)
      (Ici 0) := fun t ht => by
    by_cases hts : t ∈ Ico s₁ s₂
    · simp only [indicator_of_mem hts, hgdef]
      rw [h3 t hts, (h2 t (Ico_subset_Icc_self hts)).2]
    · rw [indicator_of_notMem hts]
      rcases lt_or_ge t s₁ with hlt | hge
      · exact (h1 t ⟨ht, hlt⟩).2
      · exact (h4 t (not_lt.1 fun hc => hts ⟨hge, hc⟩)).1
  -- `g` is continuous on `[s₁, s₂]`.
  have hρc : ContinuousOn (fun s => rho b a γ s ybar) (Icc xbar 1) := by
    have hsub : Icc xbar 1 ⊆ Icc 0 1 := fun s hs => ⟨hxbarpos.le.trans hs.1, hs.2⟩
    have : ContinuousOn (fun s => 1 - γ * (1 + a * ybar) / (s * b s)) (Icc xbar 1) :=
      continuousOn_const.sub (continuousOn_const.div (continuousOn_id.mul (hb.mono hsub))
        fun s hs => (mul_pos (hxbarpos.trans_le hs.1) (hb_pos s (hsub hs))).ne')
    exact this.congr fun s _ => rho_eq s ybar
  have hgc : ContinuousOn g (Icc s₁ s₂) := by
    refine hρc.comp (by fun_prop) fun t ht => ⟨?_, ?_⟩
    · have : γ * ybar * (t - s₁) ≤ γ * ybar * L :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) hγyb.le
      linarith
    · have : 0 ≤ γ * ybar * (t - s₁) := mul_nonneg hγyb.le (by linarith [ht.1])
      linarith [hcapmem.2, hybar.1]
  have hgi : IntegrableOn g (Ico s₁ s₂) :=
    (hgc.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hint : IntegrableOn (fun t => capacityFeedback b a γ ybar (x t) (y t)) (Ici 0) :=
    ((hgi.integrable_indicator measurableSet_Ico).integrableOn).congr_fun heq.symm
      measurableSet_Ici
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ici heq, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.2 (show Ico s₁ s₂ ⊆ Ici 0 from fun t ht => hs₁0.trans ht.1),
    integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  -- The substitution `s = h - γ ȳ (t - s₁)`.
  have hsub : ∀ t, hcap - γ * ybar * (t - s₁) = (hcap + γ * ybar * s₁) - γ * ybar * t :=
    fun t => by ring
  simp only [hgdef, hsub]
  rw [intervalIntegral.integral_comp_sub_mul (fun s => rho b a γ s ybar) hγyb.ne',
    smul_eq_mul, one_div]
  congr 2
  · rw [hs₂def, mul_add, hγL]
    ring
  · ring

end ClosedLoop

end IsControlledSolution


/-! ### Existence of closed-loop solutions -/

theorem exists_isControlledSolution (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hybar : ybar ∈ Ioo (0 : ℝ) 1)
    (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar) {x₀ y₀ : ℝ}
    (h0 : (x₀, y₀) ∈ capacityRegion ybar) :
    ∃ x y : ℝ → ℝ, IsControlledSolution b a γ
      (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y ∧ x 0 = x₀ ∧ y 0 = y₀ := by
  obtain ⟨hx₀, hy₀, hsum, hyb₀⟩ := h0
  simp only at hx₀ hy₀ hsum hyb₀
  obtain ⟨X, Y, Z, hsol, hX0, hY0, hZ0⟩ := exists_isSolution ha hγ hb_pos hb_diff hb_mono
    hx₀ hy₀ (by linarith : 0 ≤ 1 - x₀ - y₀) (by ring)
  have hsum' : X 0 + Y 0 + Z 0 = 1 := by rw [hX0, hY0, hZ0]; ring
  obtain ⟨-, -, ⟨hxbarpos, hxbarlt⟩, -, hRbar⟩ :=
    threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  set xbar := susceptibleAtThreshold b a γ ybar with hxbardef
  have hG1 : 0 < 1 + a * ybar := by have := hybar.1; positivity
  by_cases hsafe : (x₀, y₀) ∈ safeRegion b a γ ybar
  · -- From `D⁻_ȳ`, the uncontrolled solution never reaches `y = ȳ` with `x > x̄`.
    have h0' : (X 0, Y 0) ∈ safeRegion b a γ ybar := by rw [hX0, hY0]; exact hsafe
    have hu : ∀ t, 0 ≤ t → capacityFeedback b a γ ybar (X t) (Y t) = 0 := fun t ht => by
      have hmem := (hsol.mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hsum' h0' ht).1
      by_cases hyt : Y t = ybar
      · refine IsControlledSolution.capacityFeedback_of_le (not_lt.1 fun hxt => ?_)
        rw [hyt] at hmem
        exact IsControlledSolution.not_mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hxt
          (hsol t ht).1.2 hmem
      · exact IsControlledSolution.capacityFeedback_of_ne hyt
    refine ⟨X, Y, ⟨hsol.continuousOn_susceptible, hsol.continuousOn_infected, fun t ht =>
      ⟨(hsol t ht).1, ?_, ?_⟩⟩, hX0, hY0⟩
    · exact (((hsol t ht).2.1).mono (Ici_subset_Ici.2 ht)).congr_deriv
        (by simp only [hu t ht]; ring)
    · exact (((hsol t ht).2.2.1).mono (Ici_subset_Ici.2 ht)).congr_deriv
        (by simp only [hu t ht]; ring)
  -- From `D⁺_ȳ`: uncontrolled up to `ȳ`, then along `y = ȳ`, then uncontrolled from `(x̄, ȳ)`.
  have hunsafe : (X 0, Y 0) ∈ unsafeRegion b a γ ybar := by
    rw [hX0, hY0]
    exact ⟨⟨hx₀, hy₀, hsum, hyb₀⟩, hsafe⟩
  obtain ⟨ts, hts0, hYts, hYlt, hXts, hcapmem⟩ :=
    hsol.exists_first_hit ha hγ hb_pos hb_diff hb_mono hybar hR hsum' hunsafe
  set hcap := susceptibleAtCapacity b a γ ybar (X 0) (Y 0) with hcapdef
  obtain ⟨X₂, Y₂, Z₂, hsol₂, hX₂0, hY₂0, -⟩ := exists_isSolution ha hγ hb_pos hb_diff hb_mono
    hxbarpos.le hybar.1.le (by linarith : 0 ≤ 1 - xbar - ybar) (by ring)
  have hb := continuousOn_rate hb_diff
  have hX₂le : ∀ t, 0 ≤ t → X₂ t ≤ xbar := fun t ht => hX₂0 ▸
    hsol₂.antitoneOn_susceptible ha hb_pos hb (by rw [hY₂0]; exact hybar.1.le)
      (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hγyb : 0 < γ * ybar := mul_pos hγ hybar.1
  set L := (hcap - xbar) / (γ * ybar) with hLdef
  have hL : 0 < L := div_pos (sub_pos.2 hcapmem.1) hγyb
  have hγL : γ * ybar * L = hcap - xbar := by rw [hLdef]; exact mul_div_cancel₀ _ hγyb.ne'
  set x₁ : ℝ → ℝ := fun τ => if τ < L then hcap - γ * ybar * τ else X₂ (τ - L) with hx₁def
  set y₁ : ℝ → ℝ := fun τ => if τ < L then ybar else Y₂ (τ - L) with hy₁def
  set x : ℝ → ℝ := fun t => if t < ts then X t else x₁ (t - ts) with hxdef
  set y : ℝ → ℝ := fun t => if t < ts then Y t else y₁ (t - ts) with hydef
  -- Continuity.
  have hx₁0 : x₁ 0 = hcap := by simp [hx₁def, hL]
  have hy₁0 : y₁ 0 = ybar := by simp [hy₁def, hL]
  have hx₁c : ContinuousOn x₁ (Ici 0) := continuousOn_Ici_glue hL.le (by fun_prop)
    hsol₂.continuousOn_susceptible (by rw [hγL, hX₂0]; ring)
  have hy₁c : ContinuousOn y₁ (Ici 0) := continuousOn_Ici_glue hL.le continuousOn_const
    hsol₂.continuousOn_infected hY₂0.symm
  have hxc : ContinuousOn x (Ici 0) := continuousOn_Ici_glue hts0
    (hsol.continuousOn_susceptible.mono Icc_subset_Ici_self) hx₁c (by rw [hx₁0, hXts])
  have hyc : ContinuousOn y (Ici 0) := continuousOn_Ici_glue hts0
    (hsol.continuousOn_infected.mono Icc_subset_Ici_self) hy₁c (by rw [hy₁0, hYts])
  -- Right derivatives of the pieces.
  have hx₁d : ∀ τ, 0 ≤ τ → HasDerivWithinAt x₁
      (if τ < L then -(γ * ybar) else -(b (X₂ (τ - L)) / (1 + a * Y₂ (τ - L)) *
        X₂ (τ - L) * Y₂ (τ - L))) (Ici τ) τ := fun τ hτ =>
    hasDerivWithinAt_Ici_glue (F := fun _ => -(γ * ybar)) (fun r _ => by
        simpa using ((hasDerivAt_id' r).const_mul (γ * ybar)).const_sub hcap
          |>.hasDerivWithinAt (s := Ici r))
      (fun r hr => ((hsol₂ r hr).2.1).mono (Ici_subset_Ici.2 hr)) hτ
  have hy₁d : ∀ τ, 0 ≤ τ → HasDerivWithinAt y₁
      (if τ < L then 0 else b (X₂ (τ - L)) / (1 + a * Y₂ (τ - L)) * X₂ (τ - L) * Y₂ (τ - L) -
        γ * Y₂ (τ - L)) (Ici τ) τ := fun τ hτ =>
    hasDerivWithinAt_Ici_glue (F := fun _ => 0) (fun r _ => hasDerivWithinAt_const r _ _)
      (fun r hr => ((hsol₂ r hr).2.2.1).mono (Ici_subset_Ici.2 hr)) hτ
  have hxd : ∀ t, 0 ≤ t → HasDerivWithinAt x
      (if t < ts then -(b (X t) / (1 + a * Y t) * X t * Y t) else
        (if t - ts < L then -(γ * ybar) else -(b (X₂ (t - ts - L)) / (1 + a * Y₂ (t - ts - L)) *
          X₂ (t - ts - L) * Y₂ (t - ts - L)))) (Ici t) t := fun t ht =>
    hasDerivWithinAt_Ici_glue (fun r hr => ((hsol r hr.1).2.1).mono (Ici_subset_Ici.2 hr.1))
      hx₁d ht
  have hyd : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (if t < ts then b (X t) / (1 + a * Y t) * X t * Y t - γ * Y t else
        (if t - ts < L then 0 else b (X₂ (t - ts - L)) / (1 + a * Y₂ (t - ts - L)) *
          X₂ (t - ts - L) * Y₂ (t - ts - L) - γ * Y₂ (t - ts - L))) (Ici t) t := fun t ht =>
    hasDerivWithinAt_Ici_glue (fun r hr => ((hsol r hr.1).2.2.1).mono (Ici_subset_Ici.2 hr.1))
      hy₁d ht
  refine ⟨x, y, ⟨hxc, hyc, fun t ht => ?_⟩, ?_, ?_⟩
  · by_cases hts : t < ts
    · -- Before the capacity is reached: no control.
      have hxt : x t = X t := by simp [hxdef, hts]
      have hyt : y t = Y t := by simp [hydef, hts]
      have hu : capacityFeedback b a γ ybar (x t) (y t) = 0 := by
        rw [hyt]
        exact IsControlledSolution.capacityFeedback_of_ne (hYlt t ⟨ht, hts⟩).ne
      refine ⟨hxt ▸ (hsol t ht).1, ?_, ?_⟩
      · refine (hxd t ht).congr_deriv ?_
        simp only [hts, ite_true]
        rw [hu, hxt, hyt]
        ring
      · refine (hyd t ht).congr_deriv ?_
        simp only [hts, ite_true]
        rw [hu, hxt, hyt]
        ring
    push Not at hts
    by_cases hL' : t - ts < L
    · -- On `y = ȳ`: the policy holds the infected fraction at the capacity.
      have hxt : x t = hcap - γ * ybar * (t - ts) := by
        simp [hxdef, hx₁def, not_lt.2 hts, hL']
      have hyt : y t = ybar := by simp [hydef, hy₁def, not_lt.2 hts, hL']
      have hlt : γ * ybar * (t - ts) < γ * ybar * L := mul_lt_mul_of_pos_left hL' hγyb
      have hge : 0 ≤ γ * ybar * (t - ts) := mul_nonneg hγyb.le (sub_nonneg.2 hts)
      have hxgt : xbar < x t := by rw [hxt]; linarith
      have hxle : x t ≤ hcap := by rw [hxt]; linarith
      have hxI : x t ∈ Icc (0 : ℝ) 1 :=
        ⟨hxbarpos.le.trans hxgt.le, hxle.trans (hcapmem.2.trans (by linarith [hybar.1]))⟩
      have hxb : 0 < x t * b (x t) := mul_pos (hxbarpos.trans hxgt) (hb_pos _ hxI)
      have hu : capacityFeedback b a γ ybar (x t) (y t) = rho b a γ (x t) ybar := by
        simp only [capacityFeedback, hyt, true_and]
        exact ite_eq_left_iff.2 fun hc => absurd hxgt hc
      refine ⟨hxI, ?_, ?_⟩
      · refine (hxd t ht).congr_deriv ?_
        simp only [not_lt.2 hts, ite_false, hL', ite_true]
        rw [hu, hyt, one_sub_rho_mul hxb hG1]
      · refine (hyd t ht).congr_deriv ?_
        simp only [not_lt.2 hts, ite_false, hL', ite_true]
        rw [hu, hyt, one_sub_rho_mul hxb hG1, sub_self]
    · -- After `x` reaches `x̄`: no control.
      push Not at hL'
      have hτ : 0 ≤ t - ts - L := by linarith
      have hxt : x t = X₂ (t - ts - L) := by
        simp [hxdef, hx₁def, not_lt.2 hts, not_lt.2 hL']
      have hyt : y t = Y₂ (t - ts - L) := by
        simp [hydef, hy₁def, not_lt.2 hts, not_lt.2 hL']
      have hu : capacityFeedback b a γ ybar (x t) (y t) = 0 := by
        rw [hxt]
        exact IsControlledSolution.capacityFeedback_of_le (hX₂le _ hτ)
      refine ⟨hxt ▸ (hsol₂ _ hτ).1, ?_, ?_⟩
      · refine (hxd t ht).congr_deriv ?_
        simp only [not_lt.2 hts, ite_false, not_lt.2 hL']
        rw [hu, hxt, hyt]
        ring
      · refine (hyd t ht).congr_deriv ?_
        simp only [not_lt.2 hts, ite_false, not_lt.2 hL']
        rw [hu, hxt, hyt]
        ring
  · rcases eq_or_lt_of_le hts0 with he | hpos
    · simp only [hxdef, ← he, lt_irrefl, ite_false, sub_zero, hx₁0]
      rw [← hX0, ← hXts, he]
    · simp [hxdef, hpos, hX0]
  · rcases eq_or_lt_of_le hts0 with he | hpos
    · simp only [hydef, ← he, lt_irrefl, ite_false, sub_zero, hy₁0]
      rw [← hY0, ← hYts, he]
    · simp [hydef, hpos, hY0]

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
