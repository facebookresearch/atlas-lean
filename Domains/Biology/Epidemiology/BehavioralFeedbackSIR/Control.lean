/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.WellPosed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The behavioral-feedback SIR model under a capacity constraint

For the behavioral-feedback SIR model of `Basic.lean` (M. Alutto, L. Cianfanelli, G. Como and
F. Fagnani, *Behavioral-feedback SIR epidemic model: analysis and control*, CDC 2025,
Section 3: Lemmas 4 and 5, and (20) of Lemma 6), fix a capacity `ȳ ∈ (0, 1)` (the argument
`ybar`) with `R(1 - ȳ, ȳ) > 1` and let `x̄ = f⁻¹(γ (1 + a ȳ))`
(`susceptibleAtThreshold b a γ ybar`), so that `R(x̄, ȳ) = 1`. This file splits the states
below the capacity into those whose uncontrolled solution stays below it and those whose
uncontrolled solution exceeds it.

## Main definitions

* `capacityRegion`: `D_ȳ`, the states `(x, y)` of the simplex with `y ≤ ȳ`.
* `safeRegion`: `D⁻_ȳ`, the states of `D_ȳ` with `R(x, y) ≤ 1`, `y = 0` or
  `ψ(x, y) ≤ ψ(x̄, ȳ)`.
* `unsafeRegion`: `D⁺_ȳ = D_ȳ \ D⁻_ȳ`.
* `susceptibleAtCapacity`: the point `h(x, y)` of `(x̄, 1 - ȳ]` with `ψ(h, ȳ) = ψ(x, y)`.

## Main results

* `IsSolution.mem_safeRegion`: `D⁻_ȳ` is positively invariant, and a solution starting there
  stays below the capacity.
* `IsSolution.exists_capacity_lt`: a solution starting in `D⁺_ȳ` exceeds the capacity.
* `IsSolution.exists_first_hit`: a solution starting in `D⁺_ȳ` first reaches `y = ȳ` at the
  susceptible fraction `h(x(0), y(0)) ∈ (x̄, 1 - ȳ]`.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

/-- **Capacity region of the behavioral-feedback SIR model.** For a capacity `ȳ` (the argument
`ybar`), `D_ȳ` is the set of pairs `(x, y)` of susceptible and infected fractions with `0 ≤ x`,
`0 ≤ y`, `x + y ≤ 1` and `y ≤ ȳ`. -/
def capacityRegion (ybar : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.2 ≤ ybar}

/-- **Region `D⁻_ȳ` of the behavioral-feedback SIR model.** For a capacity `ȳ` (the argument
`ybar`), `D⁻_ȳ` is the set of states `(x, y)` of `capacityRegion ybar` with `R(x, y) ≤ 1`,
`y = 0`, or `ψ(x, y) ≤ ψ(x̄, ȳ)`, where `R = reproductionNumber b a γ`, `ψ = invariant b a γ`
and `x̄ = susceptibleAtThreshold b a γ ybar`. When `γ > 0`, `a ≥ 0`, `b` is positive,
differentiable and non-decreasing on `[0, 1]`, `ȳ ∈ (0, 1)` and `R(1 - ȳ, ȳ) > 1`, every
solution of the model starting in the simplex at a state of `D⁻_ȳ` stays in `D⁻_ȳ`, with
`y ≤ ȳ` (`invariant_of_motion_and_peak`). -/
def safeRegion (b : ℝ → ℝ) (a γ ybar : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ capacityRegion ybar ∧ (reproductionNumber b a γ p.1 p.2 ≤ 1 ∨ p.2 = 0 ∨
    invariant b a γ p.1 p.2 ≤ invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar)}

/-- **Region `D⁺_ȳ` of the behavioral-feedback SIR model.** For a capacity `ȳ` (the argument
`ybar`), `D⁺_ȳ = capacityRegion ybar \ safeRegion b a γ ybar`. When `γ > 0`, `a ≥ 0`, `b` is
positive, differentiable and non-decreasing on `[0, 1]`, `ȳ ∈ (0, 1)` and `R(1 - ȳ, ȳ) > 1`,
every solution of the model starting in the simplex at a state of `D⁺_ȳ` has `y(t) > ȳ` at
some time `t ≥ 0` (`invariant_of_motion_and_peak`). -/
def unsafeRegion (b : ℝ → ℝ) (a γ ybar : ℝ) : Set (ℝ × ℝ) :=
  capacityRegion ybar \ safeRegion b a γ ybar

/-- **Susceptible fraction `h` on the capacity line of the behavioral-feedback SIR model.** For a
capacity `ȳ` (the argument `ybar`) and a state `(x, y)`, `h(x, y)` is the susceptible fraction
on the capacity line `y = ȳ` at the same level of the invariant: the value at `ψ(x, y)` of
`Function.invFunOn` of `ψ(·, ȳ)` on `(x̄, 1 - ȳ]`, where `ψ = invariant b a γ` and
`x̄ = susceptibleAtThreshold b a γ ybar`, that is a point `h` of `(x̄, 1 - ȳ]` with
`ψ(h, ȳ) = ψ(x, y)` whenever one exists (an unspecified real number otherwise). When
`γ > 0`, `a ≥ 0`, `b` is positive, differentiable and non-decreasing on `[0, 1]`, `ȳ ∈ (0, 1)`
and `R(1 - ȳ, ȳ) > 1`, every solution of the model starting in the simplex at a state
`(x(0), y(0))` of `D⁺_ȳ` first reaches `y = ȳ` with `x = h(x(0), y(0))`, and
`h(x(0), y(0)) ∈ (x̄, 1 - ȳ]` (`invariant_of_motion_and_peak`). -/
noncomputable def susceptibleAtCapacity (b : ℝ → ℝ) (a γ ybar x y : ℝ) : ℝ :=
  Function.invFunOn (fun s => invariant b a γ s ybar)
    (Ioc (susceptibleAtThreshold b a γ ybar) (1 - ybar)) (invariant b a γ x y)

variable {b : ℝ → ℝ} {a γ ybar : ℝ}

section Threshold

variable (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
  (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
  (hybar : ybar ∈ Ioo (0 : ℝ) 1) (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar)
include ha hγ hb_pos hb_diff hb_mono hybar hR

theorem threshold_spec :
    γ < b 1 ∧ ybar ∈ Ioc 0 (peakBound b a γ) ∧
      susceptibleAtThreshold b a γ ybar ∈ Ioo 0 (1 - ybar) ∧
      susceptibleAtThreshold b a γ ybar * b (susceptibleAtThreshold b a γ ybar) =
        γ * (1 + a * ybar) ∧
      reproductionNumber b a γ (susceptibleAtThreshold b a γ ybar) ybar = 1 := by
  have hG : 0 < γ * (1 + a * ybar) := by have := hybar.1; positivity
  have hf := strictMonoOn_mul_rate hb_pos hb_mono
  have h1ybar : 1 - ybar ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hybar.2], by linarith [hybar.1]⟩
  have hfR : γ * (1 + a * ybar) < (1 - ybar) * b (1 - ybar) := by
    simp only [reproductionNumber] at hR
    rwa [one_lt_div hG] at hR
  have hf1 : (1 - ybar) * b (1 - ybar) ≤ b 1 := by
    simpa using hf.monotoneOn h1ybar ⟨zero_le_one, le_rfl⟩ h1ybar.2
  have hle : γ ≤ γ * (1 + a * ybar) := le_mul_of_one_le_right hγ.le (by nlinarith [hybar.1])
  have hb1 : γ < b 1 := by linarith
  have hybarB : ybar ∈ Ioc 0 (peakBound b a γ) := by
    refine ⟨hybar.1, ?_⟩
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0
      simpa [peakBound] using hybar.2.le
    · simp only [peakBound, ha0.ne', ite_false]
      refine le_min hybar.2.le ?_
      rw [le_div_iff₀ (mul_pos ha0 hγ)]
      nlinarith
  obtain ⟨hm, he⟩ := susceptibleAtThreshold_spec (a := a) (γ := γ) (y := ybar) hb_diff hG.le
    (by linarith)
  set xbar := susceptibleAtThreshold b a γ ybar
  have hxbarpos : 0 < xbar := lt_of_le_of_ne hm.1 fun h0 => by
    rw [← h0, zero_mul] at he
    linarith
  have hxbarlt : xbar < 1 - ybar := by
    by_contra hc
    push Not at hc
    have := hf.monotoneOn h1ybar hm hc
    linarith
  refine ⟨hb1, hybarB, ⟨hxbarpos, hxbarlt⟩, he, ?_⟩
  simp only [reproductionNumber]
  rw [he, div_self hG.ne']

-- `ψ(·, ȳ)` is strictly increasing on `[x̄, 1]`.
theorem strictMonoOn_invariant_threshold :
    StrictMonoOn (fun x => invariant b a γ x ybar) (Icc (susceptibleAtThreshold b a γ ybar) 1) := by
  obtain ⟨-, -, ⟨hxbarpos, hxbarlt⟩, he, -⟩ :=
    threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  set xbar := susceptibleAtThreshold b a γ ybar
  have hxbar1 : xbar < 1 := hxbarlt.trans (by linarith [hybar.1])
  refine strictMonoOn_of_deriv_pos (convex_Icc xbar 1)
    (continuousOn_invariant hb_pos hb_diff ⟨hxbarpos, hxbar1.le⟩ ybar) ?_
  rw [interior_Icc]
  intro x hx
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hxbarpos.trans hx.1, hx.2⟩
  rw [(hasDerivAt_invariant_fst hb_pos hb_diff hxI ybar).deriv]
  refine mul_pos (exp_pos _) ?_
  rw [rho_eq, sub_pos]
  have hfx : xbar * b xbar < x * b x := strictMonoOn_mul_rate hb_pos hb_mono
    ⟨hxbarpos.le, hxbar1.le⟩ (Ioo_subset_Icc_self hxI) hx.1
  have hxpos : 0 < x * b x := mul_pos hxI.1 (hb_pos x (Ioo_subset_Icc_self hxI))
  rw [div_lt_one hxpos, ← he]
  exact hfx

end Threshold


/-! ### Uncontrolled solutions -/

theorem unsafeRegion_spec {p : ℝ × ℝ} (hp : p ∈ unsafeRegion b a γ ybar) :
    0 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ 1 ∧ p.2 ≤ ybar ∧ 1 < reproductionNumber b a γ p.1 p.2 ∧
      invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar < invariant b a γ p.1 p.2 := by
  obtain ⟨⟨hx0, hy0, hxy0, hyb0⟩, hns⟩ := hp
  have hns' : ¬ (reproductionNumber b a γ p.1 p.2 ≤ 1 ∨ p.2 = 0 ∨
      invariant b a γ p.1 p.2 ≤ invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar) :=
    fun hd => hns ⟨⟨hx0, hy0, hxy0, hyb0⟩, hd⟩
  push Not at hns'
  obtain ⟨hr0, hy0ne, hψ0⟩ := hns'
  exact ⟨hx0, lt_of_le_of_ne hy0 (Ne.symm hy0ne), hxy0, hyb0, hr0, hψ0⟩

namespace IsSolution

variable {x y z : ℝ → ℝ}

theorem mem_simplex (h : IsSolution b a γ x y z) (hγ : 0 < γ) (hb : ContinuousOn b (Icc 0 1))
    (hy0 : 0 ≤ y 0) (hz0 : 0 ≤ z 0) (hsum : x 0 + y 0 + z 0 = 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1 := by
  refine ⟨(h t ht).1.1, h.infected_nonneg hb hy0 ht, ?_, (h.add_add_eq ht).trans hsum⟩
  exact hz0.trans (h.monotoneOn_recovered hγ.le hb hy0 (mem_Ici.2 le_rfl) ht ht)

theorem peak_le_iff (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hybar : ybar ∈ Ioo (0 : ℝ) 1)
    (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar) (hy0 : 0 < y 0) (hz0 : 0 ≤ z 0)
    (hsum : x 0 + y 0 + z 0 = 1) (hr0 : 1 < reproductionNumber b a γ (x 0) (y 0)) :
    invariant b a γ (x 0) (y 0) ≤ invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar ↔
      Function.invFunOn (peakMap b a γ) (Ioc 0 (peakBound b a γ))
        (invariant b a γ (x 0) (y 0)) ≤ ybar := by
  obtain ⟨hb1, hybarB, -, -, -⟩ := threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  obtain ⟨-, th, -, -, hthB, hφ, hinv, -⟩ :=
    h.peak ha hγ hb_pos hb_diff hb_mono hy0 hz0 hsum hr0
  rw [hinv, ← hφ]
  exact (strictMonoOn_peakMap ha hγ hb_pos hb_diff hb_mono hb1).le_iff_le hthB hybarB

theorem mem_safeRegion (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hybar : ybar ∈ Ioo (0 : ℝ) 1)
    (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar) (hsum : x 0 + y 0 + z 0 = 1)
    (h0 : (x 0, y 0) ∈ safeRegion b a γ ybar) {t : ℝ} (ht : 0 ≤ t) :
    (x t, y t) ∈ safeRegion b a γ ybar ∧ y t ≤ ybar := by
  have hb := continuousOn_rate hb_diff
  obtain ⟨⟨hx0, hy0, hxy0, hyb0⟩, hdisj⟩ := h0
  simp only at hx0 hy0 hxy0 hyb0 hdisj
  have hz0 : 0 ≤ z 0 := by linarith
  obtain ⟨hxt, hyt, hzt, hsumt⟩ := h.mem_simplex hγ hb hy0 hz0 hsum ht
  rcases eq_or_lt_of_le hy0 with hy0z | hy0p
  · -- No infection.
    have hyt0 : y t = 0 := h.infected_eq_zero ha hb hy0z.symm ht
    refine ⟨⟨⟨hxt, hyt, by linarith, by rw [hyt0]; exact hybar.1.le⟩, Or.inr (Or.inl hyt0)⟩,
      by rw [hyt0]; exact hybar.1.le⟩
  rcases le_or_gt (reproductionNumber b a γ (x 0) (y 0)) 1 with hr0 | hr0
  · -- `R(x(0), y(0)) ≤ 1`: the infected fraction decreases.
    have hle : y t ≤ y 0 := h.le_peak_of_le_one ha hγ hb_pos hb_diff hb_mono hy0p
      (by linarith) hr0 ht
    have hrt : reproductionNumber b a γ (x t) (y t) ≤ 1 := by
      rcases eq_or_lt_of_le ht with ht0 | htpos
      · rw [← ht0]; exact hr0
      · exact (h.reproductionNumber_lt_one ha hγ hb_pos hb_diff hb_mono hy0p (by linarith)
          le_rfl hr0 htpos).le
    exact ⟨⟨⟨hxt, hyt, by linarith, hle.trans hyb0⟩, Or.inl hrt⟩, hle.trans hyb0⟩
  · -- `R(x(0), y(0)) > 1`: the invariant keeps the peak below the capacity.
    have hψ0 : invariant b a γ (x 0) (y 0) ≤
        invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar := by
      rcases hdisj with h1 | h1 | h1
      · exact absurd h1 (not_le.2 hr0)
      · exact absurd h1 hy0p.ne'
      · exact h1
    have hx0pos : 0 < x 0 := by
      by_contra hc
      push Not at hc
      have : x 0 = 0 := le_antisymm hc hx0
      simp only [reproductionNumber, this, zero_mul, zero_div] at hr0
      linarith
    obtain ⟨-, th, -, hmax, -, -, hinv, -⟩ :=
      h.peak ha hγ hb_pos hb_diff hb_mono hy0p hz0 hsum hr0
    have hpk := (h.peak_le_iff ha hγ hb_pos hb_diff hb_mono hybar hR hy0p hz0 hsum hr0).1 hψ0
    rw [hinv] at hpk
    have hyt' : y t ≤ ybar := (hmax t ht).trans hpk
    refine ⟨⟨⟨hxt, hyt, by linarith, hyt'⟩, Or.inr (Or.inr ?_)⟩, hyt'⟩
    rw [h.invariant_eq ha hb_pos hb_diff hy0 hx0pos (by linarith) ht]
    exact hψ0

theorem exists_capacity_lt (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hybar : ybar ∈ Ioo (0 : ℝ) 1)
    (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar) (hsum : x 0 + y 0 + z 0 = 1)
    (h0 : (x 0, y 0) ∈ unsafeRegion b a γ ybar) : ∃ t, 0 ≤ t ∧ ybar < y t := by
  obtain ⟨⟨hx0, hy0, hxy0, hyb0⟩, hns⟩ := h0
  simp only at hx0 hy0 hxy0 hyb0
  have hns' : ¬ (reproductionNumber b a γ (x 0) (y 0) ≤ 1 ∨ y 0 = 0 ∨
      invariant b a γ (x 0) (y 0) ≤
        invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar) :=
    fun hd => hns ⟨⟨hx0, hy0, hxy0, hyb0⟩, hd⟩
  push Not at hns'
  obtain ⟨hr0, hy0ne, hψ0⟩ := hns'
  have hy0p : 0 < y 0 := lt_of_le_of_ne hy0 (Ne.symm hy0ne)
  have hz0 : 0 ≤ z 0 := by linarith
  obtain ⟨-, th, hth, -, -, -, hinv, -⟩ :=
    h.peak ha hγ hb_pos hb_diff hb_mono hy0p hz0 hsum hr0
  have hpk := (h.peak_le_iff ha hγ hb_pos hb_diff hb_mono hybar hR hy0p hz0 hsum hr0).not.1
    (not_le.2 hψ0)
  rw [hinv] at hpk
  exact ⟨th, hth.le, not_le.1 hpk⟩


theorem exists_first_hit (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hybar : ybar ∈ Ioo (0 : ℝ) 1)
    (hR : 1 < reproductionNumber b a γ (1 - ybar) ybar) (hsum : x 0 + y 0 + z 0 = 1)
    (h0 : (x 0, y 0) ∈ unsafeRegion b a γ ybar) :
    ∃ ts, 0 ≤ ts ∧ y ts = ybar ∧ (∀ t ∈ Ico 0 ts, y t < ybar) ∧
      x ts = susceptibleAtCapacity b a γ ybar (x 0) (y 0) ∧
      susceptibleAtCapacity b a γ ybar (x 0) (y 0) ∈
        Ioc (susceptibleAtThreshold b a γ ybar) (1 - ybar) := by
  have hb := continuousOn_rate hb_diff
  obtain ⟨hx0, hy0p, hxy0, hyb0, hr0, hψ0⟩ := unsafeRegion_spec h0
  simp only at hx0 hy0p hxy0 hyb0 hr0 hψ0
  have hz0 : 0 ≤ z 0 := by linarith
  obtain ⟨-, -, ⟨hxbarpos, -⟩, hxbar, -⟩ := threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
  set xbar := susceptibleAtThreshold b a γ ybar
  have hx0pos : 0 < x 0 := by
    by_contra hc
    push Not at hc
    have : x 0 = 0 := le_antisymm hc hx0
    simp only [reproductionNumber, this, zero_mul, zero_div] at hr0
    linarith
  set S : Set ℝ := Ici 0 ∩ y ⁻¹' Ici ybar with hS
  have hSc : IsClosed S :=
    h.continuousOn_infected.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  obtain ⟨t₁, ht₁, hyt₁⟩ :=
    h.exists_capacity_lt ha hγ hb_pos hb_diff hb_mono hybar hR hsum h0
  have hSne : S.Nonempty := ⟨t₁, ht₁, hyt₁.le⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  set ts := sInf S with htsdef
  have hts : ts ∈ S := hSc.csInf_mem hSne hSbdd
  have hlt : ∀ t ∈ Ico 0 ts, y t < ybar := fun t ht => by
    by_contra hc
    push Not at hc
    exact not_le.2 ht.2 (csInf_le hSbdd ⟨ht.1, hc⟩)
  have hyts : y ts = ybar := by
    refine le_antisymm ?_ hts.2
    rcases eq_or_lt_of_le hts.1 with h0' | hpos
    · rw [← h0']; exact hyb0
    · have htend : Tendsto y (𝓝[<] ts) (𝓝 (y ts)) :=
        ((h.continuousOn_infected ts hts.1).continuousAt (Ici_mem_nhds hpos)).tendsto.mono_left
          nhdsWithin_le_nhds
      exact le_of_tendsto htend (Filter.mem_of_superset (Ico_mem_nhdsLT hpos)
        fun t ht => (hlt t ht).le)
  -- The capacity is reached no later than the peak, where `R ≥ 1`.
  obtain ⟨th, hthpos, hrth, hgt, -, hdec⟩ :=
    h.exists_peak_time ha hγ hb_pos hb_diff hb_mono hy0p hz0 hsum hr0
  have htsth : ts ≤ th := by
    by_contra hc
    push Not at hc
    have h1 := hlt th ⟨hthpos.le, hc⟩
    have h2 := hdec.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hc.le) hc.le
    linarith
  have hrts : 1 ≤ reproductionNumber b a γ (x ts) (y ts) := by
    rcases eq_or_lt_of_le htsth with he | hlt'
    · rw [he, hrth]
    · exact (hgt ts ⟨hts.1, hlt'⟩).le
  have hG : 0 < γ * (1 + a * ybar) := by have := hybar.1; positivity
  have hfts : γ * (1 + a * ybar) ≤ x ts * b (x ts) := by
    simp only [reproductionNumber, hyts] at hrts
    rwa [one_le_div hG] at hrts
  have hxtsI := (h ts hts.1).1
  have hxbarI : xbar ∈ Icc (0 : ℝ) 1 := ⟨hxbarpos.le, by
    have := (threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR).2.2.1.2
    linarith [hybar.1]⟩
  have hxts_ge : xbar ≤ x ts := by
    by_contra hc
    push Not at hc
    have := strictMonoOn_mul_rate hb_pos hb_mono hxtsI hxbarI hc
    simp only at this
    linarith
  have hψts : invariant b a γ (x ts) ybar = invariant b a γ (x 0) (y 0) := by
    rw [← hyts]
    exact h.invariant_eq ha hb_pos hb_diff hy0p.le hx0pos (by linarith) hts.1
  have hxts_gt : xbar < x ts := lt_of_le_of_ne hxts_ge fun he => by
    rw [← he] at hψts
    linarith
  have hxts_le : x ts ≤ 1 - ybar := by
    obtain ⟨-, -, hz, hs⟩ := h.mem_simplex hγ hb hy0p.le hz0 hsum hts.1
    linarith
  have hmem : x ts ∈ Ioc xbar (1 - ybar) := ⟨hxts_gt, hxts_le⟩
  have hsub : Ioc xbar (1 - ybar) ⊆ Icc xbar 1 := fun s hs =>
    ⟨hs.1.le, hs.2.trans (by linarith [hybar.1])⟩
  have hinj : InjOn (fun s => invariant b a γ s ybar) (Ioc xbar (1 - ybar)) :=
    (strictMonoOn_invariant_threshold ha hγ hb_pos hb_diff hb_mono hybar hR).injOn.mono hsub
  have hcap : susceptibleAtCapacity b a γ ybar (x 0) (y 0) = x ts := by
    simp only [susceptibleAtCapacity]
    rw [← hψts]
    exact hinj.leftInvOn_invFunOn hmem
  exact ⟨ts, hts.1, hyts, hlt, hcap.symm, hcap ▸ hmem⟩

end IsSolution

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
