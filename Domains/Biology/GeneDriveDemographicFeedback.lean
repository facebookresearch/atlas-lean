/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv


/-!
# Gene-drive demographic feedback

For intrinsic growth `r > 0` and fitness cost `0 < s < 1`, the classical nonnegative drive and
wild-type density solutions on `t > 0` transform into frequency and total-density solutions
wherever total density is positive. A homogeneous fixation solution continuous on `[0, ∞)`,
with positive initial value and satisfying the equation on `t > 0`, converges to the nonnegative
fixation density, including at and below the eradication threshold. Selection factors into three
roots and is bistable when `s > 1/2`, at every density with positive per-capita birth rate.

Source: L. Girardin and F. Débarre, "Demographic feedbacks can hamper the spatial spread of a
gene drive", J. Math. Biol. 83 (2021), Section 1.6, Systems (9) and (10),
https://doi.org/10.1007/s00285-021-01702-2.
-/

@[expose] public section

namespace WantedExt.Biology.GeneDriveDemographicFeedbackWanted

open Filter Topology

/-- Wild-type per-capita birth rate `r * (1 - n) + 1` at total population density `n`. -/
def birthRate (r n : ℝ) : ℝ := r * (1 - n) + 1

/-- Drive-density reaction `D * ((1 - s) * (1 + O / (D + O)) * birthRate r (D + O) - 1)`, with
fitness cost `s` and death rate one. -/
noncomputable def driveReaction (r s D O : ℝ) : ℝ :=
  D * ((1 - s) * (1 + O / (D + O)) * birthRate r (D + O) - 1)

/-- Wild-type-density reaction `O * (O / (D + O) * birthRate r (D + O) - 1)`, with death rate
one. -/
noncomputable def wildReaction (r D O : ℝ) : ℝ :=
  O * (O / (D + O) * birthRate r (D + O) - 1)

/-- Total density of drive and wild-type individuals. -/
def totalDensity (D O : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := D t x + O t x

/-- Drive frequency `D t x / (D t x + O t x)`, the share of drive individuals in the total
density; biologically meaningful wherever total density is positive. -/
noncomputable def driveFrequency (D O : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  D t x / totalDensity D O t x

/-- For every `t > 0` and every `x`: `D` and `O` are nonnegative and twice differentiable in
`x`, and `∂ₜD = ∂ₓₓD + driveReaction r s D O`, `∂ₜO = ∂ₓₓO + wildReaction r D O`. -/
def IsDensitySolution (r s : ℝ) (D O : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x,
    0 ≤ D t x ∧ 0 ≤ O t x ∧
    DifferentiableAt ℝ (D t) x ∧ DifferentiableAt ℝ (deriv (D t)) x ∧
    DifferentiableAt ℝ (O t) x ∧ DifferentiableAt ℝ (deriv (O t)) x ∧
    HasDerivAt (fun u => D u x)
      (deriv (deriv (D t)) x + driveReaction r s (D t x) (O t x)) t ∧
    HasDerivAt (fun u => O u x)
      (deriv (deriv (O t)) x + wildReaction r (D t x) (O t x)) t

/-- For every `t > 0` and every `x` with `n t x > 0`: `0 ≤ p ≤ 1`, `p` and `n` are twice
differentiable in `x`,
`∂ₜp = ∂ₓₓp + 2 ∂ₓ(log n) ∂ₓp + birthRate r n * s * p * (1 - p) * (p - (2 * s - 1) / s)` and
`∂ₜn = ∂ₓₓn + n * ((1 - s + s * (1 - p) ^ 2) * birthRate r n - 1)`. -/
def IsFrequencySolution (r s : ℝ) (p n : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x, 0 < n t x →
    0 ≤ p t x ∧ p t x ≤ 1 ∧
    DifferentiableAt ℝ (p t) x ∧ DifferentiableAt ℝ (deriv (p t)) x ∧
    DifferentiableAt ℝ (n t) x ∧ DifferentiableAt ℝ (deriv (n t)) x ∧
    HasDerivAt (fun u => p u x)
      (deriv (deriv (p t)) x +
        2 * deriv (fun y => Real.log (n t y)) x * deriv (p t) x +
        birthRate r (n t x) * s * p t x * (1 - p t x) *
          (p t x - (2 * s - 1) / s)) t ∧
    HasDerivAt (fun u => n u x)
      (deriv (deriv (n t)) x +
        n t x * ((1 - s + s * (1 - p t x) ^ 2) * birthRate r (n t x) - 1)) t

/-- Frequency selection per unit birth rate, obtained from the difference between the drive
birth factor `(1 - s) * (2 - p)` and the wild-type birth factor `1 - p`. -/
def selection (s p : ℝ) : ℝ := p * (1 - p) * ((1 - s) * (2 - p) - (1 - p))

private lemma quotient_second (f g : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : ℝ) (hf₂ : DifferentiableAt ℝ (deriv f) x)
    (hg₂ : DifferentiableAt ℝ (deriv g) x) (hx : g x ≠ 0) :
    DifferentiableAt ℝ (deriv (fun y => f y / g y)) x ∧
      deriv (deriv (fun y => f y / g y)) x =
        deriv (deriv f) x / g x - f x * deriv (deriv g) x / g x ^ 2 -
          2 * (deriv g x / g x) * deriv (fun y => f y / g y) x := by
  have heq : deriv (fun y => f y / g y) =ᶠ[𝓝 x]
      (fun y => (deriv f y * g y - f y * deriv g y) / g y ^ 2) := by
    filter_upwards [(hg x).continuousAt.eventually_ne hx] with y hy
    exact (hf y).hasDerivAt.div (hg y).hasDerivAt hy |>.deriv
  have hnum := (hf₂.hasDerivAt.mul (hg x).hasDerivAt).sub
    ((hf x).hasDerivAt.mul hg₂.hasDerivAt)
  have hden := (hg x).hasDerivAt.pow 2
  have hq := (hnum.div hden (pow_ne_zero 2 hx)).congr_of_eventuallyEq heq
  refine ⟨hq.differentiableAt, ?_⟩
  rw [hq.deriv, ((hf x).hasDerivAt.fun_div (hg x).hasDerivAt hx).deriv]
  norm_num only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private lemma density_transform (r s : ℝ) (hs : 0 < s)
    (D O : ℝ → ℝ → ℝ) (hd : IsDensitySolution r s D O) :
    IsFrequencySolution r s (driveFrequency D O) (totalDensity D O) := by
  intro t ht x hn
  obtain ⟨hD₀, hO₀, hD, hD₂, hO, hO₂, hDt, hOt⟩ := hd t ht x
  have hDa : Differentiable ℝ (D t) := fun y => (hd t ht y).2.2.1
  have hOa : Differentiable ℝ (O t) := fun y => (hd t ht y).2.2.2.2.1
  have hna : Differentiable ℝ (totalDensity D O t) := hDa.add hOa
  have hn' : deriv (totalDensity D O t) = fun y => deriv (D t) y + deriv (O t) y :=
    funext fun y => ((hDa y).hasDerivAt.add (hOa y).hasDerivAt).deriv
  have hn₂ : DifferentiableAt ℝ (deriv (totalDensity D O t)) x := by
    rw [hn']
    exact hD₂.add hO₂
  have hn'' : deriv (deriv (totalDensity D O t)) x =
      deriv (deriv (D t)) x + deriv (deriv (O t)) x := by
    rw [hn']
    exact (hD₂.hasDerivAt.add hO₂.hasDerivAt).deriv
  have hp₂ := quotient_second (D t) (totalDensity D O t) hDa hna x hD₂ hn₂ hn.ne'
  change DifferentiableAt ℝ (deriv (driveFrequency D O t)) x ∧
    deriv (deriv (driveFrequency D O t)) x =
      deriv (deriv (D t)) x / totalDensity D O t x -
        D t x * deriv (deriv (totalDensity D O t)) x / totalDensity D O t x ^ 2 -
          2 * (deriv (totalDensity D O t) x / totalDensity D O t x) *
            deriv (driveFrequency D O t) x at hp₂
  have hp' : deriv (driveFrequency D O t) x =
      (deriv (D t) x * totalDensity D O t x -
        D t x * deriv (totalDensity D O t) x) / totalDensity D O t x ^ 2 :=
    (hD.hasDerivAt.div (hna x).hasDerivAt hn.ne').deriv
  have hl : deriv (fun y => Real.log (totalDensity D O t y)) x =
      deriv (totalDensity D O t) x / totalDensity D O t x :=
    ((hna x).hasDerivAt.log hn.ne').deriv
  refine ⟨div_nonneg hD₀ hn.le, (div_le_one hn).2 (by
    change D t x ≤ D t x + O t x
    linarith), hD.div (hna x) hn.ne', hp₂.1, hna x, hn₂, ?_, ?_⟩
  · refine (hDt.div (hDt.add hOt) hn.ne').congr_deriv ?_
    rw [hp₂.2, hp', hl, hn'', hn']
    dsimp [driveReaction, wildReaction, driveFrequency, totalDensity]
    have hne : D t x + O t x ≠ 0 := hn.ne'
    field_simp [hne, hs.ne']
    ring
  · refine (hDt.add hOt).congr_deriv ?_
    rw [hn'']
    dsimp [driveReaction, wildReaction, driveFrequency, totalDensity]
    have hne : D t x + O t x ≠ 0 := hn.ne'
    field_simp [hne]
    ring

private lemma fixation_limit (r s : ℝ) (hr : 0 < r) (hs₁ : s < 1)
    (u : ℝ → ℝ) (hc : ContinuousOn u (Set.Ici 0)) (hu : 0 < u 0)
    (hd : ∀ t, 0 < t → HasDerivAt u (driveReaction r s (u t) 0) t) :
    Tendsto u atTop (𝓝 (max 0 (1 - s / (r * (1 - s))))) ∧
      (r < s / (1 - s) → Tendsto u atTop (𝓝 0)) := by
  let b := r * (1 - s)
  let k := 1 - s / b
  let F := fun y : ℝ => b * y * (k - y)
  have hb : 0 < b := mul_pos hr (sub_pos.2 hs₁)
  have hF : LocallyLipschitz F := by
    have h : ContDiff ℝ 1 F := by dsimp [F]; fun_prop
    exact h.locallyLipschitz
  have hreaction (y : ℝ) : driveReaction r s y 0 = F y := by
    simp only [driveReaction, birthRate, zero_div, add_zero, mul_one]
    dsimp [F, k, b]
    field_simp
    ring
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hc 0 (by simp)) (u 0) hu
  let z := δ / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have huz : 0 < u z := by
    have h := hclose (show z ∈ Set.Ici (0 : ℝ) from hz.le)
      (show dist z 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hz]
        dsimp [z]
        linarith)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have hx : IsIntegralCurveOn (fun t => u (t + z)) (fun _ => F) (Set.Ici 0) := by
    intro t ht
    have h := (hd (t + z) (by linarith [show 0 ≤ t from ht])).comp t ((hasDerivAt_id t).add_const z)
    simpa only [mul_one, hreaction, Function.comp_def, id_eq] using h.hasDerivWithinAt
  have hFe : F (max 0 k) = 0 := by
    by_cases hk : 0 ≤ k
    · simp [max_eq_right hk, F]
    · simp [max_eq_left (le_of_not_ge hk), F]
  have hlim : Tendsto (fun t => u (t + z)) atTop (𝓝 (max 0 k)) := by
    by_cases hxk : u (0 + z) ≤ max 0 k
    · refine (MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ico_pos hF hx hxk hFe ?_).2.2
      intro y hy
      have hy₀ : 0 < y := huz.trans_le (by simpa only [zero_add] using hy.1)
      have hk : 0 ≤ k := by
        by_contra hk
        rw [max_eq_left (le_of_not_ge hk)] at hy
        linarith [hy.2]
      rw [max_eq_right hk] at hy
      exact mul_pos (mul_pos hb hy₀) (sub_pos.2 hy.2)
    · refine (MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ioc_neg hF hx
        (le_of_not_ge hxk) hFe ?_).2.2
      intro y hy
      have hy₀ : 0 < y := (le_max_left 0 k).trans_lt hy.1
      have hky : k < y := (le_max_right 0 k).trans_lt hy.1
      exact mul_neg_of_pos_of_neg (mul_pos hb hy₀) (sub_neg.2 hky)
  have hlimu : Tendsto u atTop (𝓝 (max 0 k)) := by
    have h := hlim.comp (tendsto_atTop_add_const_right _ (-z) tendsto_id)
    simpa only [Function.comp_def, neg_add_cancel_right, id_eq] using h
  refine ⟨hlimu, fun hsub => ?_⟩
  have hbs : b < s := (lt_div_iff₀ (sub_pos.2 hs₁)).1 hsub
  have hk : k ≤ 0 := by
    dsimp [k]
    have h := (one_le_div hb).2 hbs.le
    linarith
  simpa only [max_eq_left hk] using hlimu

private lemma selection_factor (s : ℝ) (hs : s ≠ 0) (p : ℝ) :
    selection s p = s * p * (1 - p) * (p - (2 * s - 1) / s) := by
  unfold selection
  field_simp
  ring

private lemma reaction_deriv (s B p : ℝ) :
    deriv (fun y => B * selection s y) p =
      B * ((1 - 2 * p) * ((1 - s) * (2 - p) - (1 - p)) + p * (1 - p) * s) := by
  have h := hasDerivAt_id p
  have hsel := (h.mul (h.const_sub 1)).mul
    (((h.const_sub 2).const_mul (1 - s)).sub (h.const_sub 1))
  convert (hsel.const_mul B).deriv using 1 <;> dsimp [selection]
  ring

/-- The gene-drive model with demographic feedback: the density equations transform to the
frequency-density equations; at spatially homogeneous drive fixation, every positive initial
population converges to `max 0 (1 - s / (r * (1 - s)))`, and it tends to zero when
`r < s / (1 - s)`. For `s > 1/2`, frequency selection is bistable with threshold `(2*s - 1)/s`:
its only equilibria on `[0,1]` are zero, the threshold, and one, with negative selection below
the threshold, positive selection above it, stable endpoints, and an unstable threshold.

The change of variables is asserted only where total density is positive, using classical
solutions on `t > 0`. The fixation limit refers to the spatially homogeneous equation with a
continuous, positive initial population, rather than claiming unconditional monotone decrease.
Bistability is stated for the full frequency reaction at each density with positive per-capita
birth rate, including selection per unit birth rate at total density one.

Source: L. Girardin and F. Débarre, "Demographic feedbacks can hamper the spatial spread of a
gene drive", J. Math. Biol. 83 (2021), Section 1.6, Systems (9) and (10),
https://doi.org/10.1007/s00285-021-01702-2. -/
public theorem geneDrive_demographicFeedback (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hs₁ : s < 1) :
    (∀ D O : ℝ → ℝ → ℝ, IsDensitySolution r s D O →
      IsFrequencySolution r s (driveFrequency D O) (totalDensity D O)) ∧
    (∀ u : ℝ → ℝ, ContinuousOn u (Set.Ici 0) → 0 < u 0 →
      (∀ t, 0 < t → HasDerivAt u (driveReaction r s (u t) 0) t) →
      Tendsto u atTop (𝓝 (max 0 (1 - s / (r * (1 - s))))) ∧
      (r < s / (1 - s) → Tendsto u atTop (𝓝 0))) ∧
    (∀ p : ℝ, selection s p = s * p * (1 - p) * (p - (2 * s - 1) / s)) ∧
    ((1 / 2 : ℝ) < s →
      0 < (2 * s - 1) / s ∧ (2 * s - 1) / s < 1 ∧
      (∀ n : ℝ, 0 < birthRate r n →
        (∀ p ∈ Set.Icc (0 : ℝ) 1, birthRate r n * selection s p = 0 ↔
          p = 0 ∨ p = (2 * s - 1) / s ∨ p = 1) ∧
        (∀ p ∈ Set.Ioo (0 : ℝ) ((2 * s - 1) / s),
          birthRate r n * selection s p < 0) ∧
        (∀ p ∈ Set.Ioo ((2 * s - 1) / s) 1, 0 < birthRate r n * selection s p) ∧
        deriv (fun p => birthRate r n * selection s p) 0 < 0 ∧
        deriv (fun p => birthRate r n * selection s p) 1 < 0 ∧
        0 < deriv (fun p => birthRate r n * selection s p) ((2 * s - 1) / s)))
 := by
  refine ⟨density_transform r s hs, fixation_limit r s hr hs₁, selection_factor s hs.ne', ?_⟩
  intro hhalf
  have hθ₀ : 0 < (2 * s - 1) / s := div_pos (by linarith) hs
  have hθ₁ : (2 * s - 1) / s < 1 := (div_lt_one hs).2 (by linarith)
  refine ⟨hθ₀, hθ₁, ?_⟩
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _hp
    constructor
    · intro heq
      rw [selection_factor s hs.ne'] at heq
      simp only [mul_eq_zero, hn.ne', hs.ne', false_or, sub_eq_zero] at heq
      rcases heq with (h₀ | h₁) | hθ
      · exact Or.inl h₀
      · exact Or.inr (Or.inr h₁.symm)
      · exact Or.inr (Or.inl hθ)
    · rintro (h₀ | hθ | h₁)
      · rw [h₀]; simp [selection]
      · rw [hθ, selection_factor s hs.ne', sub_self, mul_zero, mul_zero]
      · rw [h₁]; simp [selection]
  · intro p hp
    rw [selection_factor s hs.ne']
    exact mul_neg_of_pos_of_neg hn (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hs hp.1) (sub_pos.2 (hp.2.trans hθ₁))) (sub_neg.2 hp.2))
  · intro p hp
    rw [selection_factor s hs.ne']
    exact mul_pos hn (mul_pos (mul_pos (mul_pos hs (hθ₀.trans hp.1))
      (sub_pos.2 hp.2)) (sub_pos.2 hp.1))
  · rw [reaction_deriv]
    norm_num
    exact mul_neg_of_pos_of_neg hn (by linarith)
  · rw [reaction_deriv]
    norm_num
    exact mul_neg_of_pos_of_neg hn (by linarith)
  · have hθ : (1 - s) * (2 - (2 * s - 1) / s) -
        (1 - (2 * s - 1) / s) = 0 := by
      field_simp
      ring
    rw [reaction_deriv, hθ, mul_zero, zero_add]
    exact mul_pos hn (mul_pos (mul_pos hθ₀ (sub_pos.2 hθ₁)) hs)

end WantedExt.Biology.GeneDriveDemographicFeedbackWanted
