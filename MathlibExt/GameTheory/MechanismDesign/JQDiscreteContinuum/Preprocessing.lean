/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetBounds
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions

/-! # Constraint slack of the preprocessed instance (JQ §5.1–5.2)

Algorithm 1 (MAIN) of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763v1, §5.1) takes a precision
`ε ∈ (0, 1)` and a feasible instance of Program (P1), dilates its virtual-value distributions by
`1 + ε` and cuts them at `u* = R⁻¹(ε)`, and then sets

`δ*`, half the infimum of `R(p) - Ψ*(p)` over `p ∈ (1, u*]` (the paper writes a minimum),
`γ* = R⁻¹(δ*)` and `∆* = (v* - 1) / (3 γ*²) · κ* · δ*`,

where `R(p) = p ln(p² / (p² - 1))`, `Ψ*(p)` is the total potential of the dilated and cut discrete
instance, `v*` is the smallest of its monopoly prices `v*ᵢ` and `κ* = ∏ (1 - q*ᵢ)` for its monopoly
quantiles `q*ᵢ`. The hybrid instance `Cont(γ*) ∪ {F*ᵢ}` adds a continuum of triangular buyers
whose potential at a price `p > 1` is `R(max p γ*)`.

Here `Ψ` is an arbitrary real function in the role of `Ψ*`. The statements use only these
premises, which the paper derives from (P1)-feasibility of the input instance and which are not
proved here:

* inequality (31) of Appendix E.1: `Ψ(p) ≤ R((1 + ε) p)` for every `p ∈ (1, u*]`;
* `Ψ(u*) ≥ 0` (potentials are nonnegative), for the upper bound on `δ*` and for feasibility;
* `Ψ(p) = 0` for `p > u*` (the cut), for feasibility above `u*`.

The paper writes `δ*` with a minimum. `slackParam` uses the infimum over `(1, u*]`, which need not
be attained, and the bounds below hold for the infimum. In the tests, the potential of a
triangular law with left-continuous CDF `F(p) = P[v < p]` (the paper's convention, under which a
tie buys) attains it at the atom; an abstract potential that is cut just below the atom has the
same infimum, approached from the left and not attained.

## Main results

* `slackParam_ge`, `slackParam_le`: `ε²/16 ≤ δ* ≤ ε/2` (part of Lemma 13, which states
  `ε²/32 ≤ δ*`).
* `uStar_lt_gammaStar`, `gammaStar_le`: `u* < γ*`, `γ* ≤ 1 + 16/ε²` and `γ* ≤ 33/ε²`
  (part of Lemma 13).
* `hybrid_slack`: inequality (1), `R(γ*) + Ψ(p) ≤ R(p) - δ*` for `p ∈ (1, u*]`.
* `hybrid_feasible`: constraint (C2) for the hybrid instance, `R(max p γ*) + Ψ(p) ≤ R(p)` for
  every `p > 1`.
* `stepSize_pos`, `stepSize_lt`: `0 < ∆* < δ*`, given `1 < v* ≤ γ*` and `0 < κ* ≤ 1` as premises
  (part of Lemma 13; the bounds on `v*` and `κ*` are not proved here).
* `one_sub_prod_le_sum_one_sub`: `1 - ∏ zᵢ ≤ ∑ (1 - zᵢ)` on `[0, 1]`, used for the objective
  bounds of `JQDiscreteContinuum.NearOptimality`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant

section Lemma13

variable {ε : ℝ}

/-- `R p ≤ 1 / (p - 1)` for `p > 1`, from `R p ≤ p / (p² - 1)` (`alaeiV_le`). -/
private theorem R_le_inv_sub_one {p : ℝ} (hp : 1 < p) : R p ≤ 1 / (p - 1) := by
  refine (ExAnteRelaxation.alaeiV_le hp).trans ?_
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

/-- `u* = R⁻¹(ε)` satisfies `1/ε ≤ u* ≤ 1/ε + 1 ≤ 2/ε` (JQ (29)). -/
private theorem uStar_bounds (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 / ε ≤ Rinv ε ∧ Rinv ε ≤ 1 / ε + 1 ∧ Rinv ε ≤ 2 / ε := by
  have hu := one_lt_Rinv hε0
  have hR := R_Rinv hε0
  have h1 := inv_le_R hu
  have h2 := R_le_inv_sub_one hu
  rw [hR] at h1 h2
  have hu0 : 0 < Rinv ε := by linarith
  have hu1 : 0 < Rinv ε - 1 := by linarith
  rw [div_le_iff₀ hu0] at h1
  rw [le_div_iff₀ hu1] at h2
  have g1 : 1 / ε ≤ Rinv ε := by rw [div_le_iff₀ hε0]; linarith
  have g2 : Rinv ε - 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have g3 : 1 / ε + 1 ≤ 2 / ε := by
    rw [div_add_one hε0.ne', div_le_div_iff_of_pos_right hε0]
    linarith
  exact ⟨g1, by linarith, by linarith⟩

/-- The constraint slack created by dilating prices by `1 + ε`: if `Ψ(p) ≤ R((1 + ε) p)` on
`(1, u*]`, then `R(p) - Ψ(p) ≥ ε²/8` there. -/
private theorem sq_div_eight_le_R_sub (hε0 : 0 < ε) (hε1 : ε < 1) {Ψ : ℝ → ℝ}
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) {p : ℝ} (hp : p ∈ Ioc 1 (Rinv ε)) :
    ε ^ 2 / 8 ≤ R p - Ψ p := by
  obtain ⟨-, -, hu2⟩ := uStar_bounds hε0 hε1
  have hp1 : 1 < p := hp.1
  have hp0 : 0 < p := by linarith
  have hd := sub_div_sq_le_R_sub hp1 (show p ≤ (1 + ε) * p by nlinarith)
  have hΨp := hΨ p hp
  have e : ((1 + ε) * p - p) / ((1 + ε) * p) ^ 2 = ε / ((1 + ε) ^ 2 * p) := by
    field_simp
    ring
  rw [e] at hd
  have hsq : (1 + ε) ^ 2 ≤ 4 := by nlinarith
  have h4 : ε / (4 * p) ≤ ε / ((1 + ε) ^ 2 * p) :=
    div_le_div_of_nonneg_left hε0.le (by positivity) (mul_le_mul_of_nonneg_right hsq hp0.le)
  have hpu : p ≤ 2 / ε := hp.2.trans hu2
  have h8 : ε ^ 2 / 8 ≤ ε / (4 * p) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ hε0] at hpu
    nlinarith
  linarith

/-- **Slack parameter of the discrete instance.** `slackParam ε Ψ` is half the real `sInf` of
`R(p) - Ψ(p)` for `p ∈ (1, u*]`, where `u* = R⁻¹(ε)`. Under `0 < ε < 1` and the price bound
`Ψ(p) ≤ R((1 + ε) p)` on this interval, the set is nonempty and bounded below. The definition
does not assert that any price realizes the infimum. Outside this setting, the real `sInf` is
zero for an empty set or a set unbounded below.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.1, Algorithm 1, line 4. The paper
uses the minimum slack of its preprocessed instance; here `Ψ` is a real function. -/
noncomputable def slackParam (ε : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  (1 / 2) * sInf ((fun p => R p - Ψ p) '' Ioc 1 (Rinv ε))

variable {Ψ : ℝ → ℝ}

private lemma slack_nonempty (hε0 : 0 < ε) :
    ((fun p => R p - Ψ p) '' Ioc 1 (Rinv ε)).Nonempty :=
  ⟨_, ⟨Rinv ε, ⟨one_lt_Rinv hε0, le_rfl⟩, rfl⟩⟩

private lemma slack_bddBelow (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) :
    BddBelow ((fun p => R p - Ψ p) '' Ioc 1 (Rinv ε)) :=
  ⟨ε ^ 2 / 8, by rintro _ ⟨p, hp, rfl⟩; exact sq_div_eight_le_R_sub hε0 hε1 hΨ hp⟩

/-- **Lower bound on the slack.** Let `0 < ε < 1` and `u* = R⁻¹(ε)`. If `Ψ(p) ≤ R((1 + ε) p)` for
every `p ∈ (1, u*]`, then `ε²/16 ≤ δ*`, where `δ* = slackParam ε Ψ`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 13 (§5.1, proof in Appendix E.1), which states `ε²/32 ≤ δ*` and derives
the premise as inequality (31) from feasibility of the input instance. -/
theorem slackParam_ge (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) : ε ^ 2 / 16 ≤ slackParam ε Ψ := by
  have := le_csInf (slack_nonempty (Ψ := Ψ) hε0) (by
    rintro _ ⟨p, hp, rfl⟩; exact sq_div_eight_le_R_sub hε0 hε1 hΨ hp)
  unfold slackParam
  linarith

/-- On `(1, u*]`, `δ* + Ψ(p) ≤ R(p) - δ*`. -/
private theorem slack_add_le (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) {p : ℝ} (hp : p ∈ Ioc 1 (Rinv ε)) :
    slackParam ε Ψ + Ψ p ≤ R p - slackParam ε Ψ := by
  have := csInf_le (slack_bddBelow hε0 hε1 hΨ) ⟨p, hp, rfl⟩
  unfold slackParam
  linarith

/-- **Upper bound on the slack.** Let `0 < ε < 1` and `u* = R⁻¹(ε)`. If `Ψ(p) ≤ R((1 + ε) p)` for
every `p ∈ (1, u*]` and `Ψ(u*) ≥ 0`, then `δ* ≤ ε/2`. Without `Ψ(u*) ≥ 0` this can fail: for
`ε = 1/2` and `Ψ ≡ -1`, `δ* = 3/4`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 13 (§5.1, proof in Appendix E.1), where potentials are nonnegative. -/
theorem slackParam_le (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) (hΨ0 : 0 ≤ Ψ (Rinv ε)) :
    slackParam ε Ψ ≤ ε / 2 := by
  have := csInf_le (slack_bddBelow hε0 hε1 hΨ) ⟨Rinv ε, ⟨one_lt_Rinv hε0, le_rfl⟩, rfl⟩
  simp only [R_Rinv hε0] at this
  unfold slackParam
  linarith

/-- **The continuum lies above the cut.** Let `0 < ε < 1`, `u* = R⁻¹(ε)` and
`δ* = slackParam ε Ψ`. If `Ψ(p) ≤ R((1 + ε) p)` on `(1, u*]` and `Ψ(u*) ≥ 0`, then the
continuum threshold `γ* = R⁻¹(δ*)` is strictly greater than `u*`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 13 (§5.1, proof in Appendix E.1), which states `u* ≤ γ*`. -/
theorem uStar_lt_gammaStar (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) (hΨ0 : 0 ≤ Ψ (Rinv ε)) :
    Rinv ε < Rinv (slackParam ε Ψ) := by
  have h1 := slackParam_ge hε0 hε1 hΨ
  have h2 := slackParam_le hε0 hε1 hΨ hΨ0
  exact Rinv_lt_Rinv (lt_of_lt_of_le (by positivity) h1) (by linarith)

/-- **The continuum threshold is bounded.** Let `0 < ε < 1`. If `Ψ(p) ≤ R((1 + ε) p)` for every
`p ∈ (1, R⁻¹(ε)]`, then `γ* = R⁻¹(δ*)` satisfies both `γ* ≤ 1 + 16/ε²` and `γ* ≤ 33/ε²`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 13 (§5.1, proof in Appendix E.1), which states `γ* ≤ 33/ε²`. -/
theorem gammaStar_le (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) :
    Rinv (slackParam ε Ψ) ≤ 1 + 16 / ε ^ 2 ∧ Rinv (slackParam ε Ψ) ≤ 33 / ε ^ 2 := by
  have hδ := slackParam_ge hε0 hε1 hΨ
  have hδ0 : 0 < slackParam ε Ψ := lt_of_lt_of_le (by positivity) hδ
  have hγ := one_lt_Rinv hδ0
  have h := R_le_inv_sub_one hγ
  rw [R_Rinv hδ0] at h
  have hγ1 : 0 < Rinv (slackParam ε Ψ) - 1 := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hle : Rinv (slackParam ε Ψ) - 1 ≤ 16 / ε ^ 2 := by
    rw [le_div_iff₀ hγ1] at h
    rw [le_div_iff₀ hε2]
    nlinarith
  have h1 : 1 ≤ 17 / ε ^ 2 - 16 / ε ^ 2 := by
    rw [← sub_div, show (17 : ℝ) - 16 = 1 by norm_num, le_div_iff₀ hε2]
    nlinarith
  refine ⟨by linarith, ?_⟩
  have : 17 / ε ^ 2 ≤ 33 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) hε2.le
  linarith

/-- **Inequality (1): slack of the hybrid instance below the cut.** Let `0 < ε < 1` and
`u* = R⁻¹(ε)`. If `Ψ(p) ≤ R((1 + ε) p)` for every `p ∈ (1, u*]`, then for each such `p` the
continuum `Cont(γ*)` and the discrete component together leave slack `δ*`:
`R(γ*) + Ψ(p) ≤ R(p) - δ*`, where `γ* = R⁻¹(δ*)`, so that `R(γ*) = δ*`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §5.2, Feasibility, Case II and inequality (1). -/
theorem hybrid_slack (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) {p : ℝ} (hp : p ∈ Ioc 1 (Rinv ε)) :
    R (Rinv (slackParam ε Ψ)) + Ψ p ≤ R p - slackParam ε Ψ := by
  have hδ0 : 0 < slackParam ε Ψ := lt_of_lt_of_le (by positivity) (slackParam_ge hε0 hε1 hΨ)
  rw [R_Rinv hδ0]
  exact slack_add_le hε0 hε1 hΨ hp

/-- **Constraint (C2) for the hybrid instance.** Let `0 < ε < 1` and `u* = R⁻¹(ε)`. Suppose
`Ψ(p) ≤ R((1 + ε) p)` for every `p ∈ (1, u*]`, `Ψ(u*) ≥ 0`, and `Ψ(p) = 0` for every `p > u*`.
Then for every price `p > 1` the continuum `Cont(γ*)`, whose potential at `p` is `R(max p γ*)`,
and the discrete component satisfy `R(max p γ*) + Ψ(p) ≤ R(p)`. Without the cut (`Ψ = 0` above
`u*`) this can fail above `u*`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §5.2, Feasibility, Cases I and II. -/
theorem hybrid_feasible (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΨ : ∀ p ∈ Ioc 1 (Rinv ε), Ψ p ≤ R ((1 + ε) * p)) (hΨ0 : 0 ≤ Ψ (Rinv ε))
    (hΨtop : ∀ p, Rinv ε < p → Ψ p = 0) {p : ℝ} (hp : 1 < p) :
    R (max p (Rinv (slackParam ε Ψ))) + Ψ p ≤ R p := by
  have hδ0 : 0 < slackParam ε Ψ := lt_of_lt_of_le (by positivity) (slackParam_ge hε0 hε1 hΨ)
  rcases le_or_gt p (Rinv ε) with h | h
  · have hlt := uStar_lt_gammaStar hε0 hε1 hΨ hΨ0
    rw [max_eq_right (h.trans hlt.le)]
    have := hybrid_slack hε0 hε1 hΨ ⟨hp, h⟩
    linarith
  · rw [hΨtop p h, add_zero]
    exact strictAntiOn_R.antitoneOn hp (hp.trans_le (le_max_left _ _)) (le_max_left _ _)

end Lemma13

/-! ### The step size `∆*` -/

/-- **The step size is positive.** For `v > 1`, `γ > 0`, `κ > 0` and `δ > 0`, the step size
`∆ = (v - 1)/(3 γ²) · κ · δ` of Algorithm 1, line 6, is positive.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 13 (§5.1, proof in Appendix E.1), the step-size part, where
`v = v* > 1` and `κ = κ* > 0` are proved for the instance. -/
theorem stepSize_pos {v γ κ δ : ℝ} (hv : 1 < v) (hγ : 0 < γ) (hκ : 0 < κ) (hδ : 0 < δ) :
    0 < (v - 1) / (3 * γ ^ 2) * κ * δ := by
  have : 0 < v - 1 := by linarith
  positivity

/-- **The step size is below the slack.** For `1 < v ≤ γ`, `κ ≤ 1` and `δ > 0`, the step size
`(v - 1)/(3 γ²) · κ · δ` is strictly less than `δ`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 13 (§5.1, proof in Appendix E.1), the step-size part, with `v = v*`,
`γ = γ*`, `κ = κ*` and `δ = δ*`. -/
theorem stepSize_lt {v γ κ δ : ℝ} (hv : 1 < v) (hvγ : v ≤ γ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) : (v - 1) / (3 * γ ^ 2) * κ * δ < δ := by
  have hγ : 1 < γ := hv.trans_le hvγ
  have hfrac : (v - 1) / (3 * γ ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h0 : 0 ≤ (v - 1) / (3 * γ ^ 2) := div_nonneg (by linarith) (by positivity)
  calc (v - 1) / (3 * γ ^ 2) * κ * δ ≤ (v - 1) / (3 * γ ^ 2) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ.le
        exact mul_le_of_le_one_right h0 hκ1
    _ < 1 * δ := mul_lt_mul_of_pos_right hfrac hδ
    _ = δ := one_mul δ

/-! ### A product inequality -/

/-- **One minus a product of numbers in `[0, 1]`.** For a finite family `zᵢ ∈ [0, 1]`,
`1 - ∏ zᵢ ≤ ∑ (1 - zᵢ)`. For independent draws, the product is the probability of the joint
event when each `zᵢ` is its marginal event probability. Its complement is “some value is at
least `x`” if `zᵢ = Pr[Vᵢ < x]`, or “some value exceeds `x`” if `zᵢ = Pr[Vᵢ ≤ x]`. -/
theorem one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) {z : ι → ℝ}
    (hz : ∀ i ∈ s, z i ∈ Icc (0 : ℝ) 1) : 1 - ∏ i ∈ s, z i ≤ ∑ i ∈ s, (1 - z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, z i :=
      Finset.prod_nonneg fun i hi => (hz i (Finset.mem_insert_of_mem hi)).1
    have hP1 : ∏ i ∈ s, z i ≤ 1 := Finset.prod_le_one₀
      (fun i hi => (hz i (Finset.mem_insert_of_mem hi)).1)
      (fun i hi => (hz i (Finset.mem_insert_of_mem hi)).2)
    have hzj := hz j (Finset.mem_insert_self j s)
    nlinarith [mul_nonneg (sub_nonneg.2 hzj.2) (sub_nonneg.2 hP1)]

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
