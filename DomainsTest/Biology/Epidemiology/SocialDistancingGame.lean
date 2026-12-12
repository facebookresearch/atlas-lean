/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SocialDistancingGame
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-!
# Tests for `Domains.Biology.Epidemiology.SocialDistancingGame`

* **The source's relative risk.** `σ(c) = 1 / (1 + 10 c)`, the example of the reference with
  maximum efficiency `m = 10`, is a strictly convex relative risk with
  `σ'(c) = -10 / (1 + 10 c)²`. Its best investment is `0` for `Δ = 0` and at the threshold
  `Δ = 1/10`, where `-σ'(0) Δ = 1`; it is positive for `Δ = 1`, and it is `1/10` for `Δ = 2/5`,
  where `-σ'(1/10) Δ = 1`.
* **A constant relative risk.** `β ≡ 1` is convex but not strictly convex, and `0` is still the
  only best investment, for every `Δ`.
* **No epidemic.** With `I ≡ 0`, investing nothing is a best response, and every best response
  invests `0` at almost every time.
* **The infected state.** For `c_I = 2`, `g = 1/2` and `V_R = 0`, `V_I = -4`, and
  `-V_I' = -c_I + g (V_R - V_I) = 0`.
* **The disease-free state** solves the system under every constant investment, and so the
  Kermack–McKendrick system.
-/

open Set Filter Topology MeasureTheory
open Domains.Biology.Epidemiology.SocialDistancingGame
open Domains.Biology.Epidemiology.SocialDistancingGame.DistancingGameParams

namespace DomainsTest.Biology.Epidemiology.SocialDistancingGame

/-! ### The source's relative risk -/

-- `σ(c) = 1 / (1 + 10 c)` and its derivative.
private noncomputable abbrev sourceRisk : ℝ → ℝ := fun c => (1 + 10 * c)⁻¹
private noncomputable abbrev sourceRisk' : ℝ → ℝ := fun c => -10 / (1 + 10 * c) ^ 2

private theorem strictConvexOn_sourceRisk : StrictConvexOn ℝ (Ici 0) sourceRisk := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < 1 + 10 * x := by
    have : (0 : ℝ) ≤ x := hx
    linarith
  have hy' : (0 : ℝ) < 1 + 10 * y := by
    have : (0 : ℝ) ≤ y := hy
    linarith
  have hne : 1 + 10 * x ≠ 1 + 10 * y := fun h => hxy (by linarith)
  have h := (strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)).2
    (show 1 + 10 * x ∈ Ioi (0 : ℝ) from hx') (show 1 + 10 * y ∈ Ioi (0 : ℝ) from hy') hne ha hb hab
  simp only [smul_eq_mul, zpow_neg, zpow_one] at h ⊢
  have hcomb : a * (1 + 10 * x) + b * (1 + 10 * y) = 1 + 10 * (a * x + b * y) := by
    linear_combination hab
  rwa [hcomb] at h

private theorem isRelativeRisk_sourceRisk : IsRelativeRisk sourceRisk where
  map_zero := by norm_num
  nonneg k hk := by
    simp only [sourceRisk]
    positivity
  antitoneOn a ha b hb hab := by
    have ha' : (0 : ℝ) ≤ a := ha
    exact inv_anti₀ (by linarith) (by linarith)
  convexOn := strictConvexOn_sourceRisk.convexOn

private theorem hasDerivWithinAt_sourceRisk :
    ∀ k, 0 ≤ k → HasDerivWithinAt sourceRisk (sourceRisk' k) (Ici 0) k := fun k hk => by
  have hc : HasDerivAt (fun x : ℝ => 1 + 10 * x) 10 k := by
    simpa using ((hasDerivAt_id k).const_mul (10 : ℝ)).const_add 1
  have h := hc.inv (by linarith : (0 : ℝ) < 1 + 10 * k).ne'
  exact h.hasDerivWithinAt

/-- With nothing at stake, `Δ = 0`, the best investment is `0`. -/
example : IsMinOn (distancingLoss sourceRisk 0) (Ici 0) 0 :=
  (isMinOn_distancingLoss_iff isRelativeRisk_sourceRisk hasDerivWithinAt_sourceRisk 0
    le_rfl).2 (Or.inl ⟨rfl, by norm_num⟩)

/-- At the threshold `Δ = 1/10`, where `-σ'(0) Δ = 1`, the best investment is still `0`, and it is
the only one. -/
example (k : ℝ) (hk : 0 ≤ k) (hmin : IsMinOn (distancingLoss sourceRisk (1 / 10)) (Ici 0) k) :
    k = 0 :=
  (eq_zero_iff_of_isMinOn_distancingLoss isRelativeRisk_sourceRisk strictConvexOn_sourceRisk
    hasDerivWithinAt_sourceRisk hk hmin).1.2 (by norm_num)

/-- Above the threshold, for `Δ = 1`, the best investment is positive. -/
example (k : ℝ) (hk : 0 ≤ k) (hmin : IsMinOn (distancingLoss sourceRisk 1) (Ici 0) k) :
    k ≠ 0 := fun h0 => by
  have h := (eq_zero_iff_of_isMinOn_distancingLoss isRelativeRisk_sourceRisk
    strictConvexOn_sourceRisk hasDerivWithinAt_sourceRisk hk hmin).1.1 h0
  norm_num at h

/-- For `Δ = 2/5` the best investment is `1/10`, where `-σ'(1/10) Δ = (10/4)(2/5) = 1`. -/
example : IsMinOn (distancingLoss sourceRisk (2 / 5)) (Ici 0) (1 / 10) :=
  (isMinOn_distancingLoss_iff isRelativeRisk_sourceRisk hasDerivWithinAt_sourceRisk (2 / 5)
    (by norm_num)).2 (Or.inr ⟨by norm_num, by norm_num⟩)

/-! ### A constant relative risk -/

private theorem isRelativeRisk_one : IsRelativeRisk fun _ => 1 where
  map_zero := rfl
  nonneg _ _ := zero_le_one
  antitoneOn _ _ _ _ _ := le_rfl
  convexOn := convexOn_const 1 (convex_Ici 0)

/-- With `β ≡ 1`, which is not strictly convex, `0` is the only best investment for every `Δ`. -/
example (Δ k : ℝ) (hk : 0 ≤ k) :
    IsMinOn (distancingLoss (fun _ => 1) Δ) (Ici 0) k ↔ k = 0 := by
  rw [isMinOn_distancingLoss_iff isRelativeRisk_one (β' := fun _ => 0)
    (fun k _ => hasDerivWithinAt_const k _ 1) Δ hk]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact h
    · norm_num at h
  · intro h
    exact Or.inl ⟨h, by norm_num⟩

/-! ### No epidemic -/

private theorem isPrevalenceCourse_zero : IsPrevalenceCourse fun _ => 0 where
  nonneg _ _ := le_rfl
  integrableOn _ := integrableOn_zero

/-- Without infections, investing nothing is a best response. -/
example (P : DistancingGameParams) (β : ℝ → ℝ) :
    P.IsBestInvestment β (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨aemeasurable_const, fun _ _ => le_rfl, by simp⟩, fun κ' hκ' => ?_⟩
  have h0 : P.susceptibleValue β (fun _ => 0) (fun _ => 0) 0 = 0 := by
    simp [susceptibleValue, susceptiblePayoffRate, infectionHazard]
  rw [h0]
  refine setIntegral_nonpos measurableSet_Ioi fun s hs => ?_
  have hκs := hκ'.nonneg s (le_of_lt hs)
  simp only [susceptiblePayoffRate, infectionHazard, mul_zero, zero_div, zero_mul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.2 hκs)

/-- Without infections, every best response invests `0` at almost every time. -/
example (P : DistancingGameParams) (hb : 0 ≤ P.transmission) (hN : 0 < P.size)
    {κ : ℝ → ℝ} (hκ : P.IsBestInvestment sourceRisk (fun _ => 0) κ) :
    ∀ᵐ t, 0 < t → κ t = 0 := by
  filter_upwards [hκ.ae_isMinOn_distancingLoss isRelativeRisk_sourceRisk hb hN
    isPrevalenceCourse_zero] with t ht ht0
  have hmin := isMinOn_iff.1 (ht ht0) 0 (le_refl (0 : ℝ))
  simp only [distancingLoss, valueAtStake, zero_div, mul_zero, zero_mul, add_zero] at hmin
  exact le_antisymm hmin (hκ.1.nonneg t ht0.le)

/-! ### The infected state -/

-- `b = 1`, `g = 1/2`, `N = 1`, `c_I = 2`, `V_R = 0`.
private noncomputable abbrev params : DistancingGameParams := ⟨1, 1 / 2, 1, 2, 0⟩

/-- `V_I = V_R - c_I / g = -4`. -/
example : params.infectedValue = -4 := by
  norm_num [infectedValue]

/-- `-V_I' = -c_I + g (V_R - V_I) = -2 + (1/2) · 4 = 0`. -/
example (t : ℝ) : HasDerivAt (fun _ : ℝ => params.infectedValue) 0 t := by
  convert hasDerivAt_infectedValue (P := params) (by norm_num) t using 1
  norm_num [infectedValue]

/-! ### The disease-free state -/

/-- `(N, 0, 0)` solves the system under every constant investment `k`, and so the
Kermack–McKendrick system with transmission rate `b β(k)`. -/
example (P : DistancingGameParams) (β : ℝ → ℝ) (k : ℝ) :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution (P.transmission * β k) P.removal P.size
      (fun _ => P.size) (fun _ => 0) (fun _ => 0) := by
  refine isDistancingEpidemic_const_iff.1 ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · simpa using hasDerivAt_const t P.size
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

end DomainsTest.Biology.Epidemiology.SocialDistancingGame
