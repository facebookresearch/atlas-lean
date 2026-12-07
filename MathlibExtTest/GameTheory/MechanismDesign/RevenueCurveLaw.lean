/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Examples of value laws and virtual-value laws

The triangle `r(q) = min (2q) (2(1-q)/3)` is the curve of a value `2` with an atom of mass `1/4`
at the top: the price `2` sells with probability `1/4`, any higher price never sells, and the
flat piece `∂₊r = 2` on `(0, 1/4)` is a virtual-value atom. The curve `1 - q` has limiting
revenue `1` but earns `p/(1 + p) < 1` at every finite price `p ≥ 0`, while the constant curve
earns its limiting revenue at every price at least one. Three countercontrols show that the
hypotheses `0 ≤ s`, continuity and concavity cannot be dropped. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- The triangle curve of `Tri(2, 1/4)`. -/
noncomputable def tri (q : ℝ) : ℝ := min (2 * q) (2 * (1 - q) / 3)

lemma tri_concave : ConcaveOn ℝ (Icc 0 1) tri := by
  refine ConcaveOn.inf ?_ ?_ <;> refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul] <;> (have : b = 1 - a := by linarith) <;> subst this <;> ring

lemma tri_continuous : ContinuousOn tri (Icc 0 1) :=
  ContinuousOn.inf (by fun_prop) (by fun_prop)

lemma tri_sellSet_two : sellSet tri 2 = Icc 0 (1 / 4) := by
  ext q
  simp only [sellSet, tri, mem_ofPred_eq, mem_Icc, le_min_iff, le_refl, true_and]
  constructor
  · rintro ⟨⟨hq0, -⟩, h⟩; exact ⟨hq0, by linarith⟩
  · rintro ⟨hq0, hq⟩; exact ⟨⟨hq0, by linarith⟩, by linarith⟩

-- The top atom: `Pr[V ≥ 2] = 1/4`.
example : (valueLaw tri).real (Ici 2) = 1 / 4 := by
  rw [valueLaw_real_Ici tri_concave tri_continuous (by norm_num [tri]), sellQuantile,
    tri_sellSet_two, csSup_Icc (by norm_num)]

-- Above the top value nothing sells.
example : (valueLaw tri).real (Ici 3) = 0 := by
  rw [valueLaw_real_Ici tri_concave tri_continuous (by norm_num [tri]), sellQuantile]
  have : sellSet tri 3 = {0} := by
    ext q
    simp only [sellSet, tri, mem_ofPred_eq, mem_Icc, le_min_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hq0, -⟩, h, -⟩; linarith
    · rintro rfl; norm_num
  rw [this, csSup_singleton]

-- Boundary: a nonpositive price always sells.
example : (valueLaw tri).real (Ici 0) = 1 := by
  rw [valueLaw_real_Ici tri_concave tri_continuous (by norm_num [tri]), sellQuantile]
  have : sellSet tri 0 = Icc 0 1 := by
    ext q
    simp only [sellSet, tri, mem_ofPred_eq, mem_Icc, zero_mul, le_min_iff]
    constructor
    · exact fun h => h.1
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0, h1⟩, by linarith, by linarith⟩
  rw [this, csSup_Icc zero_le_one]

-- The flat piece `∂₊r = 2` on `(0, 1/4)` is a virtual-value atom: `Pr[Φ ≥ 2] ≥ 1/4`.
example : 1 / 4 ≤ (virtualLaw tri).real (Ici 2) := by
  rw [virtualLaw_real_Ici tri_concave]
  refine le_virtualQuantile_of_flat le_rfl (by norm_num) (by norm_num) fun u hu => ?_
  have heq : tri =ᶠ[𝓝[Ioi u] u] fun q => 2 * q := by
    filter_upwards [Ioo_mem_nhdsGT hu.2] with q hq
    exact min_eq_left (by linarith [hq.2])
  have hpt : tri u = 2 * u := min_eq_left (by linarith [hu.2])
  change derivWithin tri (Ioi u) u = 2
  rw [heq.derivWithin_eq hpt]
  exact ((hasDerivAt_id' u).const_mul 2).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi u) |>.trans (by ring)

-- Endpoint mass of `1 - q`: `p · Pr[V ≥ p] → 1`.
example : Tendsto (fun p => p * (valueLaw (fun q : ℝ => 1 - q)).real (Ici p)) atTop (𝓝 1) := by
  have h := tendsto_mul_valueLaw_real_Ici (r := fun q : ℝ => 1 - q)
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]; have : b = 1 - a := by linarith
      subst this; ring)⟩ (by fun_prop) (by norm_num)
  simpa using h

-- The equal-revenue law has value 1/U. Every finite price at least 1 earns exactly 1.
example (p : ℝ) (hp : 1 ≤ p) : p * (valueLaw (fun _ => (1 : ℝ))).real (Ici p) = 1 := by
  have hpos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcap : 1 / p ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hp)
  have hs : sellSet (fun _ => (1 : ℝ)) p = Icc 0 (1 / p) := by
    ext q
    change ((0 ≤ q ∧ q ≤ 1) ∧ p * q ≤ 1) ↔ (0 ≤ q ∧ q ≤ 1 / p)
    constructor
    · rintro ⟨⟨hq, -⟩, h⟩
      exact ⟨hq, (le_div_iff₀ hpos).2 (by simpa [mul_comm] using h)⟩
    · rintro ⟨hq, h⟩
      exact ⟨⟨hq, h.trans hcap⟩, by simpa [mul_comm] using (le_div_iff₀ hpos).1 h⟩
  rw [valueLaw_real_Ici (concaveOn_const _ (convex_Icc 0 1)) continuousOn_const zero_le_one,
    sellQuantile, hs, csSup_Icc (by positivity)]
  field_simp

/-- info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.tendsto_mul_valueLaw_real_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_mul_valueLaw_real_Ici

/-! ### The literal `≤` formulation differs

Every quantile of the triangle satisfies `tri(q)/q ≤ 2`, so the maximum in the literal reading is
`1`, while the price `2` sells with probability `1/4` (the first example above). -/

example : sSup {q ∈ Icc (0 : ℝ) 1 | tri q / q ≤ 2} = 1 := by
  have hset : {q ∈ Icc (0 : ℝ) 1 | tri q / q ≤ 2} = Icc 0 1 := by
    ext q
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro hq
    rcases eq_or_lt_of_le hq.1 with h | h
    · rw [← h]; simp
    · rw [div_le_iff₀ h]; exact min_le_left _ _
  rw [hset, csSup_Icc zero_le_one]

/-! ### Limiting revenue that no finite price earns -/

lemma one_sub_sellSet {p : ℝ} (hp : 0 ≤ p) :
    sellSet (fun q : ℝ => 1 - q) p = Icc 0 (1 / (1 + p)) := by
  have h1p : 0 < 1 + p := by linarith
  ext q
  simp only [sellSet, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨hq0, -⟩, h⟩
    refine ⟨hq0, ?_⟩
    rw [le_div_iff₀ h1p]; linarith
  · rintro ⟨hq0, hq⟩
    rw [le_div_iff₀ h1p] at hq
    have : 1 / (1 + p) ≤ 1 := by rw [div_le_one h1p]; linarith
    exact ⟨⟨hq0, by nlinarith⟩, by linarith⟩

-- The curve `1 - q` earns `p/(1 + p) < 1` at every price `p ≥ 0`.
example {p : ℝ} (hp : 0 ≤ p) : p * (valueLaw (fun q : ℝ => 1 - q)).real (Ici p) < 1 := by
  have h1p : 0 < 1 + p := by linarith
  rw [valueLaw_real_Ici (by
      refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
      simp only [smul_eq_mul]; have : b = 1 - a := by linarith
      subst this; ring) (by fun_prop) (by norm_num), sellQuantile, one_sub_sellSet hp,
    csSup_Icc (by positivity)]
  rw [mul_one_div, div_lt_one h1p]; linarith

/-! ### Countercontrols -/

-- Without `0 ≤ s` the squeeze conclusion fails: `s = -1`, `A = ∅` meet both inclusions.
example : Ioo (0 : ℝ) (-1) ⊆ (∅ : Set ℝ) ∩ Ioc 0 1 ∧
    (∅ : Set ℝ) ∩ Ioc 0 1 ⊆ Icc 0 (-1) ∪ {1} ∧
    (volume ((∅ : Set ℝ) ∩ Ioc 0 1)).toReal ≠ -1 := by
  refine ⟨fun u hu => absurd (hu.1.trans hu.2) (by norm_num), by simp, by simp⟩

/-- A discontinuous curve: `1` up to `1/2`, then `0`. -/
noncomputable def stepCurve (q : ℝ) : ℝ := if q ≤ 1 / 2 then 1 else 0

lemma stepCurve_sellSet : sellSet stepCurve 1 = Icc 0 (1 / 2) := by
  ext q
  simp only [sellSet, stepCurve, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨hq0, -⟩, h⟩
    refine ⟨hq0, ?_⟩
    by_contra hlt
    simp only [hlt, ↓reduceIte] at h
    linarith
  · rintro ⟨hq0, hq⟩
    simp only [hq, ↓reduceIte]
    exact ⟨⟨hq0, by linarith⟩, by linarith⟩

-- Without continuity, `p s = r(s)` fails at a selling quantile below one.
example : sellQuantile stepCurve 1 < 1 ∧
    1 * sellQuantile stepCurve 1 ≠ stepCurve (sellQuantile stepCurve 1) := by
  rw [sellQuantile, stepCurve_sellSet, csSup_Icc (by norm_num)]
  refine ⟨by norm_num, ?_⟩
  simp [stepCurve]

-- Without concavity the virtual tail formula fails: for `r(q) = q²`, `∂₊r(u) = 2u`, so
-- `Pr[∂₊r(U) ≥ 1] = 1/2`, while the supremum of `{0} ∪ {u ∈ (0, 1) : 1 ≤ 2u}` is `1`.
example : virtualQuantile (fun q : ℝ => q ^ 2) 1 = 1 := by
  have hslope : ∀ u : ℝ, rightSlope (fun q : ℝ => q ^ 2) u = 2 * u := fun u => by
    have h : HasDerivWithinAt (fun q : ℝ => q ^ 2) (2 * u) (Ioi u) u := by
      simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
    exact h.derivWithin (uniqueDiffWithinAt_Ioi u)
  apply le_antisymm (virtualQuantile_le_one 1)
  refine le_of_forall_lt fun y hy => ?_
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hy (by norm_num : (1 / 2 : ℝ) < 1))
  have hmem : u ∈ virtualSet (fun q : ℝ => q ^ 2) 1 :=
    ⟨⟨by linarith [le_max_right y (1 / 2)], hu2⟩, by
      rw [hslope]; linarith [le_max_right y (1 / 2)]⟩
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hu1)
    (le_csSup (bddAbove_insert_virtualSet 1) (mem_insert_of_mem _ hmem))

example : (virtualLaw (fun q : ℝ => q ^ 2)).real (Ici 1) = 1 / 2 := by
  have hslope : rightSlope (fun q : ℝ => q ^ 2) = fun u => 2 * u := funext fun u => by
    have h : HasDerivWithinAt (fun q : ℝ => q ^ 2) (2 * u) (Ioi u) u := by
      simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
    exact h.derivWithin (uniqueDiffWithinAt_Ioi u)
  rw [measureReal_def, virtualLaw, hslope, Measure.map_apply (by fun_prop) measurableSet_Ici,
    quantileLaw, Measure.restrict_apply (measurableSet_Ici.preimage (by fun_prop))]
  have : (fun u : ℝ => 2 * u) ⁻¹' Ici 1 ∩ Ioc 0 1 = Icc (1 / 2) 1 := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, h2⟩
  rw [this, Real.volume_Icc]; norm_num
