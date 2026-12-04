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

/-! # Examples of value laws and virtual-value laws

The triangle `r(q) = min (2q) (2(1-q)/3)` is the curve of a value `2` with an atom of mass `1/4`
at the top: the price `2` sells with probability `1/4`, any higher price never sells, and the
flat piece `∂₊r = 2` on `(0, 1/4)` is a virtual-value atom. The curve `1 - q` has endpoint
mass `1`. A separate constant-curve example shows that a positive endpoint value can also
be attained at finite prices. -/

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
