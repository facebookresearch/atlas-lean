/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.UniformInverseImages
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Metric Function MathlibExt.ConnectedInverseImages
open scoped Topology unitInterval

namespace UniformInverseImagesTest

-- Jiří Lebl, Basic Analysis I, v6.3, §6.1, Exercise 6.1.7, p. 233. A uniformly null
-- majorant on the test set controls the errors of the approximants.
example {A : Set ℝ} (u G : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (bound : ∀ n x, x ∈ A → |u n x - f x| ≤ G n x)
    (hG : TendstoUniformlyOn G (fun _ ↦ 0) atTop A) : TendstoUniformlyOn u f atTop A := by
  apply Metric.tendstoUniformlyOn_iff.mpr; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG ε hε] with n hn x hx
  rw [Real.dist_eq, abs_sub_comm]; apply (bound n x hx).trans_lt
  exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hn x hx)

private noncomputable def flat (x : I) : I :=
  ⟨max 0 (2 * (x : ℝ) - 1), le_max_left .., max_le zero_le_one (by linarith [x.2.2])⟩

private noncomputable def e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma e_pos (n : ℕ) : 0 < e n := by unfold e; positivity
private lemma e_le (n : ℕ) : e n ≤ 1 := (div_le_one₀ (by positivity)).mpr (by
  linarith [Nat.cast_nonneg (α := ℝ) n])

private noncomputable def slide (n : ℕ) (x : I) : I :=
  ⟨(1 - e n) * (flat x : ℝ) + e n * (x : ℝ), by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr (e_le n)) (flat x).2.1)
        (mul_nonneg (e_pos n).le x.2.1)
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr (e_le n)) (flat x).2.2,
        mul_le_of_le_one_right (e_pos n).le x.2.2]⟩

private lemma slide_cont (n : ℕ) : Continuous (slide n) := by unfold slide flat; fun_prop

private lemma slide_strict (n : ℕ) : StrictMono (slide n) := by
  intro x y h; change (1 - e n) * (flat x : ℝ) + e n * (x : ℝ) <
    (1 - e n) * (flat y : ℝ) + e n * (y : ℝ)
  have xy : (x : ℝ) < y := h
  apply add_lt_add_of_le_of_lt _ (mul_lt_mul_of_pos_left xy (e_pos n))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (e_le n)); apply max_le_max_left
  linarith

private lemma slide_onto (n : ℕ) : Surjective (slide n) := by
  intro y; apply intermediate_value_univ (0 : I) 1 (slide_cont n)
  have s0 : slide n 0 = 0 := by apply Subtype.ext; simp [slide, flat]
  have s1 : slide n 1 = 1 := by apply Subtype.ext; norm_num [slide, flat]
  rw [s0, s1]; exact ⟨bot_le, le_top⟩

private lemma slide_fiber (n : ℕ) (y : I) : IsConnected (slide n ⁻¹' {y}) := by
  obtain ⟨x, rfl⟩ := slide_onto n y
  have eq : slide n ⁻¹' {slide n x} = {x} := by
    ext z; exact (slide_strict n).injective.eq_iff
  rw [eq]; exact isConnected_singleton

private lemma slide_lim : TendstoUniformly slide flat atTop := by
  apply Metric.tendstoUniformly_iff.mpr; intro ε hε
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [lim.eventually_lt_const hε] with n hn x
  rw [Subtype.dist_eq, Real.dist_eq]
  have eq : (flat x : ℝ) - slide n x = e n * ((flat x : ℝ) - x) := by dsimp [slide]; ring
  rw [eq, abs_mul, abs_of_pos (e_pos _)]
  apply lt_of_le_of_lt _ hn; apply mul_le_of_le_one_right (e_pos _).le
  exact abs_le.mpr ⟨by linarith [(flat x).2.1, x.2.2], by linarith [(flat x).2.2, x.2.1]⟩

private noncomputable def threeQuarters : I := ⟨3/4, by constructor <;> norm_num⟩
private lemma flat_inside : flat ⁻¹' {(0 : I)} ⊆ Iio threeQuarters := by
  intro x hx; have hx' : (flat x : ℝ) = 0 := congrArg Subtype.val (show flat x = 0 from hx)
  change max 0 (2 * (x : ℝ) - 1) = 0 at hx'; change (x : ℝ) < 3/4
  linarith [le_max_right (0 : ℝ) (2 * (x : ℝ) - 1)]

-- A moving family of interval homeomorphisms collapses the left half of the domain in
-- the limit. Even a thickened inverse image of zero must eventually avoid the right quarter.
example : ∃ r > (0 : ℝ), ∀ᶠ n in atTop, flat ⁻¹' {0} ⊆ slide n ⁻¹' thickening r {0} ∧
    slide n ⁻¹' cthickening r {0} ⊆ Iio threeQuarters :=
  trap_thickenings slide_cont slide_lim isCompact_singleton isOpen_Iio flat_inside

private instance instLocallyPathConnectedUnitInterval : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

-- The same enclosing target neighborhood works for every sufficiently late slide.
example : ∃ V : Set I, IsOpen V ∧ IsConnected V ∧ {(0 : I)} ⊆ V ∧ ∀ᶠ n in atTop,
    flat ⁻¹' {0} ⊆ slide n ⁻¹' V ∧ slide n ⁻¹' closure V ⊆ Iio threeQuarters ∧
      IsConnected (slide n ⁻¹' closure V) :=
  connected_enclosures slide_cont slide_fiber slide_lim isCompact_singleton isConnected_singleton
    isOpen_Iio flat_inside

-- A half-open target interval, not covered by a closed-set-only theorem.
example : IsConnected (flat ⁻¹' Ioc (0 : I) threeQuarters) :=
  connected_preimage slide_cont slide_fiber slide_lim (isConnected_Ioc (by
    change (0 : ℝ) < 3/4; norm_num))

private abbrev Bits := ℕ → Bool

noncomputable section

local instance instMetricSpaceBits : MetricSpace Bits :=
  PiNat.metricSpaceOfDiscreteUniformity fun _ ↦ rfl

private def rotate (n : ℕ) : Equiv.Perm ℕ where
  toFun i := if i < n then i + 1 else if i = n then 0 else i
  invFun i := if i = 0 then n else if i ≤ n then i - 1 else i
  left_inv i := by
    by_cases hi : i < n
    · simp [hi, Nat.succ_le_of_lt hi]
    · by_cases he : i = n
      · simp [he]
      · simp [hi, he, show i ≠ 0 by omega, show ¬i ≤ n by omega]
  right_inv i := by
    by_cases hi : i = 0
    · simp [hi]
    · by_cases he : i ≤ n
      · simp [hi, he, show i - 1 < n by omega, show i - 1 + 1 = i by omega]
      · simp [hi, he, show ¬i < n by omega, show i ≠ n by omega]

private noncomputable def shiftApprox (n : ℕ) : Bits ≃ₜ Bits :=
  (Homeomorph.piCongrLeft (Y := fun _ : ℕ ↦ Bool) (rotate n)).symm

private def dropFirst (x : Bits) (k : ℕ) : Bool := x (k+1)

-- Finite coordinate cycles approximate the shift by at most 2⁻ⁿ in the prefix metric.
private lemma shift_bound (n : ℕ) (x : Bits) :
    dist (shiftApprox n x) (dropFirst x) ≤ (1/2 : ℝ)^n := by
  apply PiNat.mem_cylinder_iff_dist_le.mp; intro k hk
  change x ((rotate n) k) = x (k+1); simp [rotate, hk]

-- The compact Cantor target cannot replace a locally connected metric target. The limit
-- has a disconnected fiber, even though every approximant is a homeomorphism.
example : TendstoUniformly (fun n x ↦ shiftApprox n x) dropFirst atTop ∧
    ¬ IsConnected (dropFirst ⁻¹' {fun _ ↦ false}) := by
  constructor
  · apply Metric.tendstoUniformly_iff.mpr; intro ε hε
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
    filter_upwards [lim.eventually_lt_const hε] with n hn x
    rw [dist_comm]; exact (shift_bound n x).trans_lt hn
  · intro C
    let a : Bits := fun _ ↦ false
    let b : Bits := fun k ↦ decide (k = 0)
    have ha : a ∈ dropFirst ⁻¹' {fun _ ↦ false} := rfl
    have hb : b ∈ dropFirst ⁻¹' {fun _ ↦ false} := by
      change dropFirst b = _; funext k; simp [dropFirst, b]
    have eq := congrFun (C.2.subsingleton ha hb) 0
    simp [a, b] at eq

end

end UniformInverseImagesTest
