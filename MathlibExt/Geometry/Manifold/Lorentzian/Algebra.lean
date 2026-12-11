/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import MathlibExt.Geometry.Manifold.ExhaustionFunction

/-!
# Pointwise Lorentzian linear algebra and canonical Riemannian metrics

For a smooth spacetime `S : Lorentzian.Spacetime I M`, this file establishes the basic
finite-dimensional linear algebra of each Lorentzian tangent fiber `(T_x M, g_x)` and constructs
canonical smooth Riemannian metrics on `M`.

## Main results

* `Lorentzian.LorentzianMetric.posDef_orthogonal_of_timelike`: `g_x` is positive definite on the
  `g_x`-orthogonal complement of *every* timelike vector.
* `Lorentzian.Spacetime.g_futureCausal_le_zero`,
  `Lorentzian.Spacetime.g_futureTimelike_futureCausal_neg`,
  `Lorentzian.Spacetime.g_futureCausal_eq_zero_iff`: wrong-way sign and equality characterization
  for future-directed causal vectors.
* `Lorentzian.Spacetime.isFutureTimelike_add`, `Lorentzian.Spacetime.isFutureCausal_add`:
  convexity of the future timelike and future causal cones.
* `Lorentzian.Spacetime.wickMetric`: the canonical smooth Wick-rotated Riemannian metric
  `h_S(v, w) = g(v, w) - 2 / g(T, T) * g(v, T) * g(w, T)`.
* `Lorentzian.Spacetime.completeMetric`, `Lorentzian.Spacetime.completeMetricSpace`,
  `Lorentzian.Spacetime.properSpace_completeMetricSpace`: for a smooth function `f : M → ℝ`, the
  smooth Riemannian metric `h_S + df ⊗ df` and its induced `MetricSpace M` (whose topology equals
  the manifold topology), which is proper whenever `f` has compact sublevel sets `f ⁻¹' Iic c`.
-/

@[expose] public section

open Bundle Set Filter Topology Bornology Manifold MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

/-- Cauchy-Schwarz on the orthogonal complement of a timelike witness. -/
private lemma sq_g_le_mul_of_posDef (G : LorentzianMetric I M) {x : M}
    {v₀ a b : TangentSpace I x}
    (hpos : ∀ w : TangentSpace I x, G.g x v₀ w = 0 → w ≠ 0 → 0 < G.g x w w)
    (ha : G.g x v₀ a = 0) (hb : G.g x v₀ b = 0) :
    (G.g x a b) ^ 2 ≤ G.g x a a * G.g x b b := by
  have hnonneg : ∀ t : ℝ, 0 ≤ G.g x (a + t • b) (a + t • b) := by
    intro t
    by_cases h0 : a + t • b = 0
    · simp [h0]
    · exact (hpos _ (by simp [map_add, map_smul, ha, hb]) h0).le
  have hquad : ∀ t : ℝ, 0 ≤ G.g x b b * t ^ 2 + 2 * G.g x a b * t + G.g x a a := by
    intro t
    have h := hnonneg t
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, G.symm x b a] at h
    linarith
  by_cases hbb : G.g x b b = 0
  · have hb0 : b = 0 := by
      by_contra hne
      exact (hpos b hb hne).ne' hbb
    simp [hb0]
  · have hbb_pos : 0 < G.g x b b := by
      rcases eq_or_ne b 0 with rfl | hne
      · simp at hbb
      · exact hpos b hb hne
    have h := hquad (-G.g x a b / G.g x b b)
    have hmul := mul_nonneg h hbb_pos.le
    have hid : (G.g x b b * (-G.g x a b / G.g x b b) ^ 2 +
        2 * G.g x a b * (-G.g x a b / G.g x b b) + G.g x a a) * G.g x b b =
        G.g x a a * G.g x b b - (G.g x a b) ^ 2 := by
      field_simp [hbb_pos.ne']
      ring
    linarith

/-- **Positive definiteness on the orthogonal complement of any timelike vector.** For a
Lorentzian metric `G`, if `v ∈ T_x M` is timelike (`g_x(v, v) < 0`), then `g_x` is positive
definite on the `g_x`-orthogonal complement of `v`. -/
theorem posDef_orthogonal_of_timelike (G : LorentzianMetric I M) {x : M}
    {v : TangentSpace I x} (hv : G.g x v v < 0)
    {w : TangentSpace I x} (hvw : G.g x v w = 0) (hw : w ≠ 0) :
    0 < G.g x w w := by
  obtain ⟨v₀, hv₀, hpos⟩ := G.exists_timelike_posDef x
  set a : ℝ := G.g x v₀ v / G.g x v₀ v₀
  set b : ℝ := G.g x v₀ w / G.g x v₀ v₀
  set u₁ : TangentSpace I x := v - a • v₀
  set u₂ : TangentSpace I x := w - b • v₀
  have hu₁ : G.g x v₀ u₁ = 0 := by
    simp only [u₁, a, map_sub, map_smul, smul_eq_mul]
    field_simp [hv₀.ne]
    ring
  have hu₂ : G.g x v₀ u₂ = 0 := by
    simp only [u₂, b, map_sub, map_smul, smul_eq_mul]
    field_simp [hv₀.ne]
    ring
  have hv_eq : v = a • v₀ + u₁ := by simp [u₁]
  have hw_eq : w = b • v₀ + u₂ := by simp [u₂]
  have hvv : G.g x v v = a ^ 2 * G.g x v₀ v₀ + G.g x u₁ u₁ := by
    conv_lhs => rw [hv_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu₁, G.symm x u₁ v₀]
    ring
  have hww : G.g x w w = b ^ 2 * G.g x v₀ v₀ + G.g x u₂ u₂ := by
    conv_lhs => rw [hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu₂, G.symm x u₂ v₀]
    ring
  have hvw_eq : G.g x v w = a * b * G.g x v₀ v₀ + G.g x u₁ u₂ := by
    conv_lhs => rw [hv_eq, hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu₁, hu₂, G.symm x u₁ v₀]
    ring
  have hcs := sq_g_le_mul_of_posDef G hpos hu₁ hu₂
  have hu₁_nn : 0 ≤ G.g x u₁ u₁ := by
    by_cases h0 : u₁ = 0
    · simp [h0]
    · exact (hpos u₁ hu₁ h0).le
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at hvv
    linarith
  have ha_sq : 0 < a ^ 2 * (-G.g x v₀ v₀) := mul_pos (sq_pos_of_ne_zero ha_ne) (neg_pos.mpr hv₀)
  have hu₁_lt : G.g x u₁ u₁ < a ^ 2 * (-G.g x v₀ v₀) := by linarith
  by_cases hb0 : b = 0
  · have hu₂_ne : u₂ ≠ 0 := by
      intro h
      apply hw
      rw [hw_eq, hb0, zero_smul, zero_add, h]
    rw [hww, hb0]
    simpa using hpos u₂ hu₂ hu₂_ne
  · have hu₂_ne : u₂ ≠ 0 := by
      intro h
      rw [h, map_zero] at hvw_eq
      have hprod : a * b * G.g x v₀ v₀ = 0 := by linarith
      exact mul_ne_zero (mul_ne_zero ha_ne hb0) hv₀.ne hprod
    have hu₂_pos : 0 < G.g x u₂ u₂ := hpos u₂ hu₂ hu₂_ne
    have h1 : G.g x u₁ u₂ = -(a * b * G.g x v₀ v₀) := by linarith
    rw [h1] at hcs
    have h2 : a ^ 2 * (-G.g x v₀ v₀) * (b ^ 2 * (-G.g x v₀ v₀)) <
        a ^ 2 * (-G.g x v₀ v₀) * G.g x u₂ u₂ := by
      have hsq : (-(a * b * G.g x v₀ v₀)) ^ 2 =
          a ^ 2 * (-G.g x v₀ v₀) * (b ^ 2 * (-G.g x v₀ v₀)) := by ring
      have hlt : G.g x u₁ u₁ * G.g x u₂ u₂ < a ^ 2 * (-G.g x v₀ v₀) * G.g x u₂ u₂ :=
        mul_lt_mul_of_pos_right hu₁_lt hu₂_pos
      linarith
    have h3 : b ^ 2 * (-G.g x v₀ v₀) < G.g x u₂ u₂ := lt_of_mul_lt_mul_left h2 ha_sq.le
    linarith

/-- Nonnegativity of `g_x` on the orthogonal complement of any timelike vector. -/
theorem nonneg_orthogonal_of_timelike (G : LorentzianMetric I M) {x : M}
    {v : TangentSpace I x} (hv : G.g x v v < 0)
    {w : TangentSpace I x} (hvw : G.g x v w = 0) :
    0 ≤ G.g x w w := by
  by_cases hw : w = 0
  · simp [hw]
  · exact (G.posDef_orthogonal_of_timelike hv hvw hw).le

/-- Cauchy-Schwarz on the orthogonal complement of any timelike vector. -/
theorem sq_g_le_mul_of_orthogonal_timelike (G : LorentzianMetric I M) {x : M}
    {v a b : TangentSpace I x} (hv : G.g x v v < 0)
    (ha : G.g x v a = 0) (hb : G.g x v b = 0) :
    (G.g x a b) ^ 2 ≤ G.g x a a * G.g x b b :=
  sq_g_le_mul_of_posDef G (fun _ hw hne ↦ G.posDef_orthogonal_of_timelike hv hw hne) ha hb

end LorentzianMetric

namespace Spacetime

variable [FiniteDimensional ℝ E] (S : Spacetime I M)

/-- Every timelike vector is nonzero. -/
theorem IsTimelike.ne_zero {x : M} {v : TangentSpace I x} (hv : S.IsTimelike x v) : v ≠ 0 := by
  intro h
  simp [IsTimelike, h] at hv

/-- Every timelike vector is causal. -/
theorem IsTimelike.isCausal {x : M} {v : TangentSpace I x} (hv : S.IsTimelike x v) :
    S.IsCausal x v :=
  ⟨hv.ne_zero S, hv.le⟩

/-- Every future-directed timelike vector is future-directed causal. -/
theorem IsFutureTimelike.isFutureCausal {x : M} {v : TangentSpace I x}
    (hv : S.IsFutureTimelike x v) : S.IsFutureCausal x v :=
  ⟨hv.1.isCausal S, hv.2⟩

/-- Every future-directed null vector is future-directed causal. -/
theorem IsFutureNull.isFutureCausal {x : M} {v : TangentSpace I x} (hv : S.IsFutureNull x v) :
    S.IsFutureCausal x v :=
  ⟨⟨hv.1.1, hv.1.2.le⟩, hv.2⟩

/-- The time orientation is future-directed timelike everywhere. -/
theorem isFutureTimelike_timeOrientation (x : M) :
    S.IsFutureTimelike x (S.timeOrientation x) :=
  ⟨S.timeOrientation_timelike x, S.timeOrientation_timelike x⟩

/-- No causal vector is orthogonal to a timelike vector. -/
theorem g_ne_zero_of_timelike_causal {x : M} {v w : TangentSpace I x}
    (hv : S.IsTimelike x v) (hw : S.IsCausal x w) : S.g x v w ≠ 0 := by
  intro h0
  have hpos := S.posDef_orthogonal_of_timelike hv h0 hw.1
  linarith [hw.2]

/-- **Wrong-way sign for two future causal vectors.** Any two future-directed causal vectors `v, w`
at `x` satisfy `g_x(v, w) ≤ 0`. -/
theorem g_futureCausal_le_zero {x : M} {v w : TangentSpace I x}
    (hv : S.IsFutureCausal x v) (hw : S.IsFutureCausal x w) :
    S.g x v w ≤ 0 := by
  set T := S.timeOrientation x
  have hTT : S.g x T T < 0 := S.timeOrientation_timelike x
  set a : ℝ := S.g x T v / S.g x T T
  set b : ℝ := S.g x T w / S.g x T T
  set u₁ : TangentSpace I x := v - a • T
  set u₂ : TangentSpace I x := w - b • T
  have hu₁ : S.g x T u₁ = 0 := by
    simp only [u₁, a, map_sub, map_smul, smul_eq_mul]; field_simp [hTT.ne]; ring
  have hu₂ : S.g x T u₂ = 0 := by
    simp only [u₂, b, map_sub, map_smul, smul_eq_mul]; field_simp [hTT.ne]; ring
  have ha : 0 < a := div_pos_of_neg_of_neg (by rw [S.symm]; exact hv.2) hTT
  have hb : 0 < b := div_pos_of_neg_of_neg (by rw [S.symm]; exact hw.2) hTT
  have hv_eq : v = a • T + u₁ := by simp [u₁]
  have hw_eq : w = b • T + u₂ := by simp [u₂]
  have hvv : S.g x v v = a ^ 2 * S.g x T T + S.g x u₁ u₁ := by
    conv_lhs => rw [hv_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu₁, S.symm x u₁ T]; ring
  have hww : S.g x w w = b ^ 2 * S.g x T T + S.g x u₂ u₂ := by
    conv_lhs => rw [hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu₂, S.symm x u₂ T]; ring
  have hvw : S.g x v w = a * b * S.g x T T + S.g x u₁ u₂ := by
    conv_lhs => rw [hv_eq, hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu₁, hu₂, S.symm x u₁ T]
    ring
  have hu₁_le : S.g x u₁ u₁ ≤ a ^ 2 * (-S.g x T T) := by linarith [hv.1.2]
  have hu₂_le : S.g x u₂ u₂ ≤ b ^ 2 * (-S.g x T T) := by linarith [hw.1.2]
  have hu₂_nn := S.nonneg_orthogonal_of_timelike hTT hu₂
  have hcs := S.sq_g_le_mul_of_orthogonal_timelike hTT hu₁ hu₂
  have ha_nn : 0 ≤ a ^ 2 * (-S.g x T T) := mul_nonneg (sq_nonneg a) (neg_nonneg.mpr hTT.le)
  have hprod : (S.g x u₁ u₂) ^ 2 ≤ (a * b * (-S.g x T T)) ^ 2 := by
    calc (S.g x u₁ u₂) ^ 2 ≤ S.g x u₁ u₁ * S.g x u₂ u₂ := hcs
      _ ≤ (a ^ 2 * (-S.g x T T)) * (b ^ 2 * (-S.g x T T)) :=
          mul_le_mul hu₁_le hu₂_le hu₂_nn ha_nn
      _ = (a * b * (-S.g x T T)) ^ 2 := by ring
  have hupper : S.g x u₁ u₂ ≤ a * b * (-S.g x T T) := by
    have habT : 0 ≤ a * b * (-S.g x T T) := by nlinarith
    nlinarith [sq_nonneg (S.g x u₁ u₂ - a * b * (-S.g x T T))]
  linarith

/-- A future timelike vector paired with a future causal vector is strictly negative. -/
theorem g_futureTimelike_futureCausal_neg {x : M} {v w : TangentSpace I x}
    (hv : S.IsFutureTimelike x v) (hw : S.IsFutureCausal x w) :
    S.g x v w < 0 :=
  lt_of_le_of_ne (S.g_futureCausal_le_zero (hv.isFutureCausal S) hw)
    (S.g_ne_zero_of_timelike_causal hv.1 hw.1)

/-- Two future causal vectors satisfy `g_x(v, w) = 0` if and only if `v` is null and `w` is a
positive scalar multiple of `v`. -/
theorem g_futureCausal_eq_zero_iff {x : M} {v w : TangentSpace I x}
    (hv : S.IsFutureCausal x v) (hw : S.IsFutureCausal x w) :
    S.g x v w = 0 ↔ S.IsNull x v ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  constructor
  · intro h0
    have hvnull : S.g x v v = 0 := by
      rcases lt_or_eq_of_le hv.1.2 with hlt | heq
      · exact absurd h0 (S.g_futureTimelike_futureCausal_neg ⟨hlt, hv.2⟩ hw).ne
      · exact heq
    have hwnull : S.g x w w = 0 := by
      rcases lt_or_eq_of_le hw.1.2 with hlt | heq
      · exact absurd (by rw [S.symm]; exact h0)
          (S.g_futureTimelike_futureCausal_neg ⟨hlt, hw.2⟩ hv).ne
      · exact heq
    set T := S.timeOrientation x
    have hTT : S.g x T T < 0 := S.timeOrientation_timelike x
    set c : ℝ := S.g x w T / S.g x v T
    have hc : 0 < c := div_pos_of_neg_of_neg hw.2 hv.2
    refine ⟨⟨hv.1.1, hvnull⟩, c, hc, ?_⟩
    set d : TangentSpace I x := w - c • v
    have hdT : S.g x T d = 0 := by
      simp only [d, c, map_sub, map_smul, smul_eq_mul, S.symm x T w, S.symm x T v]
      rw [div_mul_cancel₀ _ hv.2.ne, sub_self]
    have hdd : S.g x d d = 0 := by
      simp only [d, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hwnull, hvnull, h0,
        S.symm x w v]
      ring
    have hd0 : d = 0 := by
      by_contra hne
      exact (S.posDef_orthogonal_of_timelike hTT hdT hne).ne' hdd
    exact sub_eq_zero.mp hd0
  · rintro ⟨hvnull, c, -, rfl⟩
    simp [map_smul, hvnull.2]

/-- Positive scalar multiples preserve future-directed timelike vectors. -/
theorem isFutureTimelike_smul {x : M} {v : TangentSpace I x} {c : ℝ}
    (hc : 0 < c) (hv : S.IsFutureTimelike x v) : S.IsFutureTimelike x (c • v) := by
  have hv1 : S.g x v v < 0 := hv.1
  refine ⟨?_, ?_⟩
  · change S.g x (c • v) (c • v) < 0
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hv1)
  · simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hv.2

/-- Positive scalar multiples preserve future-directed null vectors. -/
theorem isFutureNull_smul {x : M} {v : TangentSpace I x} {c : ℝ}
    (hc : 0 < c) (hv : S.IsFutureNull x v) : S.IsFutureNull x (c • v) := by
  refine ⟨⟨smul_ne_zero hc.ne' hv.1.1, ?_⟩, ?_⟩
  · simp [map_smul, hv.1.2]
  · simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hv.2

/-- Positive scalar multiples preserve future-directed causal vectors. -/
theorem isFutureCausal_smul {x : M} {v : TangentSpace I x} {c : ℝ}
    (hc : 0 < c) (hv : S.IsFutureCausal x v) : S.IsFutureCausal x (c • v) := by
  refine ⟨⟨smul_ne_zero hc.ne' hv.1.1, ?_⟩, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hc.le hv.1.2)
  · simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hv.2

/-- The sum of two future-directed causal vectors is future-directed causal. -/
theorem isFutureCausal_add {x : M} {v w : TangentSpace I x}
    (hv : S.IsFutureCausal x v) (hw : S.IsFutureCausal x w) :
    S.IsFutureCausal x (v + w) := by
  have hT : S.g x (v + w) (S.timeOrientation x) < 0 := by
    simp only [map_add, add_apply]
    linarith [hv.2, hw.2]
  have hne : v + w ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_apply] at hT
    exact lt_irrefl 0 hT
  have hgg : S.g x (v + w) (v + w) ≤ 0 := by
    simp only [map_add, add_apply, S.symm x w v]
    linarith [hv.1.2, hw.1.2, S.g_futureCausal_le_zero hv hw]
  exact ⟨⟨hne, hgg⟩, hT⟩

/-- The sum of a future-directed timelike vector and a future-directed causal vector is
future-directed timelike. -/
theorem isFutureTimelike_add_of_causal {x : M} {v w : TangentSpace I x}
    (hv : S.IsFutureTimelike x v) (hw : S.IsFutureCausal x w) :
    S.IsFutureTimelike x (v + w) := by
  have hv1 : S.g x v v < 0 := hv.1
  have hT : S.g x (v + w) (S.timeOrientation x) < 0 := by
    simp only [map_add, add_apply]
    linarith [hv.2, hw.2]
  have hgg : S.g x (v + w) (v + w) < 0 := by
    simp only [map_add, add_apply, S.symm x w v]
    linarith [hv1, hw.1.2, S.g_futureTimelike_futureCausal_neg hv hw]
  exact ⟨hgg, hT⟩

/-- The sum of two future-directed timelike vectors is future-directed timelike. -/
theorem isFutureTimelike_add {x : M} {v w : TangentSpace I x}
    (hv : S.IsFutureTimelike x v) (hw : S.IsFutureTimelike x w) :
    S.IsFutureTimelike x (v + w) :=
  S.isFutureTimelike_add_of_causal hv (hw.isFutureCausal S)

/-- Every causal vector is either future-directed or its negation is future-directed. -/
theorem isFutureCausal_or_neg {x : M} {v : TangentSpace I x} (hv : S.IsCausal x v) :
    S.IsFutureCausal x v ∨ S.IsFutureCausal x (-v) := by
  have hne := S.g_ne_zero_of_timelike_causal (S.timeOrientation_timelike x) hv
  rw [S.symm] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hv, hlt⟩
  · refine Or.inr ⟨⟨neg_ne_zero.mpr hv.1, ?_⟩, ?_⟩
    · simpa using hv.2
    · simpa using neg_lt_zero.mpr hgt

/-! ### Smoothness helpers for bilinear sections and boundedness of quadratic balls -/

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- A family of continuous linear maps out of a finite-dimensional real space is smooth at `x₀`
if each evaluation is smooth at `x₀`. -/
private lemma contMDiffAt_clm_of_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : M → F →L[ℝ] G} {x₀ : M} {n : ℕ∞ω}
    (h : ∀ v : F, CMDiffAt n (fun x ↦ φ x v) x₀) : CMDiffAt n φ x₀ := by
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_clm_apply]
  intro v
  have hv := h v
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hv
  exact hv

omit [FiniteDimensional ℝ E] in
/-- The local coordinate frame vector field `y ↦ e.symmL ℝ y b` of the tangent trivialization at
`x₀` is smooth at every point of its base set. -/
private lemma contMDiffAt_trivFrame {x₀ y : M} (b : E)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    CMDiffAt ∞ (T% (fun z : M ↦ (trivializationAt E (TangentSpace I) x₀).symmL ℝ z b)) y := by
  rw [(trivializationAt E (TangentSpace I) x₀).contMDiffAt_section_iff hy]
  refine (contMDiffAt_const (c := b)).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hy] with z hz
  simp [Trivialization.symmL_apply _ hz, Trivialization.apply_mk_symm _ hz]

/-- A section `B` of the bundle of bilinear forms on `TM` is smooth at `x₀` as soon as its
evaluations on all pairs of constant frame vectors of `trivializationAt E (TangentSpace I) x₀`
are smooth at `x₀`. -/
private lemma contMDiffAt_bilinear_of_frame
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x₀ : M}
    (h : ∀ a b : E, CMDiffAt ∞
      (fun x ↦ B x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b)) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x)) x₀ := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  rw [contMDiffAt_section_iff]
  refine contMDiffAt_clm_of_apply fun a ↦ contMDiffAt_clm_of_apply fun b ↦ ?_
  refine (h a b).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (by simp : x ∈ (trivializationAt ℝ (fun _ : M ↦ ℝ) x₀).baseSet)]
  have hL : (trivializationAt ℝ (fun _ : M ↦ ℝ) x₀).linearMapAt ℝ x
      (B x (e.symm x a) (e.symm x b)) = B x (e.symm x a) (e.symm x b) := by simp
  rw [hL, ← Trivialization.symmL_apply (R := ℝ) e hx a,
    ← Trivialization.symmL_apply (R := ℝ) e hx b]

omit [FiniteDimensional ℝ E] in
/-- Evaluating a smooth section of bilinear forms `B` on two smooth vector fields is smooth. -/
theorem contMDiffAt_bilinear_apply
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X Y : (x : M) → TangentSpace I x} {x₀ : M}
    (hB : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x)) x₀)
    (hX : CMDiffAt ∞ (T% X) x₀) (hY : CMDiffAt ∞ (T% Y) x₀) :
    CMDiffAt ∞ (fun x ↦ B x (X x) (Y x)) x₀ := by
  have h : ContMDiffAt I (I.prod 𝓘(ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (B x (X x) (Y x))) x₀ :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (E₃ := Bundle.Trivial M ℝ) hB hX hY
  exact (contMDiffAt_totalSpace_iff.mp h).2

/-- Evaluating `S.g` on two smooth vector fields is smooth. -/
theorem contMDiffAt_g_apply {X Y : (x : M) → TangentSpace I x} {x₀ : M}
    (hX : CMDiffAt ∞ (T% X) x₀) (hY : CMDiffAt ∞ (T% Y) x₀) :
    CMDiffAt ∞ (fun x ↦ S.g x (X x) (Y x)) x₀ :=
  contMDiffAt_bilinear_apply (S.contMDiff x₀) hX hY

/-- **Boundedness of quadratic sublevel sets in finite dimensions.** On a finite-dimensional real
normed space, the set `{v | B v v < 1}` for a continuous positive-definite bilinear form `B` is
von Neumann bounded. -/
theorem isVonNBounded_of_posDef {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    IsVonNBounded ℝ {v : V | B v v < 1} := by
  by_cases hnt : Nontrivial V
  · have hcomp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous (fun v : V ↦ B v v) := B.isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
    obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      simp [h0] at hu₀
    have hm : 0 < B u₀ u₀ := hpos u₀ hu₀_ne
    set R : ℝ := Real.sqrt (1 / B u₀ u₀) + 1
    refine (NormedSpace.isVonNBounded_of_isBounded ℝ
      (Metric.isBounded_ball (x := (0 : V)) (r := R))).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hv0 : v = 0
    · subst hv0; simp only [norm_zero, R]; positivity
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set u : V := ‖v‖⁻¹ • v
      have hu : u ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnv.ne']
      have hle : B u₀ u₀ ≤ B u u := hmin hu
      have hBu : B u u = ‖v‖⁻¹ ^ 2 * B v v := by
        simp only [u, map_smul, smul_apply, smul_eq_mul]; ring
      rw [hBu] at hle
      have hsq : ‖v‖ ^ 2 < 1 / B u₀ u₀ := by
        have h1 : B u₀ u₀ * ‖v‖ ^ 2 ≤ B v v := by
          have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
          have hcancel : ‖v‖⁻¹ ^ 2 * B v v * ‖v‖ ^ 2 = B v v := by field_simp [hnv.ne']
          linarith
        rw [lt_div_iff₀ hm]
        linarith
      have hsqrt : ‖v‖ < Real.sqrt (1 / B u₀ u₀) := by
        rw [← Real.sqrt_sq hnv.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine (NormedSpace.isVonNBounded_of_isBounded ℝ
      (Metric.isBounded_ball (x := (0 : V)) (r := 1))).subset ?_
    intro v _
    rw [Subsingleton.elim v 0, Metric.mem_ball, dist_self]
    exact zero_lt_one

/-- On a finite-dimensional tangent space, the open unit ball `{v | B v v < 1}` of any continuous
positive-definite bilinear form `B` is von Neumann bounded. -/
theorem isVonNBounded_tangentSpace_of_posDef (x : M)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hpos : ∀ v : TangentSpace I x, v ≠ 0 → 0 < B v v) :
    IsVonNBounded ℝ {v : TangentSpace I x | B v v < 1} := by
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
  let B' : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ B (e.symm u) (e.symm w)
            map_add' := fun w₁ w₂ ↦ by simp
            map_smul' := fun r w ↦ by simp }
        map_add' := fun u₁ u₂ ↦ by ext w; simp
        map_smul' := fun r u ↦ by ext w; simp }
  have hB' (u w : E) : B' u w = B (e.symm u) (e.symm w) := rfl
  have hpos' : ∀ u : E, u ≠ 0 → 0 < B' u u := fun u hu ↦ by
    rw [hB']
    exact hpos (e.symm u) (fun h0 ↦ hu (e.symm.injective (h0.trans (map_zero e.symm).symm)))
  have hbdd := (isVonNBounded_of_posDef B' hpos').image (e.symm : E →L[ℝ] TangentSpace I x)
  refine hbdd.subset fun v hv ↦ ?_
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  simpa [hB', e.symm_apply_apply] using hv

/-! ### Canonical Wick-rotated Riemannian metric and complete proper Riemannian metric -/

/-- The bilinear form of the canonical Wick-rotated Riemannian metric at `x`:
`h_S(v, w) = g_x(v, w) - (2 / g_x(T_x, T_x)) * g_x(v, T_x) * g_x(w, T_x)`. -/
def wickInner (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let α : TangentSpace I x →L[ℝ] ℝ := S.g x (S.timeOrientation x)
  S.g x - (2 / S.g x (S.timeOrientation x) (S.timeOrientation x)) • (α.smulRight α)

@[simp]
theorem wickInner_apply (x : M) (v w : TangentSpace I x) :
    S.wickInner x v w =
      S.g x v w - 2 / S.g x (S.timeOrientation x) (S.timeOrientation x) *
        (S.g x (S.timeOrientation x) v * S.g x (S.timeOrientation x) w) := by
  simp only [wickInner, sub_apply, smul_apply, smulRight_apply, smul_eq_mul]

theorem wickInner_symm (x : M) (v w : TangentSpace I x) :
    S.wickInner x v w = S.wickInner x w v := by
  simp only [wickInner_apply, S.symm x v w]
  ring

theorem wickInner_pos (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < S.wickInner x v v := by
  set T := S.timeOrientation x with hT_def
  have hTT : S.g x T T < 0 := S.timeOrientation_timelike x
  set a : ℝ := S.g x T v / S.g x T T
  set u : TangentSpace I x := v - a • T
  have hu : S.g x T u = 0 := by
    simp only [u, a, map_sub, map_smul, smul_eq_mul]; field_simp [hTT.ne]; ring
  have hv_eq : v = a • T + u := by simp [u]
  have hvv : S.g x v v = a ^ 2 * S.g x T T + S.g x u u := by
    conv_lhs => rw [hv_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu, S.symm x u T]; ring
  have hTv : S.g x T v = a * S.g x T T := by
    simp only [a]; field_simp [hTT.ne]
  have hwick : S.wickInner x v v = a ^ 2 * (-S.g x T T) + S.g x u u := by
    rw [wickInner_apply, ← hT_def, hvv, hTv]
    field_simp [hTT.ne]
    ring
  rw [hwick]
  by_cases ha : a = 0
  · have hu_ne : u ≠ 0 := by
      intro h0
      apply hv
      rw [hv_eq, ha, zero_smul, zero_add, h0]
    have hpos := S.posDef_orthogonal_of_timelike hTT hu hu_ne
    simp [ha, hpos]
  · have ha_pos : 0 < a ^ 2 * (-S.g x T T) := mul_pos (sq_pos_of_ne_zero ha) (neg_pos.mpr hTT)
    have hu_nn := S.nonneg_orthogonal_of_timelike hTT hu
    linarith

/-- **Canonical Wick-rotated Riemannian metric.** Every smooth spacetime `(M, g, ∇, T)` carries
a smooth Riemannian metric `h_S(v, w) = g(v, w) - (2 / g(T, T)) g(v, T) g(w, T)`. -/
def wickMetric : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner := S.wickInner
  symm := S.wickInner_symm
  pos := S.wickInner_pos
  isVonNBounded x := isVonNBounded_tangentSpace_of_posDef x (S.wickInner x) (S.wickInner_pos x)
  contMDiff := by
    intro x₀
    refine contMDiffAt_bilinear_of_frame fun a b ↦ ?_
    have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' x₀
    have ha := contMDiffAt_trivFrame (I := I) a hx₀
    have hb := contMDiffAt_trivFrame (I := I) b hx₀
    have hT := S.timeOrientation_contMDiff x₀
    have h1 := S.contMDiffAt_g_apply ha hb
    have h2 := S.contMDiffAt_g_apply hT hT
    have h3 := S.contMDiffAt_g_apply hT ha
    have h4 := S.contMDiffAt_g_apply hT hb
    have hEq : (fun x ↦ S.wickInner x
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b)) =
        fun x ↦ S.g x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b) -
          (2 * (S.g x (S.timeOrientation x) (S.timeOrientation x))⁻¹) *
            (S.g x (S.timeOrientation x) ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a) *
              S.g x (S.timeOrientation x)
                ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b)) := by
      funext x
      rw [S.wickInner_apply, div_eq_mul_inv]
    rw [hEq]
    have h2inv : CMDiffAt ∞ (fun x ↦ (S.g x (S.timeOrientation x) (S.timeOrientation x))⁻¹) x₀ :=
      ((contDiffAt_id.inv (S.timeOrientation_timelike x₀).ne).contMDiffAt).comp x₀ h2
    exact h1.sub ((contMDiffAt_const.mul h2inv).mul (h3.mul h4))

/-- Along every future causal vector `v`, the Wick norm is controlled by `-g(v, T)`:
`h_S(v, v) ≤ 2 * (g(v, T))^2 / (-g(T, T))`. -/
theorem wickInner_le_of_isFutureCausal {x : M} {v : TangentSpace I x}
    (hv : S.IsFutureCausal x v) :
    S.wickInner x v v ≤
      2 * (S.g x (S.timeOrientation x) v) ^ 2 /
        (-S.g x (S.timeOrientation x) (S.timeOrientation x)) := by
  have hTT : S.g x (S.timeOrientation x) (S.timeOrientation x) < 0 := S.timeOrientation_timelike x
  rw [wickInner_apply]
  have h1 : -(2 / S.g x (S.timeOrientation x) (S.timeOrientation x) *
      (S.g x (S.timeOrientation x) v * S.g x (S.timeOrientation x) v)) =
      2 * (S.g x (S.timeOrientation x) v) ^ 2 /
        (-S.g x (S.timeOrientation x) (S.timeOrientation x)) := by
    field_simp [hTT.ne]
  linarith [hv.1.2, h1]

/-- The bilinear form `h_S + df ⊗ df` associated to a smooth function `f : M → ℝ`. -/
def completeInner (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let β : TangentSpace I x →L[ℝ] ℝ := mvfderiv I f x
  S.wickInner x + β.smulRight β

@[simp]
theorem completeInner_apply (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    S.completeInner f x v w =
      S.wickInner x v w + mvfderiv I f x v * mvfderiv I f x w := by
  simp only [completeInner, add_apply, smulRight_apply, smul_apply, smul_eq_mul]

theorem completeInner_symm (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    S.completeInner f x v w = S.completeInner f x w v := by
  simp only [completeInner_apply, S.wickInner_symm x v w, mul_comm]

theorem completeInner_pos (f : M → ℝ) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < S.completeInner f x v v := by
  rw [completeInner_apply]
  have := S.wickInner_pos x v hv
  nlinarith [sq_nonneg (mvfderiv I f x v)]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a smooth function along a smooth vector field is smooth. -/
private lemma contMDiffAt_mvfderiv_apply {f : M → ℝ} {X : (x : M) → TangentSpace I x} {x₀ : M}
    (hf : CMDiffAt ∞ f x₀) (hX : CMDiffAt ∞ (T% X) x₀) :
    CMDiffAt ∞ (fun x ↦ mvfderiv I f x (X x)) x₀ :=
  (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp x₀
    ((hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hX hf)

/-- **Smooth Riemannian metric `h_S + df ⊗ df`.** Adding `df ⊗ df` to the canonical Wick-rotated
metric yields a smooth Riemannian metric whose norm dominates `|df(v)|` at every tangent vector. -/
def completeMetric (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner := S.completeInner f
  symm := S.completeInner_symm f
  pos := S.completeInner_pos f
  isVonNBounded x :=
    isVonNBounded_tangentSpace_of_posDef x (S.completeInner f x) (S.completeInner_pos f x)
  contMDiff := by
    intro x₀
    refine contMDiffAt_bilinear_of_frame fun a b ↦ ?_
    have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' x₀
    have ha := contMDiffAt_trivFrame (I := I) a hx₀
    have hb := contMDiffAt_trivFrame (I := I) b hx₀
    have hwick := contMDiffAt_bilinear_apply (S.wickMetric.contMDiff x₀) ha hb
    have hfa := contMDiffAt_mvfderiv_apply (hf x₀) ha
    have hfb := contMDiffAt_mvfderiv_apply (hf x₀) hb
    have hEq : (fun x ↦ S.completeInner f x
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b)) =
        fun x ↦ S.wickInner x
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b) +
          mvfderiv I f x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a) *
          mvfderiv I f x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b) := by
      funext x
      exact S.completeInner_apply f x _ _
    rw [hEq]
    exact hwick.add (hfa.mul hfb)

/-- Under `completeMetric S f hf`, `|f y - f x|` is bounded above by the Riemannian extended
distance between `x` and `y`. -/
theorem enorm_sub_le_riemannianEDist_completeMetric (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x y : M) :
    letI : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(S.completeMetric f hf).toRiemannianMetric⟩
    ‖f y - f x‖ₑ ≤ riemannianEDist I x y := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).toRiemannianMetric⟩
  simp only [riemannianEDist_def, le_iInf_iff]
  intro γ hγ
  let η : ℝ → M := γ ∘ projIcc 0 1 zero_le_one
  have hη : CMDiff[Icc 0 1] 1 η := contMDiffOn_comp_projIcc_iff.2 hγ
  have hfη : ContDiffOn ℝ 1 (f ∘ η) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp ((hf.of_le (by simp)).comp_contMDiffOn hη)
  have hbound : ‖(f ∘ η) 1 - (f ∘ η) 0‖ₑ ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (f ∘ η) (Icc 0 1) t‖ₑ :=
    eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hfη zero_le_one
  have hη0 : η 0 = x := by simp [η]
  have hη1 : η 1 = y := by simp [η]
  rw [Function.comp_apply, Function.comp_apply, hη0, hη1] at hbound
  refine hbound.trans ?_
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc,
    pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
  have hηd : MDifferentiableWithinAt 𝓘(ℝ) I η (Icc 0 1) t := hη.mdifferentiableOn one_ne_zero t ht
  have hfd : MDifferentiableAt I 𝓘(ℝ) f (η t) := (hf (η t)).mdifferentiableAt (by simp)
  have hcomp : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (f ∘ η) (Icc 0 1) t
      ((mfderiv I 𝓘(ℝ) f (η t)).comp (mfderivWithin 𝓘(ℝ) I η (Icc 0 1) t)) :=
    hfd.hasMFDerivAt.comp_hasMFDerivWithinAt t hηd.hasMFDerivWithinAt
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc 0 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hderiv : derivWithin (f ∘ η) (Icc 0 1) t =
      mvfderiv I f (η t) (mfderivWithin 𝓘(ℝ) I η (Icc 0 1) t 1) := by
    have h1 := hcomp.mfderivWithin hu
    have h2 : derivWithin (f ∘ η) (Icc 0 1) t =
        (NormedSpace.fromTangentSpace (f (η t)))
          (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (f ∘ η) (Icc 0 1) t 1) := by
      simp only [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]
      rfl
    rw [h2, h1]
    rfl
  rw [hderiv]
  set v : TangentSpace I (η t) := mfderivWithin 𝓘(ℝ) I η (Icc 0 1) t 1
  have hnorm : |mvfderiv I f (η t) v| ≤ ‖v‖ := by
    have hinner : ‖v‖ ^ 2 = S.completeInner f (η t) v v := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    have hwick_nn : 0 ≤ S.wickInner (η t) v v := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · exact (S.wickInner_pos (η t) v hv0).le
    have hsq : (mvfderiv I f (η t) v) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hinner, completeInner_apply]
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg v)] at h1
  rw [Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
  exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg v))

omit [FiniteDimensional ℝ E] in
/-- On a connected Hausdorff manifold equipped with any smooth Riemannian metric, the Riemannian
extended distance is finite everywhere. -/
theorem riemannianEDist_ne_top_of_connected [T2Space M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    letI : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    riemannianEDist I x y ≠ ⊤ := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hAopen : IsOpen {z : M | riemannianEDist I x z ≠ ⊤} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    filter_upwards [eventually_riemannianEDist_lt I z zero_lt_one] with w hw
    have htri : riemannianEDist I x w ≤ riemannianEDist I x z + riemannianEDist I z w :=
      riemannianEDist_triangle
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hz, ne_top_of_lt (hw.trans ENNReal.one_lt_top)⟩) htri
  have hAcopen : IsOpen {z : M | riemannianEDist I x z ≠ ⊤}ᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hz
    filter_upwards [eventually_riemannianEDist_lt I z zero_lt_one] with w hw
    simp only [mem_compl_iff, mem_ofPred_eq, not_not]
    by_contra hxw
    have htri : riemannianEDist I x z ≤ riemannianEDist I x w + riemannianEDist I w z :=
      riemannianEDist_triangle
    have hcomm : riemannianEDist I w z = riemannianEDist I z w := riemannianEDist_comm
    rw [hz, hcomm] at htri
    exact (lt_of_le_of_lt htri
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hxw, hw.trans ENNReal.one_lt_top⟩)).ne rfl
  have hclopen : IsClopen {z : M | riemannianEDist I x z ≠ ⊤} :=
    ⟨isOpen_compl_iff.mp hAcopen, hAopen⟩
  have hne : {z : M | riemannianEDist I x z ≠ ⊤}.Nonempty :=
    ⟨x, by simp [riemannianEDist_self]⟩
  have huniv : {z : M | riemannianEDist I x z ≠ ⊤} = univ := hclopen.eq_univ hne
  have hy : y ∈ {z : M | riemannianEDist I x z ≠ ⊤} := by rw [huniv]; exact mem_univ y
  exact hy

/-- **Riemannian metric space on a connected spacetime.** Given a smooth function `f : M → ℝ`, the
Riemannian distance of `completeMetric S f hf` defines a `MetricSpace M` whose topology is
definitionally equal to the manifold topology. When `f` has compact sublevel sets, this metric
space is proper (see `properSpace_completeMetricSpace`). -/
@[reducible] def completeMetricSpace [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) : MetricSpace M :=
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  letI : T3Space M := inferInstance
  letI : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).inner, (S.completeMetric f hf).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  EMetricSpace.toMetricSpace (riemannianEDist_ne_top_of_connected (S.completeMetric f hf))

/-- Every closed ball of `completeMetricSpace` is compact when `f` has compact sublevel sets. -/
theorem properSpace_completeMetricSpace [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) :
    letI : MetricSpace M := S.completeMetricSpace f hf
    ProperSpace M := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).inner, (S.completeMetric f hf).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let _ : MetricSpace M := S.completeMetricSpace f hf
  refine ⟨fun x r ↦ ?_⟩
  refine (hexh (f x + max r 0)).of_isClosed_subset Metric.isClosed_closedBall fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_comm] at hy
  have h1 : ‖f y - f x‖ₑ ≤ riemannianEDist I x y :=
    S.enorm_sub_le_riemannianEDist_completeMetric f hf x y
  have h2 : riemannianEDist I x y = edist x y := rfl
  rw [h2, edist_dist, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
  have hle : f y - f x ≤ r := (le_abs_self _).trans (h1.trans hy)
  change f y ≤ f x + max r 0
  linarith [le_max_left r 0]

end Spacetime

end Lorentzian
