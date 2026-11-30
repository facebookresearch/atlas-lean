/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Connected.HausdorffMeasure

/-!
# The length of a circle

This file computes the one-dimensional Hausdorff measure of circles and circular arcs.

* `Complex.hausdorffMeasure_image_circleMap_Icc`: the arc `circleMap c R '' Icc a b` of the circle
  of radius `|R|` around `c` in `ℂ`, with `a ≤ b ≤ a + 2π`, has one-dimensional Hausdorff measure
  `|R| (b - a)`.
* `Complex.hausdorffMeasure_sphere`: the circle `sphere c R` in `ℂ` has one-dimensional Hausdorff
  measure `ENNReal.ofReal (2πR)`, that is `2πR` for `R ≥ 0`; for `R < 0` the sphere is empty and
  both sides are `0`.
* `Isometry.hausdorffMeasure_image_sphere_complex`: the same holds for the image of a circle of
  `ℂ` under an isometry into any (extended) metric space.
* `MeasureTheory.hausdorffMeasure_sphere_of_finrank_eq_two`: the same holds for a sphere of radius
  `R` in a Euclidean affine plane, i.e. a metric space that is an affine space over a real inner
  product space of dimension two.

The proof of the arc formula combines three Mathlib facts. `lipschitzWith_circleMap` and
`LipschitzWith.hausdorffMeasure_image_le` bound the measure from above by `|R| (b - a)`.
`IsPreconnected.edist_le_hausdorffMeasure` bounds from below the measure of each of `n` disjoint
sub-arcs of angle `(b - a) / n`, whose disjointness comes from `injOn_circleMap_of_abs_sub_le'`,
by the distance between its endpoints. Finally `Real.tendsto_sin_div_nhdsNE_zero` evaluates the
limit, as `n → ∞`, of the resulting lower bounds `2 |R| n sin ((b - a) / (2n))`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Theorem 1.4 (circumference theorem).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Set Filter Real

open scoped Topology ENNReal NNReal MeasureTheory

namespace Complex

/-- The chord between two points of the circle `circleMap c R`. -/
private theorem norm_circleMap_sub_circleMap (c : ℂ) (R θ φ : ℝ) :
    ‖circleMap c R θ - circleMap c R φ‖ = 2 * |R| * |Real.sin ((θ - φ) / 2)| := by
  have h := norm_circleMap_sub_circleMap_sq c R R θ φ
  have hcos : Real.cos (θ - φ) = 1 - 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
    set x := (θ - φ) / 2
    have h1 := Real.cos_sq_add_sin_sq x
    rw [show θ - φ = 2 * x by ring, Real.cos_two_mul]
    linarith
  rw [hcos] at h
  have h' : ‖circleMap c R θ - circleMap c R φ‖ ^ 2 =
      (2 * |R| * |Real.sin ((θ - φ) / 2)|) ^ 2 := by
    rw [h, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'

/-- Lower bound for the one-dimensional Hausdorff measure of a half-open arc by the total length of
the chords of `n` pieces of equal angle. -/
private theorem le_hausdorffMeasure_image_circleMap_Ico (c : ℂ) (R : ℝ) {a b : ℝ} (hab : a < b)
    (h2π : b - a ≤ 2 * π) {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (n * (2 * |R| * Real.sin ((b - a) / (2 * n)))) ≤
      μH[1] (circleMap c R '' Ico a b) := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set δ := (b - a) / n with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hab) hn0
  have hδπ : δ ≤ π := by
    rw [hδ, div_le_iff₀ hn0]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  set t : ℕ → ℝ := fun i ↦ a + i * δ with ht
  have ht_succ (i : ℕ) : t (i + 1) = t i + δ := by simp only [ht]; push_cast; ring
  have ht_le (i : ℕ) (hi : i ≤ n) : t i ≤ b := by
    have : (i : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ0.le
    have hnδ : (n : ℝ) * δ = b - a := by rw [hδ]; field_simp
    simp only [ht]
    linarith
  have ha_le (i : ℕ) : a ≤ t i := by simp only [ht]; nlinarith [hδ0]
  -- The pieces of the arc.
  let A : ℕ → Set ℂ := fun i ↦ circleMap c R '' Ico (t i) (t (i + 1))
  have hA_sub : (⋃ i ∈ Finset.range n, A i) ⊆ circleMap c R '' Ico a b := by
    simp only [iUnion_subset_iff, Finset.mem_range]
    intro i hi
    refine image_mono (Ico_subset_Ico (ha_le i) (ht_le (i + 1) hi))
  have hA_disj : (Finset.range n : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss'⟩
    have hsI : s ∈ Ico a b := ⟨(ha_le i).trans hs.1, hs.2.trans_le (ht_le (i + 1) hi)⟩
    have hs'I : s' ∈ Ico a b := ⟨(ha_le j).trans hs'.1, hs'.2.trans_le (ht_le (j + 1) hj)⟩
    have heq : s' = s := injOn_circleMap_of_abs_sub_le' hR h2π hs'I hsI hss'
    subst heq
    have hmono {k l : ℕ} (hkl : k ≤ l) : t k ≤ t l := by
      simp only [ht]
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      nlinarith [hδ0]
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hs.2, hs'.1, hmono (show i + 1 ≤ j by omega)]
    · linarith [hs.1, hs'.2, hmono (show j + 1 ≤ i by omega)]
  have hA_eq (i : ℕ) :
      A i = circleMap c R '' Icc (t i) (t (i + 1)) \ {circleMap c R (t (i + 1))} := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, Ico_subset_Icc_self hs, rfl⟩, fun h ↦ ?_⟩
      have h' := eq_of_circleMap_eq hR (by rw [ht_succ] at hs ⊢; rw [abs_lt]; constructor <;>
        linarith [hs.1, hs.2, Real.pi_pos]) h
      exact hs.2.ne h'
    · rintro ⟨⟨s, hs, rfl⟩, hne⟩
      refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h ↦ hne ?_⟩, rfl⟩
      rw [h]
      rfl
  have hA_meas (i : ℕ) : MeasurableSet (A i) := by
    rw [hA_eq]
    exact ((isCompact_Icc.image (continuous_circleMap c R)).isClosed.measurableSet).diff
      (measurableSet_singleton _)
  -- Each piece has measure at least the length of its chord.
  have hsin : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hA_ge (i : ℕ) : ENNReal.ofReal (2 * |R| * Real.sin (δ / 2)) ≤ μH[1] (A i) := by
    have := MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one' ℝ)
    have hconn : IsPreconnected (circleMap c R '' Icc (t i) (t (i + 1))) :=
      isPreconnected_Icc.image _ (continuous_circleMap c R).continuousOn
    have hle : t i ≤ t (i + 1) := by rw [ht_succ]; linarith
    calc ENNReal.ofReal (2 * |R| * Real.sin (δ / 2))
        = edist (circleMap c R (t i)) (circleMap c R (t (i + 1))) := by
          rw [edist_dist, dist_eq_norm, norm_circleMap_sub_circleMap, ht_succ,
            show (t i - (t i + δ)) / 2 = -(δ / 2) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg hsin]
      _ ≤ μH[1] (circleMap c R '' Icc (t i) (t (i + 1))) :=
          hconn.edist_le_hausdorffMeasure ⟨t i, left_mem_Icc.2 hle, rfl⟩
            ⟨t (i + 1), right_mem_Icc.2 hle, rfl⟩
      _ ≤ μH[1] (A i ∪ {circleMap c R (t (i + 1))}) := by
          refine MeasureTheory.measure_mono fun z hz ↦ ?_
          by_cases h : z = circleMap c R (t (i + 1))
          · exact Or.inr h
          · exact Or.inl (by rw [hA_eq]; exact ⟨hz, h⟩)
      _ ≤ μH[1] (A i) + μH[1] {circleMap c R (t (i + 1))} := MeasureTheory.measure_union_le _ _
      _ = μH[1] (A i) := by rw [MeasureTheory.measure_singleton, add_zero]
  have hsin_eq : Real.sin ((b - a) / (2 * n)) = Real.sin (δ / 2) := by
    congr 1
    rw [hδ]
    field_simp
  calc ENNReal.ofReal (n * (2 * |R| * Real.sin ((b - a) / (2 * n))))
      = ∑ _i ∈ Finset.range n, ENNReal.ofReal (2 * |R| * Real.sin (δ / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsin_eq,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ ∑ i ∈ Finset.range n, μH[1] (A i) := Finset.sum_le_sum fun i _ ↦ hA_ge i
    _ = μH[1] (⋃ i ∈ Finset.range n, A i) :=
        (MeasureTheory.measure_biUnion_finset hA_disj fun i _ ↦ hA_meas i).symm
    _ ≤ μH[1] (circleMap c R '' Ico a b) := MeasureTheory.measure_mono hA_sub

/-- The sequence `n ↦ 2 n sin (L / (2n))` tends to `L`. -/
private theorem tendsto_mul_sin_div (L : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.sin (L / (2 * n)))) atTop (𝓝 L) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  have hx : Tendsto (fun n : ℕ ↦ L / (2 * n)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (tendsto_const_div_atTop_nhds_zero_nat (L / 2))
      refine this.congr fun n ↦ ?_
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_ne_zero hL (by positivity)
  have h := (Real.tendsto_sin_div_nhdsNE_zero.comp hx).const_mul L
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

/-- The arc `circleMap c R '' Icc a b` of the circle of radius `|R|` around `c` in `ℂ`, with
`a ≤ b ≤ a + 2π`, has one-dimensional Hausdorff measure `|R| (b - a)`. -/
theorem hausdorffMeasure_image_circleMap_Icc (c : ℂ) (R : ℝ) {a b : ℝ} (hab : a ≤ b)
    (h2π : b - a ≤ 2 * π) :
    μH[1] (circleMap c R '' Icc a b) = ENNReal.ofReal (|R| * (b - a)) := by
  refine le_antisymm ?_ ?_
  · calc μH[1] (circleMap c R '' Icc a b)
        ≤ (Real.nnabs R : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc a b) :=
          (lipschitzWith_circleMap c R).hausdorffMeasure_image_le zero_le_one _
      _ = ENNReal.ofReal (|R| * (b - a)) := by
          rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one,
            ENNReal.ofReal_mul (abs_nonneg R), ← Real.coe_nnabs, ENNReal.ofReal_coe_nnreal]
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n * (2 * |R| * Real.sin ((b - a) / (2 * n)))))
      atTop (𝓝 (ENNReal.ofReal (|R| * (b - a)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine ((tendsto_mul_sin_div (b - a)).const_mul |R|).congr fun n ↦ ?_
    ring
  refine le_of_tendsto hlim ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  exact (le_hausdorffMeasure_image_circleMap_Ico c R hab h2π hn).trans
    (MeasureTheory.measure_mono (image_mono Ico_subset_Icc_self))

/-- The circle of radius `R` around `c` in `ℂ` has one-dimensional Hausdorff measure
`ENNReal.ofReal (2πR)`, that is `2πR` for `R ≥ 0`; for `R < 0` the sphere is empty and both sides
are `0`. -/
theorem hausdorffMeasure_sphere (c : ℂ) (R : ℝ) :
    μH[1] (sphere c R) = ENNReal.ofReal (2 * π * R) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [sphere_eq_empty_of_neg hR, MeasureTheory.measure_empty,
      ENNReal.ofReal_of_nonpos (by nlinarith [Real.pi_pos])]
  have hsph : sphere c R = circleMap c R '' Icc 0 (2 * π) := by
    refine Subset.antisymm ?_ ?_
    · rw [← abs_of_nonneg hR, ← image_circleMap_Ioc, abs_of_nonneg hR]
      exact image_mono Ioc_subset_Icc_self
    · rw [← abs_of_nonneg hR, ← range_circleMap, abs_of_nonneg hR]
      exact image_subset_range _ _
  rw [hsph, hausdorffMeasure_image_circleMap_Icc c R (by positivity) (by linarith),
    abs_of_nonneg hR]
  ring_nf

end Complex

/-- Let `f` be an isometry from `ℂ` to an (extended) metric space. The image under `f` of the
circle of radius `R` around `c` has one-dimensional Hausdorff measure `ENNReal.ofReal (2πR)`, that
is `2πR` for `R ≥ 0`; for `R < 0` the circle is empty and both sides are `0`. -/
theorem Isometry.hausdorffMeasure_image_sphere_complex {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℂ → X} (hf : Isometry f) (c : ℂ) (R : ℝ) :
    μH[1] (f '' sphere c R) = ENNReal.ofReal (2 * π * R) := by
  rw [hf.hausdorffMeasure_image (Or.inl zero_le_one), Complex.hausdorffMeasure_sphere]

namespace MeasureTheory

/-- Let `P` be a metric space that is an affine space over a real inner product space `V` of
dimension two, i.e. a Euclidean affine plane. The sphere of radius `R` around a point `c` of `P`
has one-dimensional Hausdorff measure `ENNReal.ofReal (2πR)`, that is `2πR` for `R ≥ 0`; for
`R < 0` the sphere is empty and both sides are `0`. -/
theorem hausdorffMeasure_sphere_of_finrank_eq_two {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P]
    [BorelSpace P] (hV : Module.finrank ℝ V = 2) (c : P) (R : ℝ) :
    μH[1] (sphere c R) = ENNReal.ofReal (2 * π * R) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let e : ℂ ≃ₗᵢ[ℝ] V :=
    Complex.orthonormalBasisOneI.equiv (stdOrthonormalBasis ℝ V) (finCongr hV.symm)
  let f : ℂ → P := fun z ↦ e z +ᵥ c
  have hf : Isometry f := Isometry.of_dist_eq fun z w ↦ by
    simp only [f, dist_vadd_cancel_right, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
  have himage : sphere c R = f '' sphere 0 R := by
    ext p
    simp only [mem_sphere, mem_image, f]
    constructor
    · intro hp
      refine ⟨e.symm (p -ᵥ c), ?_, by simp⟩
      rw [dist_zero_right, LinearIsometryEquiv.norm_map, ← dist_eq_norm_vsub V, hp]
    · rintro ⟨z, hz, rfl⟩
      rw [dist_vadd_left, LinearIsometryEquiv.norm_map, ← dist_zero_right, hz]
  rw [himage, hf.hausdorffMeasure_image_sphere_complex]

end MeasureTheory
