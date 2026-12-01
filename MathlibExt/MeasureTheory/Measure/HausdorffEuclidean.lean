/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import MathlibExt.Geometry.Manifold.Riemannian.Volume
import MathlibExt.MeasureTheory.Geometry.Isodiametric
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hausdorff measure on Euclidean space

Mathlib's `d`-dimensional Hausdorff measure `μH[d]` gives a set of diameter `r` the content `r ^ d`,
with no normalising constant. On `ℝᵈ = EuclideanSpace ℝ (Fin d)` it is translation invariant;
invariance alone does not make a measure a multiple of Lebesgue measure (counting measure on `ℝ` is
invariant), and here the proportionality follows from the matching covering and isodiametric bounds
below. Mathlib does not compute the multiple: its Euclidean Hausdorff measure `μHE[d]` is defined by
rescaling `μH[d]` by the unevaluated constant `addHaarScalarFactor volume μH[d]`. This file computes
that constant:
```
μH[d] = (2 ^ d / ω_d) • volume,
```
where `ω_d = volume (ball 0 1)` is the volume of the Euclidean unit ball. The upper bound comes from
covers by small balls with almost optimal total volume (Besicovitch's covering theorem); the lower
bound is the isodiametric inequality. Consequently `μHE[d] = (ω_d / 2 ^ d) • μH[d]` on every
extended metric space, and the normalised Hausdorff measure `Manifold.normalizedHausdorffMeasure`
is Mathlib's `μHE`; in particular it is Lebesgue measure on every finite-dimensional real inner
product space, which is also its Riemannian volume.

## Main declarations

* `MathlibExt.EuclideanSpace.hausdorffMeasure_eq_smul_volume`: `μH[d] = (2 ^ d / ω_d) • volume` on
  `EuclideanSpace ℝ (Fin d)`, in every dimension `d`, including `0`.
* `MathlibExt.EuclideanSpace.hausdorffMeasure_closedBall`, `..._ball`, `..._ball_zero_one`: a
  Euclidean ball of radius `r` has `μH[d]`-measure `(2r) ^ d`; the unit ball has measure `2 ^ d`.
* `MathlibExt.EuclideanSpace.addHaarScalarFactor_volume_hausdorffMeasure`: the value
  `ω_d / 2 ^ d` of the constant in Mathlib's definition of `μHE[d]`.
* `MathlibExt.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure`: `μHE[d] = (ω_d / 2 ^ d) • μH[d]`
  on every extended metric space.
* `MathlibExt.InnerProductSpace.hausdorffMeasure_eq_smul_volume`: on a real inner product space `V`
  of finite dimension `n`, `μH[n] = (2 ^ n / ω_n) • volume`.
* `Manifold.normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure`,
  `Manifold.normalizedHausdorffMeasure_innerProductSpace` and
  `Manifold.riemannianVolume_innerProductSpace`: the normalised Hausdorff measure is `μHE`, and on a
  finite-dimensional real inner product space it, and so the Riemannian volume, is Lebesgue
  measure.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, Section 2.2 (where `ℋⁿ = ℒⁿ` is proved for the normalised Hausdorff measure).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Module
open scoped ENNReal NNReal Manifold

namespace MathlibExt.EuclideanSpace

/-- Upper bound: covers by small balls whose total volume is almost the volume of the set. -/
private theorem hausdorffMeasure_le (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    μH[n] s ≤ 2 ^ n / volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * volume s := by
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
  have hωtop : ω ≠ ⊤ := measure_ball_lt_top.ne
  set c : ℝ≥0∞ := 2 ^ n / ω
  have hctop : c ≠ ⊤ := ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hω0
  have hc0 : c ≠ 0 := (ENNReal.div_pos_iff.mpr ⟨pow_ne_zero _ two_ne_zero, hωtop⟩).ne'
  by_cases hs : volume s = ⊤
  · rw [hs, ENNReal.mul_top hc0]
    exact le_top
  set margin : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hmargin : ∀ k, 0 < margin k := fun k => by positivity
  set error : ℕ → ℝ≥0∞ := fun k => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have herror : ∀ k, error k ≠ 0 := fun k => ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hcover : ∀ k, ∃ (t : Set (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n) → ℝ),
      t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, r x ∈ Set.Ioo 0 (margin k)) ∧
      s ⊆ ⋃ x ∈ t, closedBall x (r x) ∧
      ∑' x : t, volume (closedBall (x : EuclideanSpace ℝ (Fin n)) (r x)) ≤ volume s + error k := by
    intro k
    refine Besicovitch.exists_closedBall_covering_tsum_measure_le volume (herror k)
      (fun _ => Set.Ioo 0 (margin k)) s fun x _ δ hδ => ?_
    refine ⟨min (margin k) δ / 2, ⟨by have := hmargin k; positivity, ?_⟩, by positivity, ?_⟩
    · have := min_le_left (margin k) δ
      linarith [lt_min (hmargin k) hδ]
    · have := min_le_right (margin k) δ
      linarith [lt_min (hmargin k) hδ]
  choose t r htc _ hr hts hsum using hcover
  have : ∀ k, Countable (t k) := fun k => (htc k).to_subtype
  have hlim :
      Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (2 * margin k)) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    rw [mul_zero] at h
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h
  have hdiam : ∀ k (x : t k), ediam (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) ≤
      ENNReal.ofReal (2 * r k x) := by
    intro k x
    apply ediam_le_of_forall_dist_le
    intro y hy z hz
    rw [mem_closedBall] at hy hz
    linarith [dist_triangle_right y z (x : EuclideanSpace ℝ (Fin n))]
  have hmain := hausdorffMeasure_le_liminf_tsum (n : ℝ) s (l := Filter.atTop)
    (fun k => ENNReal.ofReal (2 * margin k)) hlim
    (fun k (x : t k) => closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x))
    (Filter.Eventually.of_forall fun k x => (hdiam k x).trans
      (ENNReal.ofReal_le_ofReal (by linarith [(hr k x x.2).2])))
    (Filter.Eventually.of_forall fun k => (hts k).trans (by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hyx⟩))
  refine hmain.trans ?_
  have hball : ∀ k (x : t k), ediam (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) ^ (n : ℝ) ≤
      c * volume (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) := by
    intro k x
    have hr0 : 0 ≤ r k x := (hr k x x.2).1.le
    rw [addHaar_closedBall volume _ hr0, finrank_euclideanSpace_fin, ENNReal.rpow_natCast]
    calc ediam (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) ^ n
        ≤ ENNReal.ofReal (2 * r k x) ^ n := by
          gcongr
          exact hdiam k x
      _ = 2 ^ n * ENNReal.ofReal (r k x ^ n) := by
          rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      _ = c * (ENNReal.ofReal (r k x ^ n) * ω) := by
          rw [mul_comm (ENNReal.ofReal _) ω, ← mul_assoc, ENNReal.div_mul_cancel hω0 hωtop]
  have hterm : ∀ k, ∑' x : t k, ediam (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) ^ (n : ℝ)
      ≤ c * (volume s + error k) := by
    intro k
    calc _ ≤ ∑' x : t k, c * volume (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) :=
          tsum_le_tsum (hball k)
      _ = c * ∑' x : t k, volume (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) :=
          ENNReal.tsum_mul_left
      _ ≤ c * (volume s + error k) := by
          gcongr
          exact hsum k
  have hlimit : Filter.Tendsto (fun k => c * (volume s + error k)) Filter.atTop
      (nhds (c * volume s)) := by
    have herrlim : Filter.Tendsto error Filter.atTop (nhds 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [error, Function.comp_def] using this
    have h := ENNReal.Tendsto.const_mul (tendsto_const_nhds.add herrlim) (Or.inr hctop) (a := c)
      (f := Filter.atTop) (m := fun k => volume s + error k)
    simpa using h
  calc Filter.liminf (fun k => ∑' x : t k,
        ediam (closedBall (x : EuclideanSpace ℝ (Fin n)) (r k x)) ^ (n : ℝ)) Filter.atTop
      ≤ Filter.liminf (fun k => c * (volume s + error k)) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hterm)
    _ = c * volume s := hlimit.liminf_eq

private theorem two_pow_div_mul_div_two_pow (n : ℕ) :
    (2 : ℝ≥0∞) ^ n / volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) = 1 := by
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
  have hωtop : ω ≠ ⊤ := measure_ball_lt_top.ne
  have h20 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2top : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc _ = ((2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n)⁻¹) * (ω * ω⁻¹) := by ring
    _ = 1 := by rw [ENNReal.mul_inv_cancel h20 h2top, ENNReal.mul_inv_cancel hω0 hωtop, one_mul]

/-- Lower bound: the isodiametric inequality bounds the volume of each set of a cover by the
`μH[n]`-content of that set. -/
private theorem smul_volume_le_hausdorffMeasure (n : ℕ) :
    (2 ^ n / volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) •
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤ μH[n] := by
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hone : (2 : ℝ≥0∞) ^ n / ω * (ω / 2 ^ n) = 1 := two_pow_div_mul_div_two_pow n
  apply le_hausdorffMeasure (n : ℝ) _ 1 one_pos
  intro s _
  rw [smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
  calc _ ≤ (2 : ℝ≥0∞) ^ n / ω * (ω / 2 ^ n * ediam s ^ n) := by
        gcongr
        exact isodiametric_inequality s
    _ = ediam s ^ n := by rw [← mul_assoc, hone, one_mul]

/-- **Hausdorff measure on Euclidean space.** On `ℝᵈ = EuclideanSpace ℝ (Fin d)`, the
`d`-dimensional Hausdorff measure (with Mathlib's normalisation, in which a set of diameter `r` has
content `r ^ d`) is `2 ^ d / ω_d` times Lebesgue measure, where `ω_d` is the volume of the unit
ball. This holds in every dimension `d`, including `d = 0`. -/
theorem hausdorffMeasure_eq_smul_volume (d : ℕ) :
    (μH[d] : Measure (EuclideanSpace ℝ (Fin d))) =
      (2 ^ d / volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) • volume := by
  refine le_antisymm (fun s => ?_) (smul_volume_le_hausdorffMeasure d)
  rw [smul_apply, smul_eq_mul]
  exact hausdorffMeasure_le d s

/-- A closed Euclidean ball of radius `r ≥ 0` in `ℝᵈ` has `d`-dimensional Hausdorff measure
`(2r) ^ d`. -/
theorem hausdorffMeasure_closedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    μH[d] (closedBall x r) = ENNReal.ofReal (2 * r) ^ d := by
  have hω0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos volume _ one_pos).ne'
  have hωtop : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [hausdorffMeasure_eq_smul_volume, smul_apply, smul_eq_mul, addHaar_closedBall volume x hr,
    finrank_euclideanSpace_fin, mul_comm (ENNReal.ofReal _), ← mul_assoc,
    ENNReal.div_mul_cancel hω0 hωtop, ENNReal.ofReal_mul zero_le_two, mul_pow,
    ENNReal.ofReal_pow hr, ENNReal.ofReal_ofNat]

/-- An open Euclidean ball of radius `r > 0` in `ℝᵈ` has `d`-dimensional Hausdorff measure
`(2r) ^ d`. -/
theorem hausdorffMeasure_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    μH[d] (ball x r) = ENNReal.ofReal (2 * r) ^ d := by
  have hω0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos volume _ one_pos).ne'
  have hωtop : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [hausdorffMeasure_eq_smul_volume, smul_apply, smul_eq_mul, addHaar_ball_of_pos volume x hr,
    finrank_euclideanSpace_fin, mul_comm (ENNReal.ofReal _), ← mul_assoc,
    ENNReal.div_mul_cancel hω0 hωtop, ENNReal.ofReal_mul zero_le_two, mul_pow,
    ENNReal.ofReal_pow hr.le, ENNReal.ofReal_ofNat]

/-- The open unit ball of `ℝᵈ` has `d`-dimensional Hausdorff measure `2 ^ d`. -/
theorem hausdorffMeasure_ball_zero_one (d : ℕ) :
    μH[d] (ball (0 : EuclideanSpace ℝ (Fin d)) 1) = 2 ^ d := by
  have hω0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos volume _ one_pos).ne'
  have hωtop : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [hausdorffMeasure_eq_smul_volume, smul_apply, smul_eq_mul, ENNReal.div_mul_cancel hω0 hωtop]

/-- The constant `addHaarScalarFactor volume μH[d]` with which Mathlib defines the Euclidean
Hausdorff measure `μHE[d]` equals `ω_d / 2 ^ d`, where `ω_d` is the volume of the unit ball of
`ℝᵈ`. -/
theorem addHaarScalarFactor_volume_hausdorffMeasure (d : ℕ) :
    (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d := by
  have h := congr($(isAddLeftInvariant_eq_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]) (ball 0 1))
  rw [smul_apply, hausdorffMeasure_ball_zero_one, ENNReal.smul_def, smul_eq_mul] at h
  rw [ENNReal.eq_div_iff (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    mul_comm, h]

end MathlibExt.EuclideanSpace

namespace MathlibExt

/-- **Euclidean Hausdorff measure as a multiple of `μH`.** On every extended metric space `X`
with its Borel σ-algebra, Mathlib's Euclidean Hausdorff measure `μHE[d]` is `ω_d / 2 ^ d` times the
`d`-dimensional Hausdorff measure `μH[d]`, where `ω_d` is the volume of the unit ball of `ℝᵈ`. -/
theorem euclideanHausdorffMeasure_eq_smul_hausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (d : ℕ) :
    (μHE[d] : Measure X) = (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d) • μH[d] := by
  rw [euclideanHausdorffMeasure_def, ENNReal.smul_def,
    EuclideanSpace.addHaarScalarFactor_volume_hausdorffMeasure]

/-- **Hausdorff measure on an inner product space.** On a real inner product space `V` of finite
dimension `n`, with its Borel σ-algebra, the `n`-dimensional Hausdorff measure is `2 ^ n / ω_n`
times Lebesgue measure, where `ω_n` is the volume of the unit ball of `ℝⁿ`. -/
theorem InnerProductSpace.hausdorffMeasure_eq_smul_volume {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (μH[finrank ℝ V] : Measure V) =
      (2 ^ finrank ℝ V / volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ V))) 1)) • volume := by
  set n := finrank ℝ V
  have hV : (volume : Measure V) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) • μH[n] := by
    rw [← _root_.InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := V),
      euclideanHausdorffMeasure_eq_smul_hausdorffMeasure]
  rw [hV, smul_smul, EuclideanSpace.two_pow_div_mul_div_two_pow, one_smul]

end MathlibExt

namespace Manifold

/-- The normalised Hausdorff measure `normalizedHausdorffMeasure n X` of an extended metric space
`X` is Mathlib's Euclidean Hausdorff measure `μHE[n]`. -/
theorem normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure (n : ℕ) (X : Type*)
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    normalizedHausdorffMeasure n X = μHE[n] := by
  rw [normalizedHausdorffMeasure, MathlibExt.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure]

/-- On a real inner product space `V` of finite dimension `n`, with its Borel σ-algebra, the
normalised `n`-dimensional Hausdorff measure is Lebesgue measure. -/
theorem normalizedHausdorffMeasure_innerProductSpace (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    normalizedHausdorffMeasure (finrank ℝ V) V = volume := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- The normalised `n`-dimensional Hausdorff measure of `ℝⁿ = EuclideanSpace ℝ (Fin n)` is
Lebesgue measure. -/
theorem normalizedHausdorffMeasure_euclideanSpace (n : ℕ) :
    normalizedHausdorffMeasure n (EuclideanSpace ℝ (Fin n)) = volume := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- The Riemannian volume of a finite-dimensional real inner product space `V`, viewed as a
Riemannian manifold with its constant metric and its usual distance, is Lebesgue measure. -/
theorem riemannianVolume_innerProductSpace (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    riemannianVolume 𝓘(ℝ, V) V = volume :=
  normalizedHausdorffMeasure_innerProductSpace V

end Manifold
