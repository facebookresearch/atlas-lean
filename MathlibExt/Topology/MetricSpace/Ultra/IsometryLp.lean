/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Bases
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Proper ultrametric spaces embed isometrically into `ℓᵖ`

Every proper ultrametric space `X` embeds isometrically into `ℓᵖ(ℕ, ℝ)` for every real `p ≥ 1`.

The coordinates are indexed by the countably many nonempty compact open sets of `X` (the balls of
an ultrametric space are clopen). The coordinate of `x` at such a set `s` is a weighted indicator
of the radial shell of `x` around a chosen centre of `s`; for two points, the coordinates where
they differ cut `[0, dist x y)` into disjoint pieces whose `p`-th powers add up to
`dist x y ^ p`.

## Main results

* `IsUltrametricDist.exists_norm_sub_eq_dist_lp`: the isometric embedding.
-/

@[expose] public section

open Set Metric MeasureTheory

noncomputable section

namespace UltrametricEmbedding

private def Index (X : Type*) [TopologicalSpace X] :=
  {s : Set X // IsCompact s ∧ IsOpen s ∧ s.Nonempty}

private instance index_countable (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    Countable (Index X) := by
  classical
  have h (s : Index X) : ∃ t : Finset (TopologicalSpace.countableBasis X),
      s.val = (t : Set (TopologicalSpace.countableBasis X)).sUnion :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
      (TopologicalSpace.isBasis_countableBasis X) s.val s.property.1 s.property.2.1
  choose f hf using h
  have hinj : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    rw [hf s, hf t, hst]
  exact hinj.countable

private def center {X : Type*} [TopologicalSpace X] (s : Index X) : X :=
  s.property.2.2.some

private lemma center_mem {X : Type*} [TopologicalSpace X] (s : Index X) :
    center s ∈ s.val :=
  s.property.2.2.some_mem

private def radialSet {X : Type*} [MetricSpace X] (p : ℝ) (s : Index X) : Set ℝ :=
  {t | 0 < t ∧ ball (center s) (t ^ p⁻¹) = s.val}

private lemma radialSet_measurable {X : Type*} [MetricSpace X] {p : ℝ} (hp : 0 < p)
    (s : Index X) : MeasurableSet (radialSet p s) := by
  apply Set.OrdConnected.measurableSet
  refine ⟨fun a ha b hb c hc => ?_⟩
  refine ⟨lt_of_lt_of_le ha.1 hc.1, ?_⟩
  apply Subset.antisymm
  · calc
      ball (center s) (c ^ p⁻¹) ⊆ ball (center s) (b ^ p⁻¹) :=
        ball_subset_ball (Real.rpow_le_rpow (le_of_lt (ha.1.trans_le hc.1)) hc.2
          (inv_nonneg.mpr hp.le))
      _ = s.val := hb.2
  · calc
      s.val = ball (center s) (a ^ p⁻¹) := ha.2.symm
      _ ⊆ ball (center s) (c ^ p⁻¹) :=
        ball_subset_ball (Real.rpow_le_rpow ha.1.le hc.1 (inv_nonneg.mpr hp.le))

private lemma radialSet_recenter {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {p t : ℝ} {s : Index X} (ht : t ∈ radialSet p s) {x : X} (hx : x ∈ s.val) :
    ball x (t ^ p⁻¹) = s.val := by
  have hx' : x ∈ ball (center s) (t ^ p⁻¹) := ht.2.symm ▸ hx
  exact (IsUltrametricDist.ball_eq_of_mem hx').symm.trans ht.2

private def ballIndex {X : Type*} [MetricSpace X] [ProperSpace X] [IsUltrametricDist X]
    (x : X) (r : ℝ) (hr : 0 < r) : Index X :=
  ⟨ball x r,
    (isCompact_closedBall x r).of_isClosed_subset
      (IsUltrametricDist.isClosed_ball x r) ball_subset_closedBall,
    isOpen_ball, ⟨x, mem_ball_self hr⟩⟩

private def cutSet {X : Type*} [MetricSpace X] (p : ℝ) (x y : X) (s : Index X) : Set ℝ := by
  classical
  exact if x ∈ s.val ∧ y ∉ s.val then radialSet p s else ∅

private lemma mem_cutSet {X : Type*} [MetricSpace X] {p t : ℝ} {x y : X} {s : Index X} :
    t ∈ cutSet p x y s ↔ (x ∈ s.val ∧ y ∉ s.val) ∧ t ∈ radialSet p s := by
  classical
  by_cases h : x ∈ s.val ∧ y ∉ s.val <;> simp [cutSet, h]

private lemma cutSet_measurable {X : Type*} [MetricSpace X] {p : ℝ} (hp : 0 < p)
    (x y : X) (s : Index X) : MeasurableSet (cutSet p x y s) := by
  classical
  by_cases h : x ∈ s.val ∧ y ∉ s.val
  · simpa [cutSet, h] using radialSet_measurable hp s
  · simp [cutSet, h]

private lemma cutSet_disjoint {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (p : ℝ) (x y : X) : Pairwise (Function.onFun Disjoint (cutSet p x y)) := by
  intro s u hsu
  apply Set.disjoint_left.mpr
  intro t hts htu
  obtain ⟨hs, hts⟩ := mem_cutSet.mp hts
  obtain ⟨hu, htu⟩ := mem_cutSet.mp htu
  apply hsu
  apply Subtype.ext
  exact (radialSet_recenter hts hs.1).symm.trans (radialSet_recenter htu hu.1)

private lemma cutSet_union {X : Type*} [MetricSpace X] [ProperSpace X] [IsUltrametricDist X]
    {p : ℝ} (hp : 0 < p) (x y : X) :
    (⋃ s : Index X, cutSet p x y s) = Ioc 0 (dist x y ^ p) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs⟩ := mem_iUnion.mp ht
    obtain ⟨hxy, hs⟩ := mem_cutSet.mp hs
    refine ⟨hs.1, ?_⟩
    have hball := radialSet_recenter hs hxy.1
    have hle : t ^ p⁻¹ ≤ dist x y := by
      have hn : y ∉ ball x (t ^ p⁻¹) := hball.symm ▸ hxy.2
      simpa only [mem_ball, not_lt, dist_comm] using hn
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs.1.le _) hle hp.le
    simpa only [Real.rpow_inv_rpow hs.1.le hp.ne'] using hpow
  · intro ht
    have hr : 0 < t ^ p⁻¹ := Real.rpow_pos_of_pos ht.1 _
    let s := ballIndex x (t ^ p⁻¹) hr
    have hx : x ∈ s.val := mem_ball_self hr
    have hle : t ^ p⁻¹ ≤ dist x y := by
      have h := Real.rpow_le_rpow ht.1.le ht.2 (inv_nonneg.mpr hp.le)
      simpa only [Real.rpow_rpow_inv dist_nonneg hp.ne'] using h
    have hy : y ∉ s.val := by
      change ¬ dist y x < t ^ p⁻¹
      simpa only [dist_comm] using not_lt_of_ge hle
    apply mem_iUnion.mpr
    refine ⟨s, mem_cutSet.mpr ⟨⟨hx, hy⟩, ht.1, ?_⟩⟩
    exact (IsUltrametricDist.ball_eq_of_mem (center_mem s)).symm

private lemma cutSet_tsum {X : Type*} [MetricSpace X] [ProperSpace X] [IsUltrametricDist X]
    {p : ℝ} (hp : 0 < p) (x y : X) :
    (∑' s : Index X, volume (cutSet p x y s)) = ENNReal.ofReal (dist x y ^ p) := by
  rw [← measure_iUnion (cutSet_disjoint p x y) (cutSet_measurable hp x y),
    cutSet_union hp, Real.volume_Ioc, sub_zero]

private lemma cutSet_hasSum {X : Type*} [MetricSpace X] [ProperSpace X] [IsUltrametricDist X]
    {p : ℝ} (hp : 0 < p) (x y : X) :
    HasSum (fun s : Index X => (volume (cutSet p x y s)).toReal) (dist x y ^ p) := by
  have hn : (∑' s : Index X, volume (cutSet p x y s)) ≠ ⊤ := by
    rw [cutSet_tsum hp]
    exact ENNReal.ofReal_ne_top
  have ht : (∑' s : Index X, (volume (cutSet p x y s)).toReal) = dist x y ^ p := by
    rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hn), cutSet_tsum hp,
      ENNReal.toReal_ofReal (Real.rpow_nonneg dist_nonneg _)]
  exact ht ▸ ENNReal.hasSum_toReal hn

private def weight {X : Type*} [MetricSpace X] (p : ℝ) (s : Index X) : ℝ :=
  ((volume (radialSet p s)).toReal / 2) ^ p⁻¹

private lemma weight_nonneg {X : Type*} [MetricSpace X] (p : ℝ) (s : Index X) :
    0 ≤ weight p s :=
  Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg zero_le_two) _

private lemma weight_pow {X : Type*} [MetricSpace X] {p : ℝ} (hp : 0 < p) (s : Index X) :
    ‖weight p s‖ ^ p = (volume (radialSet p s)).toReal / 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p s)]
  exact Real.rpow_inv_rpow (div_nonneg ENNReal.toReal_nonneg zero_le_two) hp.ne'

private def raw {X : Type*} [MetricSpace X] (p : ℝ) (x : X) (s : Index X) : ℝ := by
  classical
  exact if x ∈ s.val then weight p s else 0

private lemma raw_diff_pow {X : Type*} [MetricSpace X] {p : ℝ} (hp : 0 < p)
    (x y : X) (s : Index X) :
    ‖raw p x s - raw p y s‖ ^ p =
      (volume (cutSet p x y s)).toReal / 2 + (volume (cutSet p y x s)).toReal / 2 := by
  classical
  have hw := weight_pow hp s
  rw [Real.norm_eq_abs] at hw
  by_cases hx : x ∈ s.val <;> by_cases hy : y ∈ s.val <;>
    simp [raw, cutSet, hx, hy, Real.zero_rpow hp.ne', hw]

private lemma raw_hasSum {X : Type*} [MetricSpace X] [ProperSpace X] [IsUltrametricDist X]
    {p : ℝ} (hp : 0 < p) (x y : X) :
    HasSum (fun s : Index X => ‖raw p x s - raw p y s‖ ^ p) (dist x y ^ p) := by
  have h := ((cutSet_hasSum hp x y).div_const 2).add ((cutSet_hasSum hp y x).div_const 2)
  have heq : dist x y ^ p / 2 + dist y x ^ p / 2 = dist x y ^ p := by
    rw [dist_comm y x, add_halves]
  rw [heq] at h
  exact h.congr_fun (raw_diff_pow hp x y)

private lemma extend_hasSum {ι : Type*} (e : ι → ℕ) (he : Function.Injective e)
    {p : ℝ} (hp : 0 < p) (f g : ι → ℝ) {r : ℝ}
    (h : HasSum (fun i => ‖f i - g i‖ ^ p) r) :
    HasSum (fun n => ‖Function.extend e f 0 n - Function.extend e g 0 n‖ ^ p) r := by
  apply (he.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, he.extend_apply] using h
  · intro n hn
    rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
    simp [Real.zero_rpow hp.ne']

end UltrametricEmbedding

namespace IsUltrametricDist

/-- A proper ultrametric space embeds isometrically into `ℓᵖ(ℕ, ℝ)` for every real `p ≥ 1`:
there is `f` with `‖f x - f y‖ = dist x y` for all `x`, `y`. -/
theorem exists_norm_sub_eq_dist_lp (X : Type*) [MetricSpace X] [ProperSpace X]
    [IsUltrametricDist X] (p : ℝ) (hp : 1 ≤ p) :
    ∃ f : X → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p),
      ∀ x y : X, ‖f x - f y‖ = dist x y := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  · let x0 : X := Classical.choice hX
    obtain ⟨e, he⟩ := exists_injective_nat (UltrametricEmbedding.Index X)
    let c : X → ℕ → ℝ := fun x => Function.extend e (UltrametricEmbedding.raw p x) 0
    have hc (x y : X) : HasSum (fun n => ‖c x n - c y n‖ ^ p) (dist x y ^ p) :=
      UltrametricEmbedding.extend_hasSum e he hp0 _ _ (UltrametricEmbedding.raw_hasSum hp0 x y)
    have hm (x : X) : Memℓp (fun n => c x n - c x0 n) (ENNReal.ofReal p) := by
      apply memℓp_gen
      simpa only [hpt] using (hc x x0).summable
    let f : X → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) :=
      fun x => ⟨fun n => c x n - c x0 n, hm x⟩
    refine ⟨f, fun x y => ?_⟩
    have hf : HasSum (fun n => ‖(f x - f y) n‖ ^ p) (dist x y ^ p) := by
      convert hc x y using 1
      ext n
      congr 2
      exact sub_sub_sub_cancel_right _ _ _
    have hn : ‖f x - f y‖ ^ p = dist x y ^ p := by
      have hnorm := lp.norm_rpow_eq_tsum (show 0 < (ENNReal.ofReal p).toReal by rwa [hpt])
        (f x - f y)
      simpa only [hpt, hf.tsum_eq] using hnorm
    exact Real.rpow_left_injOn hp0.ne' (lp.norm_nonneg' _) dist_nonneg hn

end IsUltrametricDist
