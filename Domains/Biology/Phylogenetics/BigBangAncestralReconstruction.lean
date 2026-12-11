/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# Range correction for ancestral-state reconstruction

An affine-corrected mean of transformed leaf states need not belong to the range
of the transformation. A measurable approximate nearest point suffices even when
there is no nearest point. Bounded Brownian motion gives a finite-sample example.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators NNReal

namespace Phylogenetics.AncestralState

/-- Given a nonempty measurable state space `S`, any score `φ : S → ℝ`, and a grid width
`δ > 0`, there is a Borel-measurable decoder `d : ℝ → S`. For every input `x` and state
`ρ`, its transformed error is at most `2 dist(x, φ(ρ)) + 3δ`. No closedness of the range
or measurability of the score is required. The decoder chooses an approximate nearest
score at the left endpoint of each grid cell.

Sources: Derived here for the inverse-domain step of Vu et al., *When can we reconstruct the
ancestral state? Beyond Brownian motion*, Theorem 3.3, doi:10.1007/s00285-023-01922-8. -/
theorem exists_measurable_score_decoder {S : Type*} [MeasurableSpace S] [Nonempty S]
    (φ : S → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ → S, Measurable d ∧ ∀ x ρ, dist (φ (d x)) (φ ρ) ≤ 2 * dist x (φ ρ) + 3 * δ := by
  classical
  have hpoint (j : ℤ) : ∃ a, dist ((j : ℝ) * δ) (φ a) <
      Metric.infDist ((j : ℝ) * δ) (range φ) + δ := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (Metric.infDist_lt_iff (Set.range_nonempty φ)).mp
      (lt_add_of_pos_right (Metric.infDist ((j : ℝ) * δ) (range φ)) hδ)
    exact ⟨a, ha⟩
  choose g hg using hpoint
  refine ⟨fun x ↦ g ⌊x / δ⌋, (measurable_of_countable g).comp
    (Int.measurable_floor.comp (measurable_id.div_const δ)), ?_⟩
  intro x ρ
  let j := ⌊x / δ⌋
  let q := (j : ℝ) * δ
  have hq : q ≤ x := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
  have hx : x < q + δ := by
    simpa [q, add_mul] using (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  have hdist : dist q x < δ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq)]; linarith
  have hnear := hg j
  have hbest : Metric.infDist q (range φ) ≤ dist q (φ ρ) :=
    Metric.infDist_le_dist_of_mem (Set.mem_range_self ρ)
  change dist q (φ (g j)) < _ at hnear
  change dist (φ (g j)) (φ ρ) ≤ _
  linarith [dist_triangle (φ (g j)) q (φ ρ), dist_triangle q x (φ ρ), dist_comm (φ (g j)) q]

/-- For a metric trait space `S`, a topological embedding `φ : S → ℝ`, a measure `μ` on
`Ω`, and real statistics `X n` converging in `μ`-measure to `φ ρ`, decoding preserves
consistency: this holds for any decoders whose transformed errors are bounded at `ρ` by
`2 dist(X n, φ ρ) + e n`, with deterministic real errors `e n → 0`.

Sources: Derived here for the continuous inverse in Vu et al., Theorem 3.3,
doi:10.1007/s00285-023-01922-8. -/
theorem tendstoInMeasure_score_decoder {S Ω : Type*} [MetricSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} {φ : S → ℝ} (hφ : Topology.IsEmbedding φ) {ρ : S} {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ φ ρ)) {d : ℕ → ℝ → S} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ n x, dist (φ (d n x)) (φ ρ) ≤ 2 * dist x (φ ρ) + e n) :
    TendstoInMeasure μ (fun n ω ↦ d n (X n ω)) atTop (fun _ ↦ ρ) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  have ho := hφ.isInducing.nhds_eq_comap (x := ρ)
  have hb : Metric.ball ρ ε ∈ comap φ (𝓝 (φ ρ)) := by rw [← ho]; exact Metric.ball_mem_nhds _ hε
  obtain ⟨U, hU, hsub⟩ := hb
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hl := hX (r / 4) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ ↦ zero_le
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < r / 2 by positivity))] with n hn
  apply measure_mono
  intro ω hω
  change ε ≤ dist (d n (X n ω)) ρ at hω
  change r / 4 ≤ dist (X n ω) (φ ρ)
  by_contra! h
  have hlt : dist (φ (d n (X n ω))) (φ ρ) < r := by
    change e n < r / 2 at hn
    linarith [hd n (X n ω)]
  exact hω.not_gt (Metric.mem_ball.mp (hsub (hrU hlt)))

/-- For unit-variance Brownian motion reflected at `0` and `1`, the cosine-score multiplier
`exp(-π²t/2)` is `1/2` at branch length `t = 2 log(2)/π²`.

Sources: Vu et al., Theorem 4.3, doi:10.1007/s00285-023-01922-8; substitution derived here. -/
theorem boundedBrownian_multiplier_half :
    Real.exp (-(Real.pi ^ 2 * (2 * Real.log 2 / Real.pi ^ 2)) / 2) = 1 / 2 := by
  rw [show -(Real.pi ^ 2 * (2 * Real.log 2 / Real.pi ^ 2)) / 2 = -Real.log 2 by
    field_simp [Real.pi_ne_zero], Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- For a nonempty sample of `k+1` leaf states in `[0,1/3)`, the arithmetic mean of their
corrected bounded Brownian scores `cos(πy)/(1/2)` is strictly greater than one. Thus it is
outside the cosine score's range on `[0,1]`.

Sources: Derived here from the score in Vu et al., Theorems 3.3 and 4.3,
doi:10.1007/s00285-023-01922-8. -/
theorem one_lt_boundedBrownian_correctedMean {k : ℕ} (y : Fin (k + 1) → ℝ)
    (hy : ∀ i, y i ∈ Ico 0 (1 / 3 : ℝ)) :
    1 < (∑ i, Real.cos (Real.pi * y i) / (1 / 2)) / (k + 1 : ℕ) := by
  have hterm (i) : 1 < Real.cos (Real.pi * y i) / (1 / 2) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hy i).1)
      (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])
      (show Real.pi * y i < Real.pi / 3 by nlinarith [mul_lt_mul_of_pos_left (hy i).2 Real.pi_pos])
    rw [Real.cos_pi_div_three] at h
    linarith
  apply (lt_div_iff₀ (by positivity)).mpr
  have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (k + 1))))
    Finset.univ_nonempty (fun i _ ↦ hterm i)
  simpa using h

/-- Fix any `k+1`-leaf star rooted at zero with independent unit-variance Brownian branches
of length `t = 2 log(2)/π²`. Fold each independent `N(0,t)` endpoint `x` to the reflecting
interval `[0,1]` by `y = arccos(cos(πx))/π`. With strictly positive probability, the mean
of the corrected scores `cos(πy)/(1/2)` is outside `[-1,1]`.

Sources: Derived here using the method-of-images marginal law and score of Vu et al.,
Theorem 4.3, and the estimator in their proof of Theorem 3.3, doi:10.1007/s00285-023-01922-8. -/
theorem boundedBrownian_positiveProbability_outside (k : ℕ) :
    let t := 2 * Real.log 2 / Real.pi ^ 2
    let law := gaussianReal 0 t.toNNReal
    let fold := fun x : ℝ ↦ Real.arccos (Real.cos (Real.pi * x)) / Real.pi
    0 < Measure.pi (fun _ : Fin (k + 1) ↦ law)
      {x | (∑ i, Real.cos (Real.pi * fold (x i)) / (1 / 2)) / (k + 1 : ℕ) ∉ Icc (-1 : ℝ) 1} := by
  dsimp only
  let t := 2 * Real.log 2 / Real.pi ^ 2
  let law := gaussianReal 0 t.toNNReal
  have ht : 0 < t := div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)
  have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let U := Ioo (0 : ℝ) (1 / 3)
  have hu : law U ≠ 0 := by
    intro h
    have hvU := gaussianReal_absolutelyContinuous' 0 hv h
    have hpos : 0 < (volume : Measure ℝ) U := isOpen_Ioo.measure_pos _ ⟨1/6, by norm_num [U]⟩
    exact hpos.ne' hvU
  have hc : 0 < Measure.pi (fun _ : Fin (k+1) ↦ law) (univ.pi (fun _ ↦ U)) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hu)
  refine hc.trans_le (measure_mono ?_)
  intro x hx hmem
  have hxi (i) : x i ∈ U := hx i (mem_univ _)
  have heq (i) : Real.arccos (Real.cos (Real.pi * x i)) / Real.pi = x i := by
    rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le (hxi i).1.le)
      (by nlinarith [mul_lt_mul_of_pos_left (show x i < 1 by linarith [(hxi i).2]) Real.pi_pos])]
    field_simp
  simp only [heq] at hmem
  exact (not_le_of_gt (one_lt_boundedBrownian_correctedMean x fun i ↦ ⟨(hxi i).1.le, (hxi i).2⟩)) hmem.2

end Phylogenetics.AncestralState
