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
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.SpecificLimits.Basic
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
  have hgt := one_lt_boundedBrownian_correctedMean x fun i ↦ ⟨(hxi i).1.le, (hxi i).2⟩
  exact hgt.not_ge hmem.2

open scoped ProbabilityTheory ENNReal

/-- A bounded nested rooted phylogeny in lineage coordinates. Tree `n` contains the first `n`
leaves. `path i s` is the point on lineage `i` at depth `min s (height i)` and is the leaf
itself past its tip. Distinct lineages agree up to and including their last common depth
`split i j`, which is nonnegative and strictly below both tips. Heights are bounded by `H`.

Sources: Vu et al., Section 2 and Definition 2.1, doi:10.1007/s00285-023-01922-8. -/
structure LineageTree (V : Type*) where
  /-- Uniform upper bound on root-to-tip distances. -/
  H : ℝ
  /-- Distance from the common root to a labelled leaf. -/
  height : ℕ → ℝ
  /-- Distance from the root to the last common point of two lineages. -/
  split : ℕ → ℕ → ℝ
  /-- Points of the root-to-tip path, held at the tip after reaching it. -/
  path : ℕ → ℝ → V
  /-- Depth of each point in the geometric tree. -/
  depth : V → ℝ
  height_pos : ∀ i, 0 < height i
  height_le : ∀ i, height i ≤ H
  split_nonneg : ∀ i j, 0 ≤ split i j
  split_comm : ∀ i j, split i j = split j i
  split_lt : ∀ {i j}, i ≠ j → split i j < height i
  depth_path : ∀ i s, 0 ≤ s → depth (path i s) = min s (height i)
  stopped : ∀ i s, height i ≤ s → path i s = path i (height i)
  same_path : ∀ {i j}, i ≠ j → ∀ s, 0 ≤ s → (path i s = path j s ↔ s ≤ split i j)

variable {V S Ω : Type*}

/-- In a nested lineage tree, the big bang condition means that, at each fixed positive
cut depth `s`, the number of distinct truncated endpoints among the first `n` leaves tends
to infinity as `n → ∞`. A leaf shorter than `s` counts as its own truncated endpoint.

Sources: Vu et al., Definition 2.1, doi:10.1007/s00285-023-01922-8. -/
noncomputable def LineageTree.BigBang (T : LineageTree V) : Prop := by
  classical
  exact ∀ s : ℝ, 0 < s → Tendsto
    (fun n ↦ ((Finset.range n).image (fun i ↦ T.path i s)).card) atTop atTop

private theorem cut_growth_iff (f : ℕ → V) [DecidableEq V] :
    Tendsto (fun n ↦ ((Finset.range n).image f).card) atTop atTop ↔ (range f).Infinite := by
  classical
  constructor
  · intro h hf
    obtain ⟨n, hn⟩ := ((tendsto_atTop.1 h) (hf.toFinset.card + 1)).exists
    have hle : (Finset.image f (Finset.range n)).card ≤ hf.toFinset.card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hf.mem_toFinset.mpr (mem_range_self _)
    omega
  · intro h
    rw [tendsto_atTop]
    intro k
    obtain ⟨a, ha, hk⟩ := h.exists_subset_card_eq k
    let pick (v : V) : ℕ := if hv : v ∈ range f then hv.choose else 0
    have hp {v} (hv : v ∈ a) : f (pick v) = v := by simp [pick, ha hv, (ha hv).choose_spec]
    obtain ⟨N, hN⟩ := (a.image pick).exists_nat_subset_range
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← hk]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_image.mpr ⟨pick v, Finset.range_mono hn (hN (Finset.mem_image_of_mem _ hv)),
      hp hv⟩

/-- For a nested lineage tree, root-indexed laws `P` on a common sample space and observed
node states `Y`, a consistent reconstruction is one measurable function of the first `n`
leaf states for each `n`. Under each root `ρ` its output must converge in measure to `ρ`;
the same functions are used for all roots. The sample at `n = 0` is immaterial.

Sources: Vu et al., Section 2 and Definition 3.1, doi:10.1007/s00285-023-01922-8. -/
def LineageTree.Reconstructible [MeasurableSpace Ω] [MeasurableSpace S] [MetricSpace S]
    (T : LineageTree V) (P : S → Measure Ω) (Y : V → Ω → S) : Prop :=
  ∃ d : (n : ℕ) → (Fin n → S) → S, (∀ n, Measurable (d n)) ∧ ∀ ρ,
    TendstoInMeasure (P ρ) (fun n ω ↦ d n (fun i ↦ Y (T.path i (T.height i)) ω)) atTop
      (fun _ ↦ ρ)

/-- On a nested tree, assume that whenever the union of the cut endpoints at a positive
height is finite, its joint state laws for two distinct roots are not mutually singular.
Assume also that at every such cut the first `n` leaf states are obtained from the cut states
by a Markov kernel independent of the root. For probability laws `P` and measurable node
states `Y` in a metric Borel state space, the existence of a consistent estimator then
implies the big bang condition. Nonsingularity is the positive common-density-mass
interpretation of overlap in (A2); intersecting topological supports alone do not express it.

Sources: Vu et al., Theorem 3.2 and formula (3.1), doi:10.1007/s00285-023-01922-8. -/
theorem LineageTree.bigBang_of_reconstructible [MeasurableSpace Ω] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (T : LineageTree V) (P : S → Measure Ω)
    [∀ ρ, IsProbabilityMeasure (P ρ)] (Y : V → Ω → S) (hY : ∀ v, Measurable (Y v))
    (hcut : ∀ s : ℝ, 0 < s → (range (fun i ↦ T.path i s)).Finite →
      let C := range (fun i ↦ T.path i s)
      let Q := fun ρ ↦ (P ρ).map (fun ω (v : C) ↦ Y v ω)
      (∃ a b : S, a ≠ b ∧ ¬ (Q a).MutuallySingular (Q b)) ∧
        ∀ n, ∃ K : Kernel (C → S) (Fin n → S), IsMarkovKernel K ∧ ∀ ρ,
          (P ρ).map (fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω) = K ∘ₘ Q ρ)
    (h : T.Reconstructible P Y) : T.BigBang := by
  classical
  obtain ⟨d, hd, hlim⟩ := h
  intro s hs
  apply (cut_growth_iff _).mpr
  intro hfin
  obtain ⟨⟨a, b, hab, hns⟩, hK⟩ := hcut s hs hfin
  let C := range (fun i ↦ T.path i s)
  let Q := fun ρ ↦ (P ρ).map (fun ω (v : C) ↦ Y v ω)
  have hqm : Measurable (fun ω (v : C) ↦ Y v ω) := measurable_pi_lambda _ fun v ↦ hY v
  haveI (ρ : S) : IsProbabilityMeasure (Q ρ) := Measure.isProbabilityMeasure_map hqm.aemeasurable
  let ν := Q a ⊓ Q b
  have hn : ν ≠ 0 := fun he ↦ hns (Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr he))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le (Q a) inf_le_left
  haveI : NeZero ν := ⟨hn⟩
  let ε := dist a b / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hab)
  let err (ρ : S) (n : ℕ) := {z : Fin n → S | ε ≤ dist (d n z) ρ}
  have hme (ρ : S) (n : ℕ) : MeasurableSet (err ρ n) := measurableSet_le measurable_const
    ((hd n).dist measurable_const)
  let leaf (n : ℕ) := fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω
  have hm (n : ℕ) : Measurable (leaf n) := measurable_pi_lambda _ fun i ↦ hY _
  have bound (n : ℕ) : ν univ ≤ P a (leaf n ⁻¹' err a n) + P b (leaf n ⁻¹' err b n) := by
    obtain ⟨K, hK₁, hmap⟩ := hK n
    letI := hK₁
    have dom (ρ : S) (hle : ν ≤ Q ρ) :
        (K ∘ₘ ν) (err ρ n) ≤ P ρ (leaf n ⁻¹' err ρ n) := by
      rw [← Measure.map_apply (hm n) (hme ρ n), hmap,
        Measure.bind_apply (hme ρ n) K.aemeasurable, Measure.bind_apply (hme ρ n) K.aemeasurable]
      exact lintegral_mono' hle (fun _ ↦ le_rfl)
    have cover : univ ⊆ err a n ∪ err b n := by
      intro z _
      by_contra! hz
      have ha : dist (d n z) a < ε := lt_of_not_ge (fun h ↦ hz (Or.inl h))
      have hb : dist (d n z) b < ε := lt_of_not_ge (fun h ↦ hz (Or.inr h))
      dsimp [ε] at ha hb
      linarith [dist_triangle a (d n z) b, dist_comm a (d n z)]
    calc
      ν univ = (K ∘ₘ ν) univ := by simp [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
      _ ≤ (K ∘ₘ ν) (err a n ∪ err b n) := measure_mono cover
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (dom a inf_le_left) (dom b inf_le_right))
  have herr (ρ : S) : Tendsto (fun n ↦ P ρ (leaf n ⁻¹' err ρ n)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (hlim ρ) ε hε
  have hzero : ν univ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (herr a).add (herr b)) bound
  exact (measure_univ_pos (μ := ν)).not_ge hzero

end Phylogenetics.AncestralState
