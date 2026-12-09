/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathlibExt.MeasureTheory.Function.NullImageOfDifferentiable

/-!
# Sets of measure zero in manifolds

Let `M` be a manifold modelled on `I : ModelWithCorners ℝ E H` with `E` a finite-dimensional real
normed space, possibly with boundary or corners. A set `s ⊆ M` has *measure zero*
(`Manifold.MeasureZero I s`) if its image in the preferred extended chart at every point `x`,
`extChartAt I x '' (s ∩ (chartAt H x).source)`, is null for the additive Haar measure of `E`.
The definition only measures subsets of `E`; `M` carries no measure. Any additive Haar measure on
`E` gives the same notion (`Manifold.measureZero_iff_isAddHaarMeasure`). In the model space
itself, this is the usual notion (`Manifold.measureZero_self_iff`).

For a `C¹` manifold the notion does not depend on the charts: `s` has measure zero if and only if
every chart of the maximal atlas sends `s` to a null set
(`Manifold.measureZero_iff_forall_mem_maximalAtlas`), and it suffices that every point of `s` lies
in the source of some chart of the maximal atlas sending `s` to a null set
(`Manifold.measureZero_of_forall_exists_mem_maximalAtlas`). The proof uses that coordinate changes
are `C¹`, hence send null sets to null sets, and that a subset of the second-countable space `E`
which is locally null is null.

Further properties:

* the empty set has measure zero, and sets of measure zero are closed under subsets and countable
  unions (`Manifold.measureZero_empty`, `Manifold.MeasureZero.mono`, `Manifold.MeasureZero.iUnion`,
  `Manifold.MeasureZero.biUnion`, `Manifold.MeasureZero.union`);
* they have dense complement and empty interior (`Manifold.MeasureZero.dense_compl`,
  `Manifold.MeasureZero.interior_eq_empty`);
* a `C¹` map between `C¹` manifolds modelled on the same space `E`, with second-countable source,
  sends sets of measure zero to sets of measure zero (`Manifold.MeasureZero.image_of_contMDiff`);
* a `C¹` map from a second-countable `C¹` manifold to a `C¹` manifold of larger dimension has an
  image of measure zero, and so does the image of every subset
  (`Manifold.measureZero_image_of_finrank_lt`, `Manifold.measureZero_range_of_finrank_lt`).

Second countability of the source cannot be dropped in the last two statements. Let `M` be the
disjoint union of uncountably many copies `{t} × ℝ` of `ℝ`, one for each `t : ℝ`. The map
`(t, x) ↦ t` from `M` to `ℝ` is smooth and sends the set of the origins `(t, 0)`, which has
measure zero in `M`, onto `ℝ`, although both have dimension `1`; and the map `(t, x) ↦ (t, x)`
from `M` to `ℝ²` is smooth with image all of `ℝ²`, although `1 < 2`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Lemma 6.6, Proposition 6.8,
  Theorem 6.9 and Corollary 6.11, and the countable-union property of sets of measure zero.
* The chart-wise definition of measure zero and the proofs of chart independence, dense
  complement and the image theorems are adapted from a Lean formalization by Tsutomu Okano
  (toskua).
-/

@[expose] public section

open Set Filter Function MeasureTheory Measure Module
open scoped Manifold Topology ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A set `s` in a manifold `M` modelled on `I : ModelWithCorners ℝ E H`, with `E` a
finite-dimensional real normed space, has measure zero if for every point `x : M` the image
`extChartAt I x '' (s ∩ (chartAt H x).source)` of `s` in the extended chart at `x` has measure
zero for the additive Haar measure `addHaar` of `E`. -/
def MeasureZero (s : Set M) : Prop :=
  ∀ x : M, addHaar (extChartAt I x '' (s ∩ (chartAt H x).source)) = 0

/-- Having measure zero does not depend on the additive Haar measure `μ` chosen on `E`: `s` has
measure zero if and only if, for every point `x`, `μ (extChartAt I x '' (s ∩ (chartAt H x).source))`
vanishes. -/
theorem measureZero_iff_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set M} :
    MeasureZero I s ↔ ∀ x : M, μ (extChartAt I x '' (s ∩ (chartAt H x).source)) = 0 := by
  have h1 : μ ≪ (addHaar : Measure E) := absolutelyContinuous_isAddHaarMeasure _ _
  have h2 : (addHaar : Measure E) ≪ μ := absolutelyContinuous_isAddHaarMeasure _ _
  exact ⟨fun h x ↦ h1 (h x), fun h x ↦ h2 (h x)⟩

/-- In the model space `E`, seen as a manifold modelled on itself, a set has measure zero exactly
when it is null for the additive Haar measure. -/
theorem measureZero_self_iff {s : Set E} :
    MeasureZero 𝓘(ℝ, E) s ↔ (addHaar : Measure E) s = 0 := by
  simp [MeasureZero]

/-- The empty set has measure zero. -/
@[simp]
theorem measureZero_empty : MeasureZero I (∅ : Set M) := fun _ ↦ by simp

/-- A subset of a set of measure zero has measure zero. -/
theorem MeasureZero.mono {s t : Set M} (h : MeasureZero I t) (hst : s ⊆ t) : MeasureZero I s :=
  fun x ↦ measure_mono_null (image_mono (inter_subset_inter_left _ hst)) (h x)

/-- A countable union of sets of measure zero has measure zero. -/
theorem MeasureZero.iUnion {ι : Sort*} [Countable ι] {s : ι → Set M}
    (h : ∀ i, MeasureZero I (s i)) : MeasureZero I (⋃ i, s i) := fun x ↦ by
  rw [iUnion_inter, image_iUnion]
  exact measure_iUnion_null fun i ↦ h i x

/-- The union of two sets of measure zero has measure zero. -/
theorem MeasureZero.union {s t : Set M} (hs : MeasureZero I s) (ht : MeasureZero I t) :
    MeasureZero I (s ∪ t) := by
  rw [union_eq_iUnion]
  exact MeasureZero.iUnion fun b ↦ by cases b <;> assumption

/-- A countable union of sets of measure zero, indexed by a countable set, has measure zero. -/
theorem MeasureZero.biUnion {ι : Type*} {T : Set ι} (hT : T.Countable) {s : ι → Set M}
    (h : ∀ i ∈ T, MeasureZero I (s i)) : MeasureZero I (⋃ i ∈ T, s i) := by
  have : Countable T := hT.to_subtype
  rw [biUnion_eq_iUnion]
  exact MeasureZero.iUnion fun i ↦ h i i.2

/-! ### Independence of the charts -/

/-- If every point of `s` lies in the source of a chart of the `C¹` maximal atlas sending `s` to a
`μ`-null set, then every chart of the maximal atlas sends `s` to a `μ`-null set. -/
private theorem extend_image_eq_zero_of_forall [IsManifold I 1 M] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set M}
    (h : ∀ x ∈ s, ∃ e ∈ IsManifold.maximalAtlas I 1 M, x ∈ e.source ∧
      μ (e.extend I '' (s ∩ e.source)) = 0)
    {e' : OpenPartialHomeomorph M H} (he' : e' ∈ IsManifold.maximalAtlas I 1 M) :
    μ (e'.extend I '' (s ∩ e'.source)) = 0 := by
  refine measure_null_of_locally_null _ fun y hy ↦ ?_
  obtain ⟨x, ⟨hxs, hxe'⟩, rfl⟩ := hy
  obtain ⟨e, he, hxe, hnull⟩ := h x hxs
  refine ⟨e'.extend I '' (s ∩ e'.source ∩ e.source), ?_, ?_⟩
  · -- The piece cut out by the source of `e` is a neighbourhood within the image.
    have hW : (e'.extend I).symm ⁻¹' e.source ∈ 𝓝[range I] e'.extend I x := by
      simpa using e'.extend_preimage_mem_nhdsWithin (I := I) (s := univ) hxe'
        (by rw [nhdsWithin_univ]; exact e.open_source.mem_nhds hxe)
    have hT : e'.extend I '' (s ∩ e'.source) ⊆ range I := by
      rintro _ ⟨a, -, rfl⟩
      simp
    refine mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ hT hW)) ?_
    rintro _ ⟨⟨a, ⟨has, hae'⟩, rfl⟩, hae⟩
    rw [mem_preimage, e'.extend_left_inv hae'] at hae
    exact ⟨a, ⟨⟨has, hae'⟩, hae⟩, rfl⟩
  · -- On that piece, the image is the image of a null set under a `C¹` coordinate change.
    set S := e.extend I '' (s ∩ e.source ∩ e'.source)
    have hS : μ S = 0 :=
      measure_mono_null (image_mono (inter_subset_left : s ∩ e.source ∩ e'.source ⊆ _)) hnull
    have hSsrc : S ⊆ (I.extendCoordChange e e').source := by
      rw [← e.extend_image_source_inter]
      exact image_mono fun a ha ↦ ⟨ha.1.2, ha.2⟩
    have hdiff : DifferentiableOn ℝ (I.extendCoordChange e e') S :=
      ((I.contDiffOn_extendCoordChange he he').differentiableOn one_ne_zero).mono hSsrc
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      hdiff hS)
    rintro _ ⟨a, ⟨⟨has, hae'⟩, hae⟩, rfl⟩
    refine ⟨e.extend I a, ⟨a, ⟨⟨has, hae⟩, hae'⟩, rfl⟩, ?_⟩
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, comp_apply,
      e.extend_left_inv hae]

/-- **Independence of the charts.** In a `Cⁿ` manifold with `1 ≤ n`, a set `s` has measure zero if
and only if every chart `e` of the maximal atlas sends it to a null set for an additive Haar
measure `μ` of `E`: `μ (e.extend I '' (s ∩ e.source)) = 0`. -/
theorem measureZero_iff_forall_mem_maximalAtlas {n : ℕ∞ω} [IsManifold I n M] (hn : 1 ≤ n)
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set M} :
    MeasureZero I s ↔
      ∀ e ∈ IsManifold.maximalAtlas I n M, μ (e.extend I '' (s ∩ e.source)) = 0 := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  rw [measureZero_iff_isAddHaarMeasure μ]
  refine ⟨fun h e he ↦ extend_image_eq_zero_of_forall μ (fun x _ ↦ ⟨chartAt H x,
      IsManifold.chart_mem_maximalAtlas x, mem_chart_source H x, h x⟩)
      (IsManifold.maximalAtlas_subset_of_le hn he),
    fun h x ↦ h _ (IsManifold.chart_mem_maximalAtlas x)⟩

/-- **Local criterion.** In a `Cⁿ` manifold with `1 ≤ n`, a set `s` has measure zero as soon as
every point of `s` lies in the source of some chart `e` of the maximal atlas with
`μ (e.extend I '' (s ∩ e.source)) = 0`, for an additive Haar measure `μ` of `E`. -/
theorem measureZero_of_forall_exists_mem_maximalAtlas {n : ℕ∞ω} [IsManifold I n M] (hn : 1 ≤ n)
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set M}
    (h : ∀ x ∈ s, ∃ e ∈ IsManifold.maximalAtlas I n M, x ∈ e.source ∧
      μ (e.extend I '' (s ∩ e.source)) = 0) :
    MeasureZero I s := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  rw [measureZero_iff_isAddHaarMeasure μ]
  intro x
  refine extend_image_eq_zero_of_forall μ (fun y hy ↦ ?_) (IsManifold.chart_mem_maximalAtlas x)
  obtain ⟨e, he, hye, hnull⟩ := h y hy
  exact ⟨e, IsManifold.maximalAtlas_subset_of_le hn he, hye, hnull⟩

/-! ### Dense complement -/

/-- A set of measure zero contains no nonempty open set: its interior is empty. -/
theorem MeasureZero.interior_eq_empty {s : Set M} (h : MeasureZero I s) : interior s = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  -- The image of a neighbourhood of `x` is a neighbourhood of its image within `range I` ...
  have hU : interior s ∩ (chartAt H x).source ∈ 𝓝 x :=
    inter_mem (isOpen_interior.mem_nhds hx) (chart_source_mem_nhds H x)
  have himg : extChartAt I x '' (interior s ∩ (chartAt H x).source) ∈
      𝓝[range I] extChartAt I x x := by
    rw [← map_extChartAt_nhds]
    exact image_mem_map hU
  obtain ⟨u, hu, hxu, hsub⟩ := mem_nhdsWithin.mp himg
  -- ... which meets the interior of `range I` in a nonempty open set of positive measure.
  obtain ⟨w, hwu, hwint⟩ := mem_closure_iff.mp
    (I.range_subset_closure_interior (mem_range_self ((chartAt H x) x))) u hu hxu
  have hpos : 0 < (addHaar : Measure E) (u ∩ interior (range I)) :=
    (hu.inter isOpen_interior).measure_pos _ ⟨w, hwu, hwint⟩
  refine hpos.ne' (measure_mono_null ?_ (h x))
  refine (inter_subset_inter_right _ interior_subset).trans (hsub.trans ?_)
  exact image_mono (inter_subset_inter_left _ interior_subset)

/-- **Dense complement.** The complement of a set of measure zero is dense. -/
theorem MeasureZero.dense_compl {s : Set M} (h : MeasureZero I s) : Dense sᶜ :=
  interior_eq_empty_iff_dense_compl.mp h.interior_eq_empty

/-! ### Images under `C¹` maps -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Let `F : M → N` be a `C¹` map between `C¹` manifolds, with `M` second countable. If, for every
point `p` of `M`, `F` read in the charts at `p` and `F p` sends the chart image of `s` (near `p`)
to a null set, then `F '' s` has measure zero. -/
private theorem measureZero_image_of_forall_chart [SecondCountableTopology M]
    [IsManifold I 1 M] [IsManifold I' 1 N] {F : M → N} (hF : ContMDiff I I' 1 F) {s : Set M}
    (h : ∀ p : M, (addHaar : Measure E')
      ((extChartAt I' (F p) ∘ F ∘ (extChartAt I p).symm) ''
        (extChartAt I p '' (s ∩ (chartAt H p).source ∩ F ⁻¹' (chartAt H' (F p)).source))) = 0) :
    MeasureZero I' (F '' s) := by
  intro y
  have hFc := hF.continuous
  let W : M → Set M := fun p ↦
    (chartAt H p).source ∩ F ⁻¹' (chartAt H' (F p)).source ∩ F ⁻¹' (chartAt H' y).source
  have hWo : ∀ p, IsOpen (W p) := fun p ↦
    ((chartAt H p).open_source.inter ((chartAt H' (F p)).open_source.preimage hFc)).inter
      ((chartAt H' y).open_source.preimage hFc)
  obtain ⟨R, hR, hRW⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  -- The image is covered by countably many pieces, each null.
  have hcover : extChartAt I' y '' (F '' s ∩ (chartAt H' y).source) ⊆
      ⋃ p ∈ R, extChartAt I' y '' (F '' (s ∩ W p)) := by
    rintro _ ⟨_, ⟨⟨a, has, rfl⟩, hay⟩, rfl⟩
    have haW : a ∈ ⋃ p ∈ R, W p := by
      rw [hRW]
      exact mem_iUnion.mpr ⟨a, ⟨mem_chart_source H a, mem_chart_source H' (F a)⟩, hay⟩
    obtain ⟨p, hp, hap⟩ := mem_iUnion₂.mp haW
    exact mem_biUnion hp ⟨F a, ⟨a, ⟨has, hap⟩, rfl⟩, rfl⟩
  refine measure_mono_null hcover ((measure_biUnion_null_iff hR).mpr fun p _ ↦ ?_)
  set R' := extChartAt I' (F p) ∘ F ∘ (extChartAt I p).symm
  set S := R' '' (extChartAt I p '' (s ∩ W p))
  have hS : (addHaar : Measure E') S = 0 :=
    measure_mono_null (image_mono (image_mono fun a (ha : a ∈ s ∩ W p) ↦
      (⟨⟨ha.1, ha.2.1.1⟩, ha.2.1.2⟩ : a ∈ s ∩ (chartAt H p).source ∩
        F ⁻¹' (chartAt H' (F p)).source))) (h p)
  have hR'a : ∀ a ∈ (chartAt H p).source, R' (extChartAt I p a) = extChartAt I' (F p) (F a) :=
    fun a ha ↦ by
      simp only [R', comp_apply, (extChartAt I p).left_inv (by rwa [extChartAt_source])]
  have hSsrc : S ⊆ (I'.extendCoordChange (chartAt H' (F p)) (chartAt H' y)).source := by
    rw [← (chartAt H' (F p)).extend_image_source_inter]
    rintro _ ⟨_, ⟨a, ⟨-, ha⟩, rfl⟩, rfl⟩
    rw [hR'a a ha.1.1]
    exact ⟨F a, ⟨ha.1.2, ha.2⟩, rfl⟩
  have hdiff : DifferentiableOn ℝ (I'.extendCoordChange (chartAt H' (F p)) (chartAt H' y)) S :=
    ((I'.contDiffOn_extendCoordChange (IsManifold.chart_mem_maximalAtlas (F p))
      (IsManifold.chart_mem_maximalAtlas y)).differentiableOn one_ne_zero).mono hSsrc
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    hdiff hS)
  rintro _ ⟨_, ⟨a, ⟨has, ha⟩, rfl⟩, rfl⟩
  refine ⟨R' (extChartAt I p a), ⟨extChartAt I p a, ⟨a, ⟨has, ha⟩, rfl⟩, rfl⟩, ?_⟩
  rw [hR'a a ha.1.1]
  simp only [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, comp_apply]
  rw [show ((chartAt H' (F p)).extend I').symm (extChartAt I' (F p) (F a)) = F a from
    (extChartAt I' (F p)).left_inv (by rw [extChartAt_source]; exact ha.1.2)]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] in
/-- The map `F` read in the charts at `p` and `F p` is differentiable on the chart image of the
part of `s` near `p`. -/
private theorem differentiableOn_writtenInExtChartAt [IsManifold I 1 M] [IsManifold I' 1 N]
    {F : M → N} (hF : ContMDiff I I' 1 F) (s : Set M) (p : M) :
    DifferentiableOn ℝ (extChartAt I' (F p) ∘ F ∘ (extChartAt I p).symm)
      (extChartAt I p '' (s ∩ (chartAt H p).source ∩ F ⁻¹' (chartAt H' (F p)).source)) := by
  refine (((contMDiff_iff.mp hF).2 p (F p)).differentiableOn one_ne_zero).mono ?_
  rintro _ ⟨a, ⟨⟨-, ha⟩, hFa⟩, rfl⟩
  refine ⟨(extChartAt I p).map_source (by rwa [extChartAt_source]), ?_⟩
  rw [mem_preimage, mem_preimage, (extChartAt I p).left_inv (by rwa [extChartAt_source]),
    extChartAt_source]
  exact hFa

/-- **Images of sets of measure zero.** Let `F : M → N` be a `C¹` map between `C¹` manifolds
modelled on the same finite-dimensional real space `E` (through `I : ModelWithCorners ℝ E H` and
`J : ModelWithCorners ℝ E H'`, possibly with boundary or corners), with `M` second countable. If
`s ⊆ M` has measure zero, then so does `F '' s`. -/
theorem MeasureZero.image_of_contMDiff {J : ModelWithCorners ℝ E H'} [SecondCountableTopology M]
    [IsManifold I 1 M] [IsManifold J 1 N] {F : M → N} (hF : ContMDiff I J 1 F) {s : Set M}
    (hs : MeasureZero I s) : MeasureZero J (F '' s) :=
  measureZero_image_of_forall_chart hF fun p ↦
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (differentiableOn_writtenInExtChartAt hF s p)
      (measure_mono_null (image_mono (inter_subset_left :
        s ∩ (chartAt H p).source ∩ F ⁻¹' (chartAt H' (F p)).source ⊆ _)) (hs p))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Images in higher dimension.** Let `F : M → N` be a `C¹` map between `C¹` manifolds modelled on
finite-dimensional real spaces `E` and `E'` with `finrank ℝ E < finrank ℝ E'` (possibly with
boundary or corners), with `M` second countable. Then `F '' s` has measure zero for every
`s ⊆ M`. -/
theorem measureZero_image_of_finrank_lt [SecondCountableTopology M] [IsManifold I 1 M]
    [IsManifold I' 1 N] (hdim : finrank ℝ E < finrank ℝ E') {F : M → N}
    (hF : ContMDiff I I' 1 F) (s : Set M) : MeasureZero I' (F '' s) :=
  measureZero_image_of_forall_chart hF fun p ↦
    (differentiableOn_writtenInExtChartAt hF s p).addHaar_image_eq_zero_of_finrank_lt_finrank _ hdim

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Images in higher dimension.** Let `F : M → N` be a `C¹` map between `C¹` manifolds modelled on
finite-dimensional real spaces `E` and `E'` with `finrank ℝ E < finrank ℝ E'` (possibly with
boundary or corners), with `M` second countable. Then the range of `F` has measure zero. -/
theorem measureZero_range_of_finrank_lt [SecondCountableTopology M] [IsManifold I 1 M]
    [IsManifold I' 1 N] (hdim : finrank ℝ E < finrank ℝ E') {F : M → N}
    (hF : ContMDiff I I' 1 F) : MeasureZero I' (range F) := by
  rw [← image_univ]
  exact measureZero_image_of_finrank_lt hdim hF univ

end Manifold
