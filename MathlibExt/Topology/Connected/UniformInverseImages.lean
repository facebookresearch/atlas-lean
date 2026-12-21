/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Separation.Regular

/-!
# Connected inverse images under uniform approximation

Consider a uniform limit of continuous maps from a compact space to a locally connected metric
space. If the approximating maps have nonempty connected fibers, shrinking a connected target
neighborhood gives connected inverse images that enclose the limiting fiber. For a Hausdorff
domain the fibers of the limit are therefore connected. In fact the inverse image of *every*
connected set is connected, without assuming that the set is closed.
-/

public section

open Set Metric Filter Function
open scoped Topology

namespace MathlibExt.ConnectedInverseImages

variable {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]
  {p : Filter ι} [p.NeBot] {g : ι → X → Y} {f : X → Y}

omit [CompactSpace X] [MetricSpace Y] in
private lemma onto_of_fibers {a : X → Y} (h : ∀ y, IsConnected (a ⁻¹' {y})) : Surjective a :=
  fun y ↦ (h y).1

private lemma onto_limit (hg : ∀ i, Continuous (g i)) (hs : ∀ i, Surjective (g i))
    (h : TendstoUniformly g f p) : Surjective f := by
  have hf := h.continuous (Frequently.of_forall hg)
  intro y; change y ∈ range f; rw [← (isCompact_range hf).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr; intro ε hε
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformly_iff.mp h ε hε).exists
  obtain ⟨x, hx⟩ := hs i y
  exact ⟨f x, mem_range_self x, by simpa only [← hx, dist_comm] using hi x⟩

/-- **Inverse neighborhoods of a compact target set can be trapped under uniform approximation.**
Let continuous maps from a compact space into a metric space converge uniformly along a
nontrivial filter to $f$. Given a compact target set $K$ and an open set $U$ containing its
inverse image under $f$, there is a positive radius $r$ such that, eventually, the inverse
image of the open $r$-neighborhood of $K$ contains $f^{-1}(K)$ and the inverse image of the
closed $r$-neighborhood lies in $U$. No local connectedness or surjectivity is needed.

Source: proved here. -/
theorem trap_thickenings (hg : ∀ i, Continuous (g i)) (h : TendstoUniformly g f p)
    {K : Set Y} (hK : IsCompact K) {U : Set X} (hU : IsOpen U) (inc : f ⁻¹' K ⊆ U) :
    ∃ r > (0 : ℝ), ∀ᶠ i in p, f ⁻¹' K ⊆ g i ⁻¹' thickening r K ∧
      g i ⁻¹' cthickening r K ⊆ U := by
  have hf := h.continuous (Frequently.of_forall hg)
  let V := (f '' Uᶜ)ᶜ
  have hV : IsOpen V := (hf.isClosedMap Uᶜ hU.isClosed_compl).isOpen_compl
  have incl : K ⊆ V := by
    rintro y hy ⟨x, hx, rfl⟩; exact hx (inc hy)
  obtain ⟨δ, hδ, hKV⟩ := hK.exists_cthickening_subset_open hV incl
  refine ⟨δ / 3, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp h (δ / 3) (by positivity)] with i hi
  constructor
  · intro x hx; exact mem_thickening_iff.mpr ⟨f x, hx, (dist_comm ..).trans_lt (hi x)⟩
  · intro x hx; by_contra hn
    change g i x ∈ cthickening (δ / 3) K at hx
    rw [hK.cthickening_eq_biUnion_closedBall (by positivity)] at hx
    obtain ⟨y, hy, hd⟩ := mem_iUnion₂.mp hx
    have hd' : dist (g i x) y ≤ δ / 3 := hd
    have sep := hKV (mem_cthickening_of_dist_le (f x) y δ K hy
      ((dist_triangle (f x) (g i x) y).trans (by linarith [hi x])))
    exact sep ⟨x, hn, rfl⟩

/-- **Connected target neighborhoods lift to shrinking enclosures of a continuum's preimage.**
Let continuous maps from a compact space to a locally connected metric space have nonempty
connected fibers and converge uniformly along a nontrivial filter. For a nonempty compact
connected target set $K$ and any open $U$ containing its limiting inverse image, one can choose
an open connected $V$ containing $K$ so that eventually the inverse image of $V$ contains that
limiting inverse image and the inverse image of its closure is connected and lies in $U$.

Source: proved here. -/
theorem connected_enclosures [LocallyConnectedSpace Y] (hg : ∀ i, Continuous (g i))
    (fib : ∀ i y, IsConnected (g i ⁻¹' {y})) (h : TendstoUniformly g f p)
    {K : Set Y} (hK : IsCompact K) (conn : IsConnected K) {U : Set X}
    (hU : IsOpen U) (inc : f ⁻¹' K ⊆ U) :
    ∃ V : Set Y, IsOpen V ∧ IsConnected V ∧ K ⊆ V ∧ ∀ᶠ i in p,
      f ⁻¹' K ⊆ g i ⁻¹' V ∧ g i ⁻¹' closure V ⊆ U ∧ IsConnected (g i ⁻¹' closure V) := by
  obtain ⟨r, hr, trap⟩ := trap_thickenings hg h hK hU inc
  obtain ⟨y, hy⟩ := conn.1
  let V := connectedComponentIn (thickening r K) y
  have thick : K ⊆ thickening r K := self_subset_thickening hr _
  have incl : K ⊆ V := conn.2.subset_connectedComponentIn hy thick
  have op : IsOpen V := isOpen_thickening.connectedComponentIn
  have con : IsConnected V := isConnected_connectedComponentIn_iff.mpr (thick hy)
  have cl : closure V ⊆ cthickening r K := closure_minimal
    ((connectedComponentIn_subset _ _).trans (thickening_subset_cthickening r K))
    isClosed_cthickening
  obtain ⟨η, hη, sub⟩ := hK.exists_thickening_subset_open op incl
  refine ⟨V, op, con, incl, ?_⟩
  filter_upwards [trap, Metric.tendstoUniformly_iff.mp h η hη] with i hi near
  refine ⟨fun x hx ↦ sub (mem_thickening_iff.mpr ⟨f x, hx, (dist_comm ..).trans_lt (near x)⟩),
    (preimage_mono cl).trans hi.2, ?_⟩
  have q := (hg i).isClosedMap.isQuotientMap (hg i) (onto_of_fibers (fib i))
  exact q.isCoinducing.isConnected_preimage_of_isClosed (fib i) isClosed_closure con.closure

private lemma connected_fiber [T2Space X] [LocallyConnectedSpace Y] (hg : ∀ i, Continuous (g i))
    (fib : ∀ i y, IsConnected (g i ⁻¹' {y})) (h : TendstoUniformly g f p) (y : Y) :
    IsConnected (f ⁻¹' {y}) := by
  have hf := h.continuous (Frequently.of_forall hg)
  refine ⟨(onto_limit hg (fun i ↦ onto_of_fibers (fib i)) h y), ?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_singleton.preimage hf)).mpr
  intro A B hA hB cover dj
  obtain ⟨O, P, ho, hp, ao, bp, dis⟩ := normal_separation hA hB dj
  obtain ⟨V, _, _, _, ev⟩ := connected_enclosures hg fib h isCompact_singleton
    isConnected_singleton (ho.union hp) (cover.trans (union_subset_union ao bp))
  obtain ⟨i, inside, outside, con⟩ := ev.exists
  have incl := inside.trans (preimage_mono subset_closure)
  rcases con.2.subset_or_subset ho hp dis outside with H | H
  · left; intro x hx
    exact (cover hx).elim id fun hb ↦ (disjoint_left.mp dis (H (incl hx)) (bp hb)).elim
  · right; intro x hx
    exact (cover hx).elim (fun ha ↦ (disjoint_left.mp dis (ao ha) (H (incl hx))).elim) id

/-- **Uniform limits of maps with connected fibers preserve arbitrary connected inverse images.**
Suppose continuous maps from a compact Hausdorff space into a locally connected metric space
converge uniformly along a nontrivial filter, and every target point has a nonempty connected
fiber for each approximant. The inverse image under the limit of any nonempty connected set is
nonempty and connected. This includes singletons and sets that are neither open nor closed.

Source: the singleton case, that a uniform limit of monotone maps into a locally connected
space is monotone, is used in D. Meier, N. Vikman and S. Wenger, *Monotone Sobolev extensions in
metric surfaces and applications to uniformization*, arXiv:2510.26458v1 (2025) (not read;
unverified), with a reference to G. T. Whyburn, *Analytic Topology*, American Mathematical
Society Colloquium Publications 28, American Mathematical Society, New York, 1942, Chap. IX,
Corollary 3.11 (not read; unverified). The formalization and the extension to arbitrary
connected sets are proved here. -/
theorem connected_preimage [T2Space X] [LocallyConnectedSpace Y] (hg : ∀ i, Continuous (g i))
    (fib : ∀ i y, IsConnected (g i ⁻¹' {y})) (h : TendstoUniformly g f p)
    {S : Set Y} (hS : IsConnected S) : IsConnected (f ⁻¹' S) := by
  have hf := h.continuous (Frequently.of_forall hg)
  have fc := connected_fiber hg fib h
  refine ⟨hS.1.preimage (onto_of_fibers fc), isPreconnected_closed_iff.mpr ?_⟩
  intro A B hA hB cover a b
  obtain ⟨y, hy, ⟨x, hx, eqx⟩, z, hz, eqz⟩ := isPreconnected_closed_iff.mp hS.2
    (f '' A) (f '' B) (hf.isClosedMap A hA) (hf.isClosedMap B hB)
    (fun y hy ↦ by
      obtain ⟨x, rfl⟩ := onto_of_fibers fc y
      exact (cover hy).elim (fun ha ↦ Or.inl ⟨x, ha, rfl⟩) (fun hb ↦ Or.inr ⟨x, hb, rfl⟩))
    (by obtain ⟨x, h1, h2⟩ := a; exact ⟨f x, h1, x, h2, rfl⟩)
    (by obtain ⟨x, h1, h2⟩ := b; exact ⟨f x, h1, x, h2, rfl⟩)
  have sub : f ⁻¹' {y} ⊆ f ⁻¹' S := preimage_mono (singleton_subset_iff.mpr hy)
  obtain ⟨t, ht, h1, h2⟩ := isPreconnected_closed_iff.mp (fc y).2 A B hA hB
    (sub.trans cover) ⟨x, eqx, hx⟩ ⟨z, eqz, hz⟩
  exact ⟨t, sub ht, h1, h2⟩

end MathlibExt.ConnectedInverseImages
