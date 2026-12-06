/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.CrossingFromArms

/-!
# Exchanging the two axes of a periodic planar embedding

Swapping the two lattice coordinates turns vertical crossings into horizontal crossings, so
horizontal statements follow from vertical ones.

## i. Overview

`PeriodicGraph.axisSwap` keeps the graph and precomposes the lattice action with the coordinate
swap `(z₀, z₁) ↦ (z₁, z₀)`; `PeriodicPlaneEmbedding.axisSwap` composes the embedding coordinates
with the reflection of the plane in the diagonal. A vertical crossing of `[a, b] × [c, d]` for
the swapped embedding is a horizontal crossing of `[c, d] × [a, b]` for the original one.

Combined with the strip-arm results (crossings from joined boundary arms), this shows that a
translation-invariant FKG measure with an almost surely unique infinite cluster has horizontal
crossings of thin, tall rectangles with probability tending to one along a sequence of heights;
the same holds for the dual configuration.

## ii. Key results

- `PeriodicPlaneEmbedding.axisSwap_verticalCrossingEvent_subset_horizontalCrossingEvent` :
  unconditional.
- The strip-arm transfer
  `PeriodicPlaneEmbedding.horizontalCrossing_tendsto_one_of_axisSwap_finiteStripJoinedBoundaryArms`
  is conditional on the swapped joined-boundary-arm events having probability tending to one.
- `PeriodicPlaneEmbedding.exists_cofinal_horizontalCrossing_tendsto_one_of_unique` : conditional
  on `PositivelyAssociated mu`, translation invariance and almost-sure uniqueness of the primal
  infinite cluster.
- `PeriodicPlanarDualPair.exists_cofinal_complementaryDual_horizontalCrossing_tendsto_one` : the
  dual statement, conditional on `PositivelyAssociated` of the dual measure, translation invariance
  of `mu` and almost-sure uniqueness of the dual infinite cluster.

## iii. Table of contents

- A. The coordinate swap on the lattice and the plane
- B. Crossings under the swap
- C. Horizontal crossings with probability tending to one

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Filter MeasureTheory Set SimpleGraph Topology

namespace StatMech.FK.PeriodicPlanar

open BeffaraDC StatMech.Lattice

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. The coordinate swap on the lattice and the plane -/

/-- The coordinate swap `(z₀, z₁) ↦ (z₁, z₀)` on `ℤ²`. -/
def siteAxisSwap (z : Site 2) : Site 2 := fun i => z (Fin.rev i)

@[simp] lemma siteAxisSwap_zero : siteAxisSwap (0 : Site 2) = 0 := by
  rfl

@[simp] lemma siteAxisSwap_add (z w : Site 2) :
    siteAxisSwap (z + w) = siteAxisSwap z + siteAxisSwap w := by
  rfl

@[simp] lemma siteAxisSwap_swap (z : Site 2) :
    siteAxisSwap (siteAxisSwap z) = z := by
  ext i
  simp [siteAxisSwap]

/-- The coordinate swap as an additive automorphism of `ℤ²`. -/
def siteAxisSwapAddEquiv : Site 2 ≃+ Site 2 where
  toFun := siteAxisSwap
  invFun := siteAxisSwap
  left_inv := siteAxisSwap_swap
  right_inv := siteAxisSwap_swap
  map_add' := siteAxisSwap_add

/-- The same graph with the lattice action precomposed with the coordinate swap. -/
def PeriodicGraph.axisSwap (P : PeriodicGraph V) : PeriodicGraph V where
  graph := P.graph
  shift z := P.shift (siteAxisSwap z)
  shift_zero := by simpa using P.shift_zero
  shift_add z w v := by
    simpa using P.shift_add (siteAxisSwap z) (siteAxisSwap w) v
  shift_adj z x y := P.shift_adj (siteAxisSwap z) x y
  fundamentalDomain := P.fundamentalDomain
  fundamentalDomain_nonempty := P.fundamentalDomain_nonempty
  covers v := by
    obtain ⟨z, u, hu, hzu⟩ := P.covers v
    exact ⟨siteAxisSwap z, u, hu, by simpa [siteAxisSwap_swap] using hzu⟩
  locallyFinite := P.locallyFinite

/-- The reflection of the plane `ℝ²` in the diagonal, as a continuous linear equivalence. -/
def axisSwapCoordinates :
    (Fin 2 → Real) ≃L[Real] (Fin 2 → Real) :=
  ContinuousLinearEquiv.piCongrLeft Real (fun _ : Fin 2 => Real) Fin.revPerm

@[simp] lemma axisSwapCoordinates_apply (x : Fin 2 → Real) (i : Fin 2) :
    axisSwapCoordinates x i = x (Fin.rev i) := by
  change (Equiv.piCongrLeft (fun _ : Fin 2 => Real) Fin.revPerm) x i =
    x (Fin.rev i)
  simpa using (Equiv.piCongrLeft_apply_apply
    (P := fun _ : Fin 2 => Real) Fin.revPerm x (Fin.rev i))

/-- The embedding composed with the reflection in the diagonal; it is an embedding of
`P.axisSwap`. -/
noncomputable def PeriodicPlaneEmbedding.axisSwap
    (E : PeriodicPlaneEmbedding P) : PeriodicPlaneEmbedding P.axisSwap where
  vertex := E.vertex
  period := E.period.comp siteAxisSwapAddEquiv.toAddMonoidHom
  period_injective := E.period_injective.comp siteAxisSwapAddEquiv.injective
  coordinates := E.coordinates.trans axisSwapCoordinates
  coordinates_period z i := by
    change axisSwapCoordinates
      (E.coordinates (E.period (siteAxisSwap z))) i = z i
    rw [axisSwapCoordinates_apply, E.coordinates_period]
    simp [siteAxisSwap]
  vertex_shift z x := E.vertex_shift (siteAxisSwap z) x
  proper := E.proper
  edgeArc := E.edgeArc
  edgeArc_injective := E.edgeArc_injective
  edgeArc_symm := E.edgeArc_symm
  edgeArc_shift z x y hxy := E.edgeArc_shift (siteAxisSwap z) hxy
  edgeArc_intersection := E.edgeArc_intersection
  edgeArc_disjoint := E.edgeArc_disjoint
  edgeArc_locallyFinite := E.edgeArc_locallyFinite

omit [Countable V] in
@[simp] lemma PeriodicPlaneEmbedding.axisSwap_vertexCoord
    (E : PeriodicPlaneEmbedding P) (x : V) (i : Fin 2) :
    E.axisSwap.vertexCoord x i = E.vertexCoord x (Fin.rev i) := by
  simp [PeriodicPlaneEmbedding.vertexCoord, PeriodicPlaneEmbedding.axisSwap]

omit [Countable V] in
@[simp] lemma PeriodicPlaneEmbedding.axisSwap_vertexCoord_zero
    (E : PeriodicPlaneEmbedding P) (x : V) :
    E.axisSwap.vertexCoord x 0 = E.vertexCoord x 1 := by
  rfl

omit [Countable V] in
@[simp] lemma PeriodicPlaneEmbedding.axisSwap_vertexCoord_one
    (E : PeriodicPlaneEmbedding P) (x : V) :
    E.axisSwap.vertexCoord x 1 = E.vertexCoord x 0 := by
  rfl

omit [Countable V] in
lemma PeriodicGraph.axisSwap_isTranslationInvariant
    (P : PeriodicGraph V) (mu : Measure (ConfigSpace (Sym2 V)))
    (hTI : P.IsTranslationInvariant mu) :
    P.axisSwap.IsTranslationInvariant mu := by
  intro z
  exact hTI (siteAxisSwap z)

/-! ## B. Crossings under the swap -/

omit [Countable V] in
/-- A vertical crossing of `[a, b] × [c, d]` for the swapped embedding is a horizontal crossing of
`[c, d] × [a, b]` for the original embedding. -/
lemma PeriodicPlaneEmbedding.axisSwap_verticalCrossingEvent_subset_horizontalCrossingEvent
    (E : PeriodicPlaneEmbedding P) (a b c d : Real) :
    E.axisSwap.verticalCrossingEvent a b c d ⊆
      E.horizontalCrossingEvent c d a b := by
  intro omega homega
  change E.axisSwap.rectRestrict a b c d omega ∈
    E.axisSwap.finiteVerticalCrossing a b c d at homega
  obtain ⟨x, y, hxBottom, hyTop, hxy⟩ := homega
  have hx' : x.1 ∈ E.rectVertices c d a b := by
    exact ⟨by simpa using x.2.2.2.1, by simpa using x.2.2.2.2,
      by simpa using x.2.1, by simpa using x.2.2.1⟩
  have hy' : y.1 ∈ E.rectVertices c d a b := by
    exact ⟨by simpa using y.2.2.2.1, by simpa using y.2.2.2.2,
      by simpa using y.2.1, by simpa using y.2.2.1⟩
  have hxLeft : E.rectLeftBoundary c d a b ⟨x.1, hx'⟩ := by
    obtain ⟨z, hxz, hz⟩ := hxBottom
    refine ⟨z, hxz, ?_⟩
    simpa using hz
  have hyRight : E.rectRightBoundary c d a b ⟨y.1, hy'⟩ := by
    obtain ⟨z, hyz, hz⟩ := hyTop
    refine ⟨z, hyz, ?_⟩
    simpa using hz
  rw [E.axisSwap.openSub_rectRestrict_eq_induce] at hxy
  obtain ⟨p⟩ := hxy
  let pAmbient : (P.openSubgraph omega).Walk x.1 y.1 :=
    p.map (SimpleGraph.Embedding.induce
      (E.axisSwap.rectVertices a b c d)).toHom
  have hpAmbient : ∀ v ∈ pAmbient.support,
      v ∈ E.rectVertices c d a b := by
    intro v hv
    have hv' : v ∈
        (p.map (SimpleGraph.Embedding.induce
          (E.axisSwap.rectVertices a b c d)).toHom).support := hv
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hv'
    obtain ⟨w, _hw, rfl⟩ := hv'
    exact ⟨by simpa using w.2.2.2.1, by simpa using w.2.2.2.2,
      by simpa using w.2.1, by simpa using w.2.2.1⟩
  have hreach :
      ((P.openSubgraph omega).induce (E.rectVertices c d a b)).Reachable
        ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ :=
    ⟨pAmbient.induce (E.rectVertices c d a b) hpAmbient⟩
  change E.rectRestrict c d a b omega ∈ E.finiteHorizontalCrossing c d a b
  refine ⟨⟨x.1, hx'⟩, ⟨y.1, hy'⟩, hxLeft, hyRight, ?_⟩
  rw [E.openSub_rectRestrict_eq_induce]
  exact hreach

omit [Countable V] in
/-- If `|E.coordinates (E.edgeArc hxy u - E.vertex x) i| ≤ B` for every adjacent pair `x, y`, every
arc parameter `u` and every coordinate `i`, then the same bound holds for `E.axisSwap`. -/
private lemma PeriodicPlaneEmbedding.axisSwap_edgeArc_bound
    (E : PeriodicPlaneEmbedding P) {B : Real}
    (hB : ∀ {x y : V} (hxy : P.graph.Adj x y) (u) (i : Fin 2),
      |E.coordinates (E.edgeArc hxy u - E.vertex x) i| ≤ B) :
    ∀ {x y : V} (hxy : P.axisSwap.graph.Adj x y) (u) (i : Fin 2),
      |E.axisSwap.coordinates (E.axisSwap.edgeArc hxy u - E.axisSwap.vertex x) i| ≤ B := by
  intro x y hxy u i
  change |axisSwapCoordinates (E.coordinates (E.edgeArc hxy u - E.vertex x)) i| ≤ B
  rw [axisSwapCoordinates_apply]
  exact hB hxy u (Fin.rev i)

omit [Countable V] in
/-- For a probability measure `mu` and a filter `l`, if the vertical crossing probabilities of
`[a k, b k] × [c k, d k]` for the swapped embedding tend to one along `l`, then so do the
horizontal crossing probabilities of `[c k, d k] × [a k, b k]` for the original embedding. -/
private lemma PeriodicPlaneEmbedding.horizontalCrossing_tendsto_one_of_axisSwap_verticalCrossing
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    {ι : Type*} {l : Filter ι} (a b c d : ι → Real)
    (hvertical : Tendsto (fun k ↦ mu.real
      (E.axisSwap.verticalCrossingEvent (a k) (b k) (c k) (d k))) l (nhds 1)) :
    Tendsto (fun k ↦ mu.real
      (E.horizontalCrossingEvent (c k) (d k) (a k) (b k))) l (nhds 1) :=
  hvertical.squeeze tendsto_const_nhds
    (fun k ↦ measureReal_mono
      (E.axisSwap_verticalCrossingEvent_subset_horizontalCrossingEvent (a k) (b k) (c k) (d k)))
    (fun _ ↦ measureReal_le_one)

omit [Countable V] in
/-- If the joined boundary-arm events of the swapped embedding have probability tending to one, so
do horizontal crossings of the middle third of the corresponding strips. -/
lemma
    PeriodicPlaneEmbedding.horizontalCrossing_tendsto_one_of_axisSwap_finiteStripJoinedBoundaryArms
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (B : Real)
    (hB : ∀ {x y : V} (hxy : P.graph.Adj x y) (u) (i : Fin 2),
      |E.coordinates (E.edgeArc hxy u - E.vertex x) i| ≤ B)
    (hB0 : 0 ≤ B)
    (r c d : Nat → Real) (height : Nat → Nat)
    (lower upper : Nat → Finset V)
    (hgap : ∀ n, 3 * B < d n - c n)
    (harms : Tendsto (fun n ↦ mu.real
      (E.axisSwap.finiteStripJoinedBoundaryArmEvent
        (r n) (c n) (d n) (height n) (lower n) (upper n)))
      atTop (nhds 1)) :
    Tendsto (fun n ↦ mu.real
      (E.horizontalCrossingEvent
        ((2 * c n + d n) / 3) ((c n + 2 * d n) / 3)
        (r n) (r n + height n))) atTop (nhds 1) := by
  have hvertical :=
    E.axisSwap.verticalCrossing_tendsto_one_of_finiteStripJoinedBoundaryArms
      mu B (E.axisSwap_edgeArc_bound hB) hB0 r c d height lower upper hgap harms
  exact E.horizontalCrossing_tendsto_one_of_axisSwap_verticalCrossing mu
    r (fun n ↦ r n + height n) (fun n ↦ (2 * c n + d n) / 3) (fun n ↦ (c n + 2 * d n) / 3)
    hvertical

/-! ## C. Horizontal crossings with probability tending to one -/

/-- Under FKG, translation invariance and almost-sure existence and uniqueness of the infinite
cluster, for every `ε > 0` some arbitrarily tall rectangle of fixed width is crossed horizontally
with probability above `1 - ε`. -/
lemma PeriodicPlaneEmbedding.exists_horizontalCrossing_measureReal_gt_of_unique
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (r B s : Real) (hB0 : 0 ≤ B)
    (hB : ∀ {x y : V} (hxy : P.graph.Adj x y) (u) (i : Fin 2),
      |E.coordinates (E.edgeArc hxy u - E.vertex x) i| ≤ B)
    (t : Int) (ht : 3 * B < t) (m : Nat)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ n : Nat, m ≤ n ∧ 1 - epsilon <
      mu.real (E.horizontalCrossingEvent
        ((2 * s + (s + t)) / 3) ((s + 2 * (s + t)) / 3)
        r (r + n)) := by
  obtain ⟨n, hmn, hvertical⟩ :=
    E.axisSwap.exists_verticalCrossing_measureReal_gt_of_unique
      mu hFKG (P.axisSwap_isTranslationInvariant mu hTI) hunique
        r B s hB0 (E.axisSwap_edgeArc_bound hB) t ht m hepsilon
  refine ⟨n, hmn, hvertical.trans_le (measureReal_mono ?_)⟩
  exact E.axisSwap_verticalCrossingEvent_subset_horizontalCrossingEvent
    r (r + n) ((2 * s + (s + t)) / 3) ((s + 2 * (s + t)) / 3)

/-- Under FKG, translation invariance and almost-sure existence and uniqueness of the infinite
cluster, along a sequence of heights tending to infinity the horizontal crossing probability of a
rectangle of fixed width tends to one. -/
lemma PeriodicPlaneEmbedding.exists_cofinal_horizontalCrossing_tendsto_one_of_unique
    (E : PeriodicPlaneEmbedding P)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hFKG : Universality.PositivelyAssociated mu) (hTI : P.IsTranslationInvariant mu)
    (hunique : mu {omega | P.HasUniqueInfiniteCluster omega} = 1)
    (r B s : Real) (hB0 : 0 ≤ B)
    (hB : ∀ {x y : V} (hxy : P.graph.Adj x y) (u) (i : Fin 2),
      |E.coordinates (E.edgeArc hxy u - E.vertex x) i| ≤ B)
    (t : Int) (ht : 3 * B < t) :
    ∃ height : Nat → Nat,
      Tendsto height atTop atTop ∧
      Tendsto (fun k => mu.real
        (E.horizontalCrossingEvent
          ((2 * s + (s + t)) / 3) ((s + 2 * (s + t)) / 3)
          r (r + height k))) atTop (nhds 1) := by
  obtain ⟨height, hheight, hvertical⟩ :=
    E.axisSwap.exists_cofinal_verticalCrossing_tendsto_one_of_unique
      mu hFKG (P.axisSwap_isTranslationInvariant mu hTI) hunique
        r B s hB0 (E.axisSwap_edgeArc_bound hB) t ht
  exact ⟨height, hheight,
    E.horizontalCrossing_tendsto_one_of_axisSwap_verticalCrossing mu
      (fun _ ↦ r) (fun k ↦ r + height k)
      (fun _ ↦ (2 * s + (s + t)) / 3) (fun _ ↦ (s + 2 * (s + t)) / 3) hvertical⟩

/-- Dual version of `exists_cofinal_horizontalCrossing_tendsto_one_of_unique`: under positive
association (FKG) and almost-sure existence and uniqueness of the infinite cluster for the dual
measure, and translation invariance of `mu`, dual horizontal crossings of tall rectangles have
probability tending to one along a sequence of heights. -/
lemma PeriodicPlanarDualPair.exists_cofinal_complementaryDual_horizontalCrossing_tendsto_one
    {W : Type*} [DecidableEq W] [Countable W]
    {Pdual : PeriodicGraph W}
    (D : PeriodicPlanarDualPair P Pdual)
    (mu : Measure (ConfigSpace (Sym2 V))) [IsProbabilityMeasure mu]
    (hdualFKG : Universality.PositivelyAssociated (D.dualMeasure mu))
    (hTI : P.IsTranslationInvariant mu)
    (hdualUnique : D.dualMeasure mu
      {eta | Pdual.HasUniqueInfiniteCluster eta} = 1)
    (r B s : Real) (hB0 : 0 ≤ B)
    (hB : ∀ {x y : W} (hxy : Pdual.graph.Adj x y) (u) (i : Fin 2),
      |D.dualEmbedding.coordinates
        (D.dualEmbedding.edgeArc hxy u - D.dualEmbedding.vertex x) i| ≤ B)
    (t : Int) (ht : 3 * B < t) :
    ∃ height : Nat → Nat,
      Tendsto height atTop atTop ∧
      Tendsto (fun k => mu.real ((dualConfigEquiv D.edgeDual) ⁻¹'
        D.dualEmbedding.horizontalCrossingEvent
          ((2 * s + (s + t)) / 3) ((s + 2 * (s + t)) / 3)
          r (r + height k))) atTop (nhds 1) := by
  let muDual := D.dualMeasure mu
  let : IsProbabilityMeasure muDual := by
    dsimp only [muDual, PeriodicPlanarDualPair.dualMeasure]
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_dualConfigEquiv D.edgeDual).measurable.aemeasurable).mpr inferInstance
  obtain ⟨height, hheight, hlimit⟩ :=
    D.dualEmbedding.exists_cofinal_horizontalCrossing_tendsto_one_of_unique
      muDual hdualFKG (D.dualMeasure_isTranslationInvariant mu hTI)
        hdualUnique r B s hB0 hB t ht
  refine ⟨height, hheight, hlimit.congr' ?_⟩
  filter_upwards with k
  exact D.dualMeasure_measureReal mu
    (D.dualEmbedding.horizontalCrossingEvent_measurableSet
      ((2 * s + (s + t)) / 3) ((s + 2 * (s + t)) / 3)
        r (r + height k))

end StatMech.FK.PeriodicPlanar
