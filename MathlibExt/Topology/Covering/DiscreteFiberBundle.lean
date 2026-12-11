/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.NumberOfSheets

/-!
# When a covering space is a bundle with a specified discrete fiber

The obstruction is variation in the number of sheets, not a failure of the projection to be
surjective: an everywhere-empty covering is a bundle with empty model fiber. The total space
of the family of actual fibers is given the topology transported from the original space.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Example 4.42,
  p. 377. Page numbers here are those of that edition.
-/

public noncomputable section

open Set Function Topology Bundle

universe u v w
namespace IsCoveringMap

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
variable {F : Type w} [TopologicalSpace F]

private def emptyChart [IsEmpty E] [IsEmpty F] : Trivialization F p where
  toOpenPartialHomeomorph := (Homeomorph.empty : E ≃ₜ B × F).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun z := isEmptyElim z

private theorem charts_of_equiv [DiscreteTopology F] (hp : IsCoveringMap p)
    (h : ∀ b, Nonempty ((p ⁻¹' {b}) ≃ F)) (b : B) :
    ∃ t : Trivialization F p, b ∈ t.baseSet := by
  cases isEmpty_or_nonempty F with
  | inl hf =>
    have : IsEmpty E := ⟨fun z ↦ isEmptyElim ((h (p z)).some ⟨z, rfl⟩)⟩
    exact ⟨emptyChart, trivial⟩
  | inr hf =>
    have : DiscreteTopology (p ⁻¹' {b}) := (hp b).1
    let e : (p ⁻¹' {b}) ≃ₜ F := (h b).some.toHomeomorphOfDiscrete
    have : Nonempty (p ⁻¹' {b}) := ⟨e.symm hf.some⟩
    exact ⟨(hp b).toTrivialization.transFiberHomeomorph e, (hp b).mem_toTrivialization_baseSet⟩

/-- **Which coverings are bundles with a fixed discrete fiber?** A projection admits bundle
charts with discrete model fiber $F$ around every base point exactly when it is a covering
and each of its fibers has the cardinality of $F$. Distinct components may have different
numbers of sheets, so the fixed-fiber condition cannot in general be dropped.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for discrete-fiber bundles and coverings with
equicardinal fibers. The formulation for a prescribed model, including the empty model, is
derived here. -/
theorem discreteCharts_iff [DiscreteTopology F] :
    (∀ b, ∃ t : Trivialization F p, b ∈ t.baseSet) ↔ IsCoveringMap p ∧
      ∀ b, Cardinal.lift.{w} (Cardinal.mk (p ⁻¹' {b})) = Cardinal.lift.{u} (Cardinal.mk F) := by
  constructor
  · intro h; refine ⟨IsFiberBundle.isCoveringMap h, fun b ↦ ?_⟩
    obtain ⟨t, ht⟩ := h b
    exact Cardinal.lift_mk_eq'.mpr ⟨(t.preimageSingletonHomeomorph ht).toEquiv⟩
  · rintro ⟨hp, h⟩; exact charts_of_equiv hp fun b ↦ Cardinal.lift_mk_eq'.mp (h b)

namespace FiberFamily

variable (p) (F)

/-- **Topology on the total space of the actual fibers.** Give pairs $(b,e)$ with $p(e)=b$
the topology induced by sending $(b,e)$ to $e$. This is generally not the disjoint-union
topology of the individual fibers. The choice of model fiber does not affect the topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for a covering as a discrete-fiber bundle.
The induced topology on the indexed total space is specified here. -/
@[expose, instance_reducible] def topology : TopologicalSpace (TotalSpace F (fun b ↦ p ⁻¹' {b})) :=
  TopologicalSpace.induced (fun z ↦ z.2.val) inferInstance

attribute [local instance] topology

/-- **Recovering a space from the total space of its fibers.** The family of subspace fibers
of a map has a total space canonically homeomorphic to the original space when equipped
with the topology induced by forgetting the base coordinate. The projection is the original
map under this homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for the discrete-bundle setting.
The canonical identification for an arbitrary map with this induced topology is derived here. -/
@[expose] def totalHomeomorph : (TotalSpace F (fun b ↦ p ⁻¹' {b})) ≃ₜ E where
  toFun z := z.2.val
  invFun z := ⟨p z, z, rfl⟩
  left_inv := by rintro ⟨b, z, rfl⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

omit [TopologicalSpace B] [TopologicalSpace F] in
@[simp] theorem totalHomeomorph_apply (z : TotalSpace F (fun b ↦ p ⁻¹' {b})) :
    totalHomeomorph p F z = z.2.val := rfl

omit [TopologicalSpace B] [TopologicalSpace F] in
@[simp] theorem totalHomeomorph_symm_apply (z : E) :
    (totalHomeomorph p F).symm z = ⟨p z, z, rfl⟩ := rfl

omit [TopologicalSpace B] [TopologicalSpace F] in
/-- **The projection of the fiber family agrees with the original map.** Under the canonical
homeomorphism from the total space of the actual fibers to the domain, projecting to the
base is exactly the original map, without a change of coordinates in the base.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for the discrete-bundle setting.
The formula for the projection of the indexed family is derived here. -/
theorem proj_eq : π F (fun b ↦ p ⁻¹' {b}) = p ∘ totalHomeomorph p F :=
  funext fun z ↦ z.2.2.symm

variable {p F}
private theorem cast_baseSet {X : Type*} [TopologicalSpace X] {q r : X → B} (h : q = r)
    (t : Trivialization F q) : (h ▸ t : Trivialization F r).baseSet = t.baseSet := by
  cases h; rfl

private def familyChart (t : Trivialization F p) :
    Trivialization F (π F (fun b ↦ p ⁻¹' {b})) :=
  (proj_eq p F).symm ▸ t.compHomeomorph (totalHomeomorph p F)

private theorem mem_familyChart (t : Trivialization F p) (b : B) :
    b ∈ (familyChart t).baseSet ↔ b ∈ t.baseSet := by
  unfold familyChart; rw [cast_baseSet]; rfl

/-- **A discrete bundle on the actual fibers of a covering.** If all subspace fibers of a
covering have the cardinality of a fixed discrete space $F$, the family of these very
fibers carries a fiber-bundle structure with model $F$. Its total space retains the original
topology and projection; the construction gives local charts, not a global trivialization.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for the bundle conclusion. The realization
on the indexed family of subspace fibers, including zero sheets, is derived here. -/
@[instance_reducible] def bundle [DiscreteTopology F] (hp : IsCoveringMap p)
    (size : ∀ b, Cardinal.lift.{w} (Cardinal.mk (p ⁻¹' {b})) = Cardinal.lift.{u} (Cardinal.mk F)) :
    FiberBundle F (fun b ↦ p ⁻¹' {b}) where
  totalSpaceMk_isInducing' b :=
    (totalHomeomorph p F).isInducing.of_comp_iff.mp
      (show IsInducing (fun z : p ⁻¹' {b} ↦ z.val) from IsInducing.subtypeVal)
  trivializationAtlas' := range fun b ↦ familyChart ((discreteCharts_iff.mpr ⟨hp, size⟩ b).choose)
  trivializationAt' b := familyChart ((discreteCharts_iff.mpr ⟨hp, size⟩ b).choose)
  mem_baseSet_trivializationAt' b := (mem_familyChart _ _).mpr
    ((discreteCharts_iff.mpr ⟨hp, size⟩ b).choose_spec)
  trivialization_mem_atlas' b := mem_range_self b

/-- **The fixed-fiber criterion for the reconstructed bundle.** The indexed family of
subspace fibers, with total space topologized by the original domain, admits a bundle
structure with prescribed discrete model $F$ exactly when the projection is a covering and
all its fibers have the cardinality of $F$.

Source: The indexed-family equivalence is derived here from the chart criterion in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Example 4.42, p. 377. -/
theorem nonempty_bundle_iff [DiscreteTopology F] :
    Nonempty (FiberBundle F (fun b ↦ p ⁻¹' {b})) ↔ IsCoveringMap p ∧
      ∀ b, Cardinal.lift.{w} (Cardinal.mk (p ⁻¹' {b})) = Cardinal.lift.{u} (Cardinal.mk F) := by
  constructor
  · rintro ⟨inst⟩
    have pc := FiberBundle.isCoveringMap (F := F) (E := fun b ↦ p ⁻¹' {b})
    rw [proj_eq] at pc
    exact ⟨(IsCoveringMap.comp_homeomorph_iff (totalHomeomorph p F)).mp pc, fun b ↦
      Cardinal.mk_congr_lift (FiberBundle.homeomorphAt F (fun b ↦ p ⁻¹' {b}) b).toEquiv⟩
  · rintro ⟨hp, h⟩; exact ⟨bundle hp h⟩

/-- **A covering of a connected base is a discrete-fiber bundle.** Over a preconnected base
with a chosen point, use the subspace fiber at that point as the common model. There is no
need to assume that the base is locally path connected or that the total space is connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for connected bases. Empty fibers are allowed
here, and the cardinality comparison uses connectedness rather than path transport. -/
@[instance_reducible] def bundleAt [PreconnectedSpace B] (hp : IsCoveringMap p) (b : B) :
    FiberBundle (p ⁻¹' {b}) (fun x ↦ p ⁻¹' {x}) := by
  have := (hp b).1
  exact bundle hp (fun x ↦ congrArg Cardinal.lift (hp.cardinalMk_fiber_eq x b))

variable (p)

/-- **The sheet-number stratum of a base point.** This is the set of base points with
fibers of the same cardinality as the fiber at the chosen point. It distinguishes different
infinite cardinalities as well as different finite sheet numbers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, p. 56, for sheet cardinality. Its level set is used here. -/
@[expose] def sheetStratum (b : B) : Set B :=
  {x | Cardinal.mk (p ⁻¹' {x}) = Cardinal.mk (p ⁻¹' {b})}
variable {p}

/-- **Sheet-number strata of a covering are open and closed.** The base points with any
specified fiber cardinality occurring in a covering form a clopen subset of the base.

Source: Derived here from local constancy of the sheet number; see A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, p. 56, for local constancy. -/
theorem isClopen_sheetStratum (hp : IsCoveringMap p) (b : B) : IsClopen (sheetStratum p b) :=
  hp.isLocallyConstant_cardinalMk_fiber.isClopen_fiber _

/-- **A covering is a discrete bundle on each sheet-number stratum.** Restrict a covering
to the base points whose fibers have the same cardinality as the fiber over a chosen point.
This locus is both open and closed, and the restriction is a bundle with that chosen fiber
as model. This applies also when the base is disconnected and the sheet numbers are infinite.

Source: The stratum-wise construction is derived here from the constant sheet-number
criterion of A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377. -/
@[instance_reducible] def bundleOnSheetStratum (hp : IsCoveringMap p) (b : B) :
    FiberBundle (p ⁻¹' {b}) (fun x ↦ (sheetStratum p b).restrictPreimage p ⁻¹' {x}) := by
  let s := sheetStratum p b
  have hcov : IsCoveringMap (s.restrictPreimage p) := hp.restrictPreimage s
  have := (hp b).1
  refine bundle hcov fun x ↦ Cardinal.lift_mk_eq'.mpr ?_
  exact ⟨((hp x.val).restrictPreimage s x.property).fiberHomeomorph.symm.toEquiv.trans
    (Cardinal.eq.mp x.property).some⟩

end FiberFamily
end IsCoveringMap

namespace Bundle.Trivialization
variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  {p : E → B} (t s : Trivialization F p)

/-- **A change of sheet labels is locally constant one sheet at a time.** Fix a sheet label
in a discrete-fiber bundle chart. On the overlap with a second chart, the corresponding
label in that chart is a locally constant function of the base point. In particular, this
applies even when the discrete model fiber is infinite.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for discrete-fiber bundle charts.
Local constancy of the change of an individual label is derived here. -/
theorem isLocallyConstant_sheetPermutation_apply [DiscreteTopology F] (i : F) :
    IsLocallyConstant (fun b : (t.baseSet ∩ s.baseSet : Set B) ↦ t.coordChange s b i) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  exact continuous_snd.comp <| s.toOpenPartialHomeomorph.continuousOn.comp_continuous
    (t.continuousOn_symm_prodMk_left.comp_continuous continuous_subtype_val (fun b ↦ b.2.1))
    (fun b ↦ s.mem_source.mpr (by rw [t.proj_symm_apply' b.2.1]; exact b.2.2))

/-- **For a finite covering, the entire change of sheet labels is locally constant.**
On an overlap of charts with finite discrete model fiber, there is a neighborhood of each
point on which the whole permutation of the fiber is fixed simultaneously.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.42, p. 377, for discrete-fiber bundle charts.
Simultaneous local constancy for a finite set of labels is derived here. -/
theorem isLocallyConstant_sheetPermutation [DiscreteTopology F] [Finite F] :
    IsLocallyConstant (fun b : (t.baseSet ∩ s.baseSet : Set B) ↦
      (t.coordChangeHomeomorph s b.2.1 b.2.2).toEquiv) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr; intro b
  exact (Filter.eventually_all.mpr (fun i ↦ (t.isLocallyConstant_sheetPermutation_apply s i)
    |>.eventually_eq b)).mono (fun _ h ↦ Equiv.ext h)

end Bundle.Trivialization
