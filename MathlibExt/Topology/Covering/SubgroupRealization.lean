/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import MathlibExt.Topology.Covering.DeckTransformations

/-!
# Realizing subgroups of the fundamental group by covering spaces

For a path-connected, locally path-connected and semilocally simply connected base, construct a
path-connected based covering whose image subgroup is the prescribed subgroup. Take the orbit
space of the universal cover by the corresponding subgroup of deck transformations. Over a
small open set, two projected sheets either agree or are disjoint; this works for arbitrary
subgroups, not just normal ones.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Proposition 1.36 and its proof, pp. 66–67. Page numbers here are those of that edition.
-/

open Set Function Topology MulAction FundamentalGroup

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) (K : Subgroup G)

private def subgroupProj (hp : IsQuotientCoveringMap p G) (K : Subgroup G) :
    orbitRel.Quotient K E → X :=
  Quotient.lift p fun u v h ↦ by
    obtain ⟨k, hk⟩ := h
    exact (congrArg p hk).symm.trans (hp.map_smul (k : G))

private lemma isCoveringMap_subgroupProj : IsCoveringMap (subgroupProj hp K) := by
  classical
  let := hp.toContinuousConstSMul
  let := hp.isCancelSMul
  have : ContinuousConstSMul K E := ⟨fun k ↦ continuous_const_smul (k : G)⟩
  let q : E → orbitRel.Quotient K E := Quotient.mk _
  let f := subgroupProj hp K
  have hc : Continuous f := isQuotientMap_quotient_mk'.continuous_iff.mpr hp.continuous
  have hq : IsOpenMap q := isOpenMap_quotient_mk'_mul
  have hop : IsOpenMap f := hp.isCoveringMap.isOpenMap.of_comp
    isQuotientMap_quotient_mk'.continuous Quotient.mk_surjective
  intro x
  obtain ⟨e, rfl⟩ := hp.surjective x
  obtain ⟨c, he, hc'⟩ := hp.isCoveringMap.isLocalHomeomorph e
  let U := c.source
  have hU : IsOpen U := c.open_source
  have inj : U.InjOn p := hc' ▸ c.injOn
  -- Index by distinct projected sheets, so coincident translates contribute only once.
  let sheet (g : G) : Set (orbitRel.Quotient K E) := (fun u ↦ q (g • u)) '' U
  let J := range sheet
  let _ : TopologicalSpace J := ⊥
  have _ : DiscreteTopology J := ⟨rfl⟩
  have _ : Nonempty J := ⟨⟨sheet 1, mem_range_self 1⟩⟩
  have _ : Nonempty (X → orbitRel.Quotient K E) := ⟨fun _ ↦ q e⟩
  have him (g : G) : f '' sheet g = p '' U := by
    rw [image_image]
    exact congrArg (fun v : E → X ↦ v '' U) (funext fun u ↦ hp.map_smul g)
  have hsheet (g : G) : IsOpen (sheet g) := (hq.comp (Homeomorph.smul g).isOpenMap) _ hU
  have meet (g h : G) (w : (sheet g ∩ sheet h).Nonempty) : sheet g = sheet h := by
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hba⟩ := w
    obtain ⟨k, hk⟩ := Quotient.exact hba
    change (k : G) • (g • a) = h • b at hk
    have hab : b = a := inj hb ha (by simpa only [hp.map_smul] using (congrArg p hk).symm)
    subst b
    have hkg : (k : G) * g = h := IsCancelSMul.right_cancel _ _ a (by simpa [mul_smul] using hk)
    rw [← hkg]
    apply congrArg (fun v : E → orbitRel.Quotient K E ↦ v '' U)
    funext u
    rw [mul_smul]
    exact (orbitRel.Quotient.quotient_smul_eq (g := k) (a := g • u)).symm
  let t := IsOpen.trivializationDiscrete (f := f) (fun j : J ↦ j.val) (p '' U)
    (hp.isCoveringMap.isOpenMap _ hU)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
  refine IsEvenlyCovered.of_trivialization (t := t ?open_iff ?inj ?surj ?disjoint ?exhaustive) ?_
  case open_iff =>
    rintro ⟨_, g, rfl⟩ W hW
    refine ⟨fun h ↦ (h.preimage hc).inter (hsheet g), fun h ↦ ?_⟩
    simpa [image_preimage_inter, him, inter_eq_left.mpr hW] using hop _ h
  case inj =>
    rintro ⟨_, g, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    apply congrArg (fun u : E ↦ q (g • u))
    exact inj ha hb (by simpa only [f, q, subgroupProj, Quotient.lift_mk, hp.map_smul] using hab)
  case surj =>
    rintro ⟨_, g, rfl⟩
    exact (him g).ge
  case disjoint =>
    rintro ⟨_, g, rfl⟩ ⟨_, h, rfl⟩ hne
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp
      fun hw ↦ hne (Subtype.ext (meet g h hw)))
  case exhaustive =>
    rintro ⟨u⟩ ⟨v, hv, heq⟩
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp heq.symm
    exact mem_iUnion.mpr ⟨⟨_, mem_range_self g⟩, v, hv, congrArg q hg⟩
  exact ⟨e, he, rfl⟩

private lemma subgroupProj_range {x : X} (e : p ⁻¹' {x}) :
    let df := isCoveringMap_subgroupProj hp K
    let a : (subgroupProj hp K) ⁻¹' {x} := ⟨⟦(e : E)⟧, e.2⟩
    (mapOfEq ⟨subgroupProj hp K, df.continuous⟩ (x := a.val) (y := x) a.2).range =
      K.op.comap (hp.fundamentalGroupToMulOpposite e) := by
  let q : C(E, orbitRel.Quotient K E) := ⟨Quotient.mk _, isQuotientMap_quotient_mk'.continuous⟩
  let f := subgroupProj hp K
  have hf := isCoveringMap_subgroupProj hp K
  let a : f ⁻¹' {x} := ⟨q e, e.2⟩
  ext γ
  change γ ∈ (mapOfEq ⟨f, hf.continuous⟩ (x := a.val) (y := x) a.2).range ↔
    (hp.fundamentalGroupToMulOpposite e γ).unop ∈ K
  rw [hf.mem_range_mapOfEq_iff_monodromy_eq a γ]
  let v := hp.isCoveringMap.monodromy γ.asHom e
  let b : f ⁻¹' {x} := ⟨q v, v.2⟩
  -- Project a lifted path upstairs to compute its endpoint in the intermediate cover.
  have hb : hf.monodromy γ.asHom a = b := by
    apply hf.monodromy_eq_of_map_eq ((hp.isCoveringMap.liftPathQuotient γ.asHom e).map q)
    rw [← Path.Homotopic.Quotient.map_comp]
    exact hp.isCoveringMap.map_liftPathQuotient γ.asHom e
  rw [hb, Subtype.ext_iff]
  change q v = q e ↔ _
  have hv := hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ)
  constructor
  · intro heq
    obtain ⟨k, hk⟩ := Quotient.exact heq
    have := hp.isCancelSMul
    have h : (hp.fundamentalGroupToMulOpposite e γ).unop = k.val :=
      IsCancelSMul.right_cancel _ _ e.val (hv.trans hk.symm)
    exact h ▸ k.property
  · intro hk
    apply Quotient.sound
    exact ⟨⟨_, hk⟩, hv⟩

end IsQuotientCoveringMap

public section

universe u

namespace UniversalCover

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X]

/-- **Every subgroup of the fundamental group is realized by a covering space.** Let $X$ be
path-connected, locally path-connected and semilocally simply connected, and fix $x\in X$.
For any subgroup $H\leq\pi_1(X,x)$ there are a path-connected space $E$, a surjective covering
map $p:E\to X$, and a point $e$ over $x$ such that the image of
$p_*:\pi_1(E,e)\to\pi_1(X,x)$ is $H$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=75),
online edition, §1.3, Proposition 1.36 and its proof, pp. 66–67. -/
theorem exists_coveringMap_range_eq (x : X) (H : Subgroup (FundamentalGroup X x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : PathConnectedSpace E) (p : C(E, X)) (e : E)
      (he : p e = x), IsCoveringMap p ∧ Surjective p ∧ (mapOfEq p he).range = H := by
  let p := proj (x₀ := x)
  let e : p ⁻¹' {x} := ⟨basepoint x, rfl⟩
  have hp : IsQuotientCoveringMap p (deck p) :=
    isCoveringMap_proj.isQuotientCoveringMap_deck_of_simplyConnectedSpace proj_surjective
  let θ := hp.fundamentalGroupEquiv e
  let K := (H.map θ.toMonoidHom).unop
  let f := IsQuotientCoveringMap.subgroupProj hp K
  have hf := IsQuotientCoveringMap.isCoveringMap_subgroupProj hp K
  have hs : Surjective f := by
    intro y
    obtain ⟨v, hv⟩ := proj_surjective (x₀ := x) y
    exact ⟨⟦v⟧, hv⟩
  refine ⟨MulAction.orbitRel.Quotient K (UniversalCover x), inferInstance, inferInstance,
    ⟨f, hf.continuous⟩, ⟦basepoint x⟧, rfl, hf, hs, ?_⟩
  have h := IsQuotientCoveringMap.subgroupProj_range hp K e
  change (mapOfEq ⟨f, hf.continuous⟩ (x := ⟦basepoint x⟧) (y := x) rfl).range = H
  refine h.trans ?_
  change ((H.map θ.toMonoidHom).comap θ.toMonoidHom) = H
  exact Subgroup.comap_map_eq_self_of_injective θ.injective H

end UniversalCover
