/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.UniversalCover
public import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Homotopy.Product

/-! # Simply connected covering spaces of products -/

open Topology Filter Set Function

noncomputable section

namespace Topology.ProductCover

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

private def insert [DecidableEq ι] (x : ∀ i, X i) (i : ι) : C(X i, ∀ j, X j) :=
  ⟨Function.update x i, (continuous_update i).comp (continuous_const.prodMk continuous_id)⟩

private lemma coordinate_loop [DecidableEq ι] (x : ∀ i, X i) (i : ι) {a : X i} (p : Path a a)
    (h : (p.map (insert x i).continuous).Homotopic (Path.refl _)) : p.Homotopic (.refl _) := by
  have e : a = (insert x i a) i := (update_self ..).symm
  have H := (h.map (ContinuousMap.eval i)).pathCast e e
  exact ⟨H.some.cast (Path.ext (funext (fun t ↦ update_self i (p t) x)))
    (Path.ext (funext (fun _ ↦ update_self i a x)))⟩

private lemma factors (x : ∀ i, X i) (h : SemilocallySimplyConnectedSpace (∀ i, X i)) (i : ι) :
    SemilocallySimplyConnectedSpace (X i) := by
  classical
  constructor
  intro a
  let j := insert x i
  obtain ⟨U, hU, hloop⟩ := h.exists_mem_nhds (j a)
  refine ⟨j ⁻¹' U, j.continuous.continuousAt hU, ?_⟩
  intro p hp
  exact coordinate_loop x i p (hloop (p.map j.continuous) hp)

private lemma support [∀ i, PathConnectedSpace (X i)]
    (h : SemilocallySimplyConnectedSpace (∀ i, X i)) :
    {i | ¬ SimplyConnectedSpace (X i)}.Finite := by
  classical
  have bad (i : ι) (hi : ¬ SimplyConnectedSpace (X i)) :
      ∃ x : X i, ∃ p : Path x x, ¬ p.Homotopic (.refl x) := by
    by_contra! he
    exact hi (simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, he⟩)
  have pick (i : ι) : ∃ x : X i, ¬ SimplyConnectedSpace (X i) →
      ∃ p : Path x x, ¬ p.Homotopic (.refl x) := by
    by_cases hi : SimplyConnectedSpace (X i)
    · exact ⟨Classical.arbitrary _, fun h ↦ (h hi).elim⟩
    · exact ⟨(bad i hi).choose, fun _ ↦ (bad i hi).choose_spec⟩
  choose x hx using pick
  obtain ⟨U, hU, hloop⟩ := h.exists_mem_nhds x
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨s, hs, V, hV, hsub⟩ := hU
  apply hs.subset
  intro i hi
  by_contra his
  obtain ⟨p, hp⟩ := hx i hi
  let j := insert x i
  have hj : j (x i) = x := update_eq_self i x
  let q := (p.map j.continuous).cast hj.symm hj.symm
  have H := hloop q (fun t ↦ hsub (fun k hk ↦ by
    have hki : k ≠ i := fun e ↦ his (e ▸ hk)
    change Function.update x i (p t) k ∈ V k
    simpa only [update_of_ne hki] using mem_of_mem_nhds (hV k)))
  have hh := H.map (ContinuousMap.eval i)
  exact hp ⟨hh.some.cast (Path.ext (funext (fun t ↦ update_self i (p t) x))) rfl⟩

private lemma assemble (h : ∀ i, SemilocallySimplyConnectedSpace (X i))
    (hs : {i | ¬ SimplyConnectedSpace (X i)}.Finite) :
    SemilocallySimplyConnectedSpace (∀ i, X i) := by
  classical
  constructor
  intro x
  choose U hU hloop using fun i ↦ (h i).exists_mem_nhds (x i)
  let s := {i | ¬ SimplyConnectedSpace (X i)}
  refine ⟨s.pi U, by rw [nhds_pi]; exact Filter.pi_mem_pi hs (fun i _ ↦ hU i), ?_⟩
  intro p hp
  let q (i : ι) := p.map (continuous_apply i)
  have H (i : ι) : (q i).Homotopic (.refl (x i)) := by
    by_cases hi : SimplyConnectedSpace (X i)
    · exact SimplyConnectedSpace.paths_homotopic ..
    · exact hloop i (q i) (fun t ↦ hp t i hi)
  exact ⟨Path.Homotopic.piHomotopy q (fun i ↦ .refl (x i)) (fun i ↦ (H i).some)⟩

/-- **When a product is semilocally simply connected.**

A product of path-connected spaces is semilocally simply connected exactly when each
factor is semilocally simply connected and only finitely many factors are not simply
connected. No local path-connectedness assumption is needed for this criterion.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, printed p. 63, for the neighborhood condition on loops.
The arbitrary-product criterion is derived here; compare §1.B, Example 1B.5, printed p. 88,
for the finite-product case of universal covers. -/
public theorem semilocallySimplyConnected_iff [∀ i, PathConnectedSpace (X i)] :
    SemilocallySimplyConnectedSpace (∀ i, X i) ↔
    (∀ i, SemilocallySimplyConnectedSpace (X i)) ∧ {i | ¬ SimplyConnectedSpace (X i)}.Finite :=
  ⟨fun h ↦ ⟨factors (fun i ↦ Classical.arbitrary (X i)) h, support h⟩, fun h ↦ assemble h.1 h.2⟩

/-- **Semilocal simple connectivity from a local homeomorphism.**

The image of a simply connected space under a surjective local homeomorphism is semilocally
simply connected. In particular this holds for a surjective covering map, with no local
path-connectedness assumption on its base.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, printed p. 63, necessity of the neighborhood condition
for a simply connected covering space; the local homeomorphism version is derived here. -/
public theorem semilocallySimplyConnected_of_localHomeomorph {Y E : Type*} [TopologicalSpace Y]
    [TopologicalSpace E]
    [SimplyConnectedSpace E] {p : E → Y} (hp : IsLocalHomeomorph p) (hs : Surjective p) :
    SemilocallySimplyConnectedSpace Y := by
  constructor
  intro y
  obtain ⟨a, rfl⟩ := hs y
  obtain ⟨e, ha, hpe⟩ := hp a
  have ht : p a ∈ e.target := hpe ▸ e.map_source ha
  refine ⟨e.target, e.open_target.mem_nhds ht, ?_⟩
  intro γ hγ
  let δ : Path (e.symm (p a)) (e.symm (p a)) :=
    { toFun := fun t ↦ e.symm (γ t)
      continuous_toFun := e.continuousOn_symm.comp_continuous γ.continuous hγ
      source' := by simp
      target' := by simp }
  let f : C(E, Y) := ⟨p, hp.continuous⟩
  have he : ∀ y ∈ e.target, p (e.symm y) = y := fun y hy ↦ hpe ▸ e.right_inv hy
  have H := ((SimplyConnectedSpace.paths_homotopic δ (.refl _)).map f).pathCast
    (he _ ht).symm (he _ ht).symm
  exact ⟨H.some.cast (Path.ext (funext (fun t ↦ he _ (hγ t))))
    (Path.ext (funext (fun _ ↦ he _ ht)))⟩

universe a b

/-- **When a product admits a simply connected covering space.**

For path-connected, locally path-connected factors, their product admits a surjective cover
with simply connected total space exactly when each factor is semilocally simply connected
and only finitely many are not simply connected. The assertion concerns all covers of
the product, not just products of specified covers.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, printed pp. 63–65, for the existence criterion for
universal covers; §1.B, Example 1B.5, printed p. 88, for finite products. The criterion
for an arbitrary index set is derived here. -/
public theorem exists_simplyConnected_cover_iff {ι : Type a} {X : ι → Type b}
    [∀ i, TopologicalSpace (X i)]
    [∀ i, PathConnectedSpace (X i)] [∀ i, LocallyPathConnectedSpace (X i)] :
    (∃ (E : Type (max a b)) (_ : TopologicalSpace E) (p : E → ∀ i, X i),
      SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Surjective p) ↔
      (∀ i, SemilocallySimplyConnectedSpace (X i)) ∧ {i | ¬ SimplyConnectedSpace (X i)}.Finite := by
  rw [← semilocallySimplyConnected_iff]
  constructor
  · rintro ⟨E, t, p, h, hp, hs⟩
    exact semilocallySimplyConnected_of_localHomeomorph hp.isLocalHomeomorph hs
  · intro h
    exact UniversalCover.exists_isCoveringMap_simplyConnectedSpace

/-- **Finite products of contractible covering spaces.**

For a finite family of surjective covers with contractible total spaces, the coordinate
projection from the product of the total spaces is a surjective cover with contractible
total space. No local path-connectedness of the bases is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.B, Example 1B.5, printed p. 88, for the product of universal
covers of two aspherical spaces. The finite-family statement is derived here. -/
public theorem contractibleCover_pi {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, ContractibleSpace (E i)] [Finite ι] (p : ∀ i, E i → X i)
    (hp : ∀ i, IsCoveringMap (p i)) (hs : ∀ i, Function.Surjective (p i)) :
    IsCoveringMap (Pi.map p) ∧ Function.Surjective (Pi.map p) ∧ ContractibleSpace (∀ i, E i) := by
  refine ⟨IsCoveringMap.piMap hp, Surjective.piMap hs, ?_⟩
  choose x h using fun i ↦ id_nullhomotopic (E i)
  apply (contractible_iff_id_nullhomotopic _).mpr
  let H := ContinuousMap.Homotopy.pi fun i ↦
    (h i).some.comp (ContinuousMap.Homotopy.refl (ContinuousMap.eval i))
  exact ⟨x, ⟨H.cast (by ext; rfl) (by ext; rfl)⟩⟩

end Topology.ProductCover
