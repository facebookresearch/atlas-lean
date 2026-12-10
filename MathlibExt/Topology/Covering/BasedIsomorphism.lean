/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.LocallyPathConnected
import MathlibExt.Topology.Covering.Lemmas

/-!
# Based isomorphisms between connected covering spaces

For two path-connected covering spaces of a locally path-connected space, an isomorphism over
the base taking one chosen point to the other exists exactly when the induced fundamental groups
have equal images. Local path-connectedness is required only on the base; it passes to the total
spaces. As a consequence, two simply connected covering spaces over a path-connected, locally
path-connected base are isomorphic. Neither result assumes semilocal simple connectivity of the
base: the two covers are already given.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  p. 63, Proposition 1.37, p. 67, and the paragraph after Theorem 1.38 on p. 68. Page numbers
  here are those of that edition.
-/

public section

open Topology Filter Set Function FundamentalGroup

namespace IsCoveringMap

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X}

/-- **Local path-connectedness lifts to a cover.** If $p:E\to X$ is a covering map and $X$
is locally path-connected, then $E$ is locally path-connected: at every point of $E$,
path-connected neighbourhoods form a neighbourhood basis.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=72),
online edition, §1.3, p. 63, in the discussion of locally path-connected base spaces. -/
theorem locallyPathConnectedSpace (hp : IsCoveringMap p) [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace E := by
  constructor
  intro x
  rw [hasBasis_self]
  intro U hxU
  obtain ⟨φ, hx, _⟩ := hp.isLocalHomeomorph x
  have := φ.open_target.locallyPathConnectedSpace
  have := φ.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let x' : φ.source := ⟨x, hx⟩
  obtain ⟨s, ⟨hs, hpc⟩, hsub⟩ := (path_connected_basis x').mem_iff.mp
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hxU)
  exact ⟨Subtype.val '' s, φ.open_source.isOpenMap_subtype_val.image_mem_nhds hs,
    hpc.image continuous_subtype_val, image_subset_iff.mpr hsub⟩

private lemma mapOfEq_refl (f : C(E, X)) (a : E) :
    mapOfEq f (x := a) rfl = map f a := by
  ext γ : 1
  rw [CategoryTheory.End.ext_iff, mapOfEq_apply, map_apply_asHom]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

private lemma range_eq_of_based_homeomorph (hp : Continuous p) (hq : Continuous q)
    {x : X} (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) (H : E ≃ₜ F)
    (hb : H e = f) (hc : q ∘ H = p) :
    (mapOfEq ⟨p, hp⟩ e.2).range = (mapOfEq ⟨q, hq⟩ f.2).range := by
  obtain ⟨a, ha⟩ := e
  obtain ⟨b, hb'⟩ := f
  change H a = b at hb
  subst b
  subst p
  change q (H a) = x at ha
  subst x
  change (mapOfEq ⟨q ∘ H, hp⟩ (x := a) rfl).range = (mapOfEq ⟨q, hq⟩ (x := H a) rfl).range
  simp only [mapOfEq_refl]
  ext γ
  constructor
  · rintro ⟨δ, rfl⟩
    refine ⟨map ⟨H, H.continuous⟩ a δ, ?_⟩
    rw [CategoryTheory.End.ext_iff, map_apply_asHom, map_apply_asHom, map_apply_asHom]
    exact (Path.Homotopic.Quotient.map_comp ..).symm
  · rintro ⟨δ, rfl⟩
    let K : C(F, E) := ⟨H.symm, H.symm.continuous⟩
    refine ⟨mapOfEq K (H.symm_apply_apply a) δ, ?_⟩
    rw [CategoryTheory.End.ext_iff, map_apply_asHom, map_apply_asHom, mapOfEq_apply]
    change ((δ.asHom.map K).cast (H.symm_apply_apply a).symm (H.symm_apply_apply a).symm).map
      ⟨q ∘ H, hp⟩ = δ.asHom.map ⟨q, hq⟩
    rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.map_comp]
    generalize δ.asHom = c
    induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    exact congrArg q (H.apply_symm_apply _)

private lemma lift_of_range_le [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) {x : X} (e : p ⁻¹' {x}) (f : q ⁻¹' {x})
    (hle : (mapOfEq ⟨p, hp.continuous⟩ e.2).range ≤ (mapOfEq ⟨q, hq.continuous⟩ f.2).range) :
    ∃ H : C(E, F), H e = f ∧ q ∘ H = p := by
  obtain ⟨a, rfl⟩ := e
  apply (hq.existsUnique_continuousMap_lifts_of_range_le (f := ⟨p, hp.continuous⟩) f.2 ?_).exists
  intro γ hγ
  obtain ⟨δ, rfl⟩ := hγ
  apply hle
  refine ⟨δ, ?_⟩
  change mapOfEq ⟨p, hp.continuous⟩ (x := a) rfl δ = map ⟨p, hp.continuous⟩ a δ
  rw [mapOfEq_refl]

/-- **Based isomorphism criterion for covering spaces.** Let $p:E\to X$ and $q:F\to X$ be
covering maps over a locally path-connected space $X$, with $E$ and $F$ path-connected. Choose
$x\in X$, $e\in p^{-1}(x)$ and $f\in q^{-1}(x)$. There is a homeomorphism $H:E\to F$ with
$q\circ H=p$ and $H(e)=f$ if and only if the images of the two induced homomorphisms coincide
as subgroups of $\pi_1(X,x)$:

$$
p_*\pi_1(E,e)=q_*\pi_1(F,f).
$$

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76),
online edition, §1.3, Proposition 1.37, p. 67, stated there for a path-connected base. -/
theorem exists_based_homeomorph_iff_range_eq [LocallyPathConnectedSpace X]
    [PathConnectedSpace E] [PathConnectedSpace F] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) :
    (∃ H : E ≃ₜ F, H e = f ∧ q ∘ H = p) ↔
      (mapOfEq ⟨p, hp.continuous⟩ e.2).range = (mapOfEq ⟨q, hq.continuous⟩ f.2).range := by
  constructor
  · rintro ⟨H, hb, hc⟩
    exact range_eq_of_based_homeomorph hp.continuous hq.continuous e f H hb hc
  · intro heq
    have := hp.locallyPathConnectedSpace
    have := hq.locallyPathConnectedSpace
    obtain ⟨H, H₀, hH⟩ := lift_of_range_le hp hq e f heq.le
    obtain ⟨K, K₀, hK⟩ := lift_of_range_le hq hp f e heq.ge
    have hKH : K ∘ H = id := hp.eq_of_comp_eq (K.continuous.comp H.continuous) continuous_id
      (by rw [← comp_assoc, hK, hH, comp_id]) e (by simp [H₀, K₀])
    have hHK : H ∘ K = id := hq.eq_of_comp_eq (H.continuous.comp K.continuous) continuous_id
      (by rw [← comp_assoc, hH, hK, comp_id]) f (by simp [K₀, H₀])
    let φ : E ≃ₜ F :=
      { toFun := H, invFun := K, left_inv := congrFun hKH, right_inv := congrFun hHK,
        continuous_toFun := H.continuous, continuous_invFun := K.continuous }
    exact ⟨φ, H₀, hH⟩

/-- **Uniqueness of a simply connected covering space.** Let $X$ be locally path-connected
and preconnected, meaning that it cannot be written as the union of two disjoint nonempty open
sets. If $p:E\to X$ and $q:F\to X$ are covering maps with simply connected total spaces, there
is a homeomorphism $H:E\to F$ commuting with the projections: $q\circ H=p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=77),
online edition, §1.3, p. 68, the paragraph after Theorem 1.38, for a path-connected base. -/
theorem exists_homeomorph_of_simplyConnectedSpace
    [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace E] [SimplyConnectedSpace F]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    ∃ H : E ≃ₜ F, q ∘ H = p := by
  let a : E := Classical.arbitrary E
  obtain ⟨b, hb⟩ := hq.surjective (p a)
  let e : p ⁻¹' {p a} := ⟨a, rfl⟩
  let f : q ⁻¹' {p a} := ⟨b, hb⟩
  obtain ⟨H, _, h⟩ := (hp.exists_based_homeomorph_iff_range_eq hq e f).2 (by
    trans (⊥ : Subgroup (FundamentalGroup X (p a)))
    · exact MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim ..)
    · exact (MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim ..)).symm)
  exact ⟨H, h⟩

end IsCoveringMap
