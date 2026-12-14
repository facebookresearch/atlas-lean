/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Tactic

/-! # Local logarithms in compact-open circle mapping spaces -/
noncomputable section
open Set Function Filter Topology ContinuousMap
namespace MappingLog
variable (X : Type*) [TopologicalSpace X]

public def period : C(X, ℝ) →+ C(X, UnitAddCircle) where
  toFun u := (⟨((↑) : ℝ → UnitAddCircle), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩ :
    C(ℝ, UnitAddCircle)).comp u
  map_zero' := by ext; rfl
  map_add' u v := by ext x; exact AddCircle.coe_add ..

public theorem period_apply (u : C(X, ℝ)) (x : X) : period X u x = (u x : UnitAddCircle) := by rfl

public theorem continuous_period : Continuous (period X) := ContinuousMap.continuous_postcomp _

private def branch := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.localInverseAt 0
private lemma base_mem : (0 : UnitAddCircle) ∈ branch.source :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.apply_self_mem_localInverseAt_source
private lemma branch_zero : branch 0 = 0 :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.localInverseAt_apply_self
private lemma branch_read {z : UnitAddCircle} (h : z ∈ branch.source) :
    (branch z : UnitAddCircle) = z :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.apply_localInverseAt_of_mem h

private def patch : Set C(X, UnitAddCircle) := {g | MapsTo g univ branch.source}
private lemma patch_zero : (0 : C(X, UnitAddCircle)) ∈ patch X := fun _ _ ↦ base_mem

variable [CompactSpace X] [T2Space X]
omit [T2Space X] in
private lemma patch_open : IsOpen (patch X) :=
  isOpen_setOfPred_mapsTo isCompact_univ branch.open_source

private def localLog : C(patch X, C(X, ℝ)) := by
  let s (g : patch X) : C(X, ℝ) := ⟨fun x ↦ branch (g.val x),
    branch.continuousOn.comp_continuous g.val.continuous (fun x ↦ g.property (mem_univ x))⟩
  refine ⟨s, continuous_of_continuous_uncurry _ ?_⟩
  apply branch.continuousOn.comp_continuous
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  exact fun p ↦ p.1.property (mem_univ p.2)

omit [T2Space X] in
private lemma log_zero : localLog X ⟨0, patch_zero X⟩ = 0 := by ext; exact branch_zero
omit [T2Space X] in
private lemma log_read (g : patch X) : period X (localLog X g) = g.val := by
  ext x; exact branch_read (g.property (mem_univ x))

/-- **Pointwise reduction modulo one is open on compact-source function spaces.**
For a compact Hausdorff source, taking a continuous real function modulo one maps
open sets to open sets in the compact-open space of circle-valued functions.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem period_open : IsOpenMap (period X) := by
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  intro U hU
  let z : patch X := ⟨0, patch_zero X⟩
  have hz : period X ⁻¹' U ∈ 𝓝 (localLog X z) := by
    rw [show localLog X z = 0 from log_zero X]; exact hU
  have h : Subtype.val ⁻¹' U ∈ 𝓝 z := by
    have pre : (localLog X) ⁻¹' ((period X) ⁻¹' U) ∈ 𝓝 z :=
      (localLog X).continuous.continuousAt hz
    filter_upwards [pre] with g hg
    change period X (localLog X g) ∈ U at hg; rwa [log_read] at hg
  have e := (patch_open X).isOpenEmbedding_subtypeVal.map_nhds_eq z
  change U ∈ 𝓝 (z.val); rw [← e]; exact h

public theorem liftable_clopen : IsClopen (period X).range.carrier := by
  have op : IsOpen ((period X).range : Set C(X, UnitAddCircle)) := by
    change IsOpen (range (period X)); simpa only [image_univ] using period_open X _ isOpen_univ
  exact ⟨(period X).range.isClosed_of_isOpen op, op⟩

/-- **Which circle-valued functions have a continuous real logarithm?**
For a compact Hausdorff source, the circle-valued functions obtained by reducing real
functions modulo one are exactly those in the path component of the constant zero map.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem liftable_component : ((period X).range : Set C(X, UnitAddCircle)) =
    pathComponent 0 := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    have j := (PathConnectedSpace.joined (0 : C(X, ℝ)) u).map (continuous_period X)
    change Joined 0 ((period X) u); simpa only [map_zero] using j
  · exact (pathComponent_subset_component _).trans
      ((liftable_clopen X).connectedComponent_subset (period X).range.zero_mem)

end MappingLog
end
