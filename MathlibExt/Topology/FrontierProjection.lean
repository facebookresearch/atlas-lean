/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Hausdorff

/-!
# Projecting a frontier in a product

Consider a subset of `X × T`, where `T` is preconnected. If each fiber meeting the frontier
also meets the interior of the set and the interior of its complement, the projection of the
frontier to `X` is open. This isolates a topological step in the projection argument for
Penrose's singularity theorem: in flow coordinates, timelike displacement to the future and
to the past provides the two interior points. No differentiability of the frontier is used.

Reference: E. Witten, *Light Rays, Singularities, and All That*, §§3.2, 5.6,
<https://arxiv.org/abs/1901.03928v6>.
-/

public section

open Set

/-- A frontier projects onto an open set if each fiber through it contains interior points
on both sides. The two points may depend on the fiber; no continuous selection is needed. -/
theorem isOpen_image_fst_frontier_of_fiberwise_crossing {X T : Type*}
    [TopologicalSpace X] [TopologicalSpace T] [PreconnectedSpace T] {s : Set (X × T)}
    (h : ∀ p ∈ frontier s, (∃ t, (p.1, t) ∈ interior s) ∧ (∃ t, (p.1, t) ∈ interior sᶜ)) :
    IsOpen (Prod.fst '' frontier s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ := h p hp
  let U := (fun x : X ↦ (x, t₁)) ⁻¹' interior s ∩ (fun x : X ↦ (x, t₂)) ⁻¹' interior sᶜ
  refine ⟨U, ?_, (isOpen_interior.preimage (continuous_id.prodMk continuous_const)).inter
    (isOpen_interior.preimage (continuous_id.prodMk continuous_const)), h₁, h₂⟩
  intro y hy
  let f : T → X × T := fun t ↦ (y, t)
  have hin : (y, t₁) ∈ s := interior_subset hy.1
  have hout : (y, t₂) ∉ s := interior_subset hy.2
  have hne : (f ⁻¹' s).Nonempty := ⟨t₁, hin⟩
  have hnu : f ⁻¹' s ≠ univ := fun he ↦
    hout (show t₂ ∈ f ⁻¹' s from he.symm ▸ mem_univ t₂)
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨hne, hnu⟩
  have hf : Continuous f := continuous_const.prodMk continuous_id
  exact ⟨(y, t), hf.frontier_preimage_subset s ht, rfl⟩

/-- In a product over a preconnected noncompact Hausdorff base, a nonempty frontier cannot
be compact if each fiber through it meets the interiors of both sides. -/
theorem not_isCompact_frontier_of_fiberwise_crossing {X T : Type*}
    [TopologicalSpace X] [T2Space X] [PreconnectedSpace X] [NoncompactSpace X]
    [TopologicalSpace T] [PreconnectedSpace T] {s : Set (X × T)}
    (hne : (frontier s).Nonempty)
    (h : ∀ p ∈ frontier s, (∃ t, (p.1, t) ∈ interior s) ∧ (∃ t, (p.1, t) ∈ interior sᶜ)) :
    ¬ IsCompact (frontier s) := by
  intro hc
  have hproj := hc.image continuous_fst
  have hcl : IsClopen (Prod.fst '' frontier s) :=
    ⟨hproj.isClosed, isOpen_image_fst_frontier_of_fiberwise_crossing h⟩
  exact noncompact_univ X (hcl.eq_univ (hne.image Prod.fst) ▸ hproj)
