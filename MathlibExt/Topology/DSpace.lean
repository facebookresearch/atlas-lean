/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Constructions

/-! # D-spaces

Every open neighborhood assignment on a D-space admits a closed discrete set of
centers whose assigned neighborhoods cover the space.
-/

open Filter Set Topology

namespace TopologicalSpace

/-- A topology has the D property if every open neighborhood assignment admits a closed
discrete set of centers whose assigned neighborhoods cover the whole space. -/
@[expose] public def IsDSpace {X : Type*} (t : TopologicalSpace X) : Prop :=
  let : TopologicalSpace X := t
  ∀ U : X → Set X, (∀ x, IsOpen (U x) ∧ x ∈ U x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ ∀ x, ∃ d ∈ D, x ∈ U d

/-- In the D property, the assigned sets can be arbitrary neighborhoods of their centers. -/
public theorem isDSpace_iff_exists_closed_discrete_kernel {X : Type*} {t : TopologicalSpace X} :
    letI : TopologicalSpace X := t
    t.IsDSpace ↔
      ∀ U : X → Set X, (∀ x, U x ∈ 𝓝 x) →
        ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ ∀ x, ∃ d ∈ D, x ∈ U d := by
  let : TopologicalSpace X := t
  constructor
  · intro h U hU
    classical
    choose V hVU hV hxV using fun x => mem_nhds_iff.mp (hU x)
    obtain ⟨D, hDc, hDd, hcover⟩ := h V (fun x => ⟨hV x, hxV x⟩)
    refine ⟨D, hDc, hDd, fun x => ?_⟩
    obtain ⟨d, hd, hx⟩ := hcover x
    exact ⟨d, hd, hVU d hx⟩
  · intro h U hU
    exact h U (fun x => (hU x).1.mem_nhds (hU x).2)

end TopologicalSpace
