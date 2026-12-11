/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.BasedIsomorphism

open Set FundamentalGroup

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  [LocallyPathConnectedSpace X] {p : E → X} {q : F → X}

-- In the presence of equal image subgroups, even the based isomorphism is unique.
example [PathConnectedSpace E] [PathConnectedSpace F] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} (e : p ⁻¹' {x}) (f : q ⁻¹' {x})
    (h : (mapOfEq ⟨p, hp.continuous⟩ e.2).range = (mapOfEq ⟨q, hq.continuous⟩ f.2).range) :
    ∃! H : E ≃ₜ F, H e = f ∧ q ∘ H = p := by
  obtain ⟨H, H₀, hH⟩ := (hp.exists_based_homeomorph_iff_range_eq hq e f).2 h
  refine ⟨H, ⟨H₀, hH⟩, fun K ⟨K₀, hK⟩ ↦ ?_⟩
  exact Homeomorph.ext (congrFun (hq.eq_of_comp_eq K.continuous H.continuous
    (hK.trans hH.symm) e (K₀.trans H₀.symm)))

-- An unbased isomorphism of simply connected covers carries any fibre bijectively to the
-- corresponding fibre; this tests the commuting equation, not just the ambient homeomorphism.
example [PathConnectedSpace X] [SimplyConnectedSpace E] [SimplyConnectedSpace F]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (x : X) :
    Nonempty ((p ⁻¹' {x}) ≃ (q ⁻¹' {x})) := by
  obtain ⟨H, hH⟩ := hp.exists_homeomorph_of_simplyConnectedSpace hq
  exact ⟨H.toEquiv.subtypeEquiv (fun e ↦ by change p e = x ↔ q (H e) = x; rw [← hH]; rfl)⟩
