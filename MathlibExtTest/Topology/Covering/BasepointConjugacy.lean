/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.BasepointConjugacy

open Set FundamentalGroup

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x})

-- This fixes the multiplication convention even for noncommuting loops: lift g, then lift h.
example (g h : FundamentalGroup X x) :
    (mapOfEq ⟨p, hp.continuous⟩ (hp.monodromy h.asHom (hp.monodromy g.asHom e)).2).range =
      (mapOfEq ⟨p, hp.continuous⟩ e.2).range.map (MulAut.conj (h * g)).toMonoidHom := by
  let K (z : p ⁻¹' {x}) := (mapOfEq ⟨p, hp.continuous⟩ z.2).range
  change K (hp.monodromy h.asHom (hp.monodromy g.asHom e)) = _
  have endpoint : hp.monodromy (h * g).asHom e = hp.monodromy h.asHom (hp.monodromy g.asHom e) :=
    hp.monodromy_trans_apply g.asHom h.asHom e
  exact (congrArg K endpoint.symm).trans (hp.range_mapOfEq_monodromy e (h * g))

-- A loop preserves the subgroup at the chosen point precisely when it normalizes that subgroup.
example (g : FundamentalGroup X x) :
    (mapOfEq ⟨p, hp.continuous⟩ (hp.monodromy g.asHom e).2).range =
      (mapOfEq ⟨p, hp.continuous⟩ e.2).range ↔
    g ∈ Subgroup.normalizer
      ((mapOfEq ⟨p, hp.continuous⟩ e.2).range : Set (FundamentalGroup X x)) := by
  rw [hp.range_mapOfEq_monodromy, Subgroup.mem_normalizer_iff_map_conj_eq]
  exact Iff.rfl
