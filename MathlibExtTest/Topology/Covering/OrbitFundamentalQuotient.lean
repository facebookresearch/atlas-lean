/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.OrbitFundamentalQuotient

open Topology Set MulAction FundamentalGroup

variable {G E : Type*} [Group G] [TopologicalSpace E] [PathConnectedSpace E]
  [MulAction G E] [ContinuousConstSMul G E] (e : E)
  (hU : ∀ y : E, ∃ U : Set E, IsOpen U ∧ y ∈ U ∧
    Pairwise (fun g h : G ↦ Disjoint ((g • ·) '' U) ((h • ·) '' U)))

private abbrev proj : C(E, orbitRel.Quotient G E) :=
  ⟨Quotient.mk _, isQuotientMap_quotient_mk'.continuous⟩

private noncomputable def pathClass (g : G) (c : Path e (g • e)) :
    FundamentalGroup (orbitRel.Quotient G E) (proj (G := G) e) :=
  fromPath (.mk ((c.map (proj (G := G)).continuous).cast rfl
    orbitRel.Quotient.quotient_smul_eq.symm))

include hU in
-- The coset detects the endpoint translation, independent of the chosen path.
example (g h : G) (c : Path e (g • e)) (d : Path e (h • e)) :
    let H := (map (proj (G := G)) e).range
    ∃ _ : H.Normal, QuotientGroup.mk (s := H) (pathClass e g c) =
      QuotientGroup.mk (pathClass e h d) ↔ g = h := by
  obtain ⟨hn, φ, hφ⟩ := exists_orbitProjection_quotientEquiv e hU
  refine ⟨hn, ?_⟩
  unfold pathClass
  rw [← inv_inj, ← hφ g c, ← hφ h d, φ.injective.eq_iff]

include hU in
-- Paths to g • e, h • e and (g*h) • e give the reversed product of cosets, with no
-- commutativity assumption on G.
example (g h : G) (c : Path e (g • e)) (d : Path e (h • e)) (b : Path e ((g * h) • e)) :
    let H := (map (proj (G := G)) e).range
    ∃ _ : H.Normal, QuotientGroup.mk (s := H) (pathClass e (g * h) b) =
      QuotientGroup.mk (s := H) (pathClass e h d) *
        QuotientGroup.mk (s := H) (pathClass e g c) := by
  obtain ⟨hn, φ, hφ⟩ := exists_orbitProjection_quotientEquiv e hU
  refine ⟨hn, ?_⟩
  unfold pathClass
  apply inv_injective
  rw [mul_inv_rev, ← hφ g c, ← hφ h d, ← hφ (g * h) b, map_mul]
