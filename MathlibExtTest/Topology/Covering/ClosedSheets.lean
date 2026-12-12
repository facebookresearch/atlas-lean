/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.ClosedSheets
import Mathlib.SetTheory.Cardinal.Continuum

/-! # Countably many sheets and continuum many sheets on the same Hausdorff base -/

open CoveringClosure Set Filter Cardinal Topology
noncomputable section
namespace ClosedSheetsTest

private abbrev S := Set ℕ
private lemma sizeS : ℵ₁ ≤ #S := by rw [mk_set_nat]; exact aleph_one_le_continuum
private local instance setsTopology : TopologicalSpace S := ⊥
private local instance setsDiscrete : DiscreteTopology S := ⟨rfl⟩
private local instance baseTopology : TopologicalSpace (Option S) :=
  nhdsAdjoint none ((cocardinal S isRegular_aleph_one).map some)

-- The apex is nonisolated. With countably many sheets the projection is closed
-- but not proper; with continuum many sheets even closedness fails.
example : T2Space (Option S) ∧ ¬IsOpen ({none} : Set (Option S)) ∧
    (IsClosedMap (Prod.fst : Option S × ℕ → Option S) ∧
      ¬IsProperMap (Prod.fst : Option S × ℕ → Option S)) ∧
    ¬IsClosedMap (Prod.fst : Option S × S → Option S) := by
  obtain ⟨ht,hn,hp,hc⟩ := sharp_threshold S ℕ isRegular_aleph_one sizeS
  have big := (sharp_threshold S S isRegular_aleph_one sizeS).2.2.2
  refine ⟨ht, hn, ⟨hc.mpr (by rw [mk_nat]; exact aleph0_lt_aleph_one), ?_⟩,
    fun h ↦ (not_lt_of_ge sizeS) (big.mp h)⟩
  intro proper
  have fin := hp.isProperMap_iff_finite_preimage_singleton.mp proper none
  let f : ℕ → (Prod.fst : Option S × ℕ → Option S) ⁻¹' {none} := fun n ↦ ⟨(none, n), rfl⟩
  have := fin.to_subtype
  have all : Finite ℕ := Finite.of_injective f (fun _ _ e ↦ congrArg (fun z ↦ z.val.2) e)
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)) all

-- A proper covering need not have a common finite sheet bound on a noncompact
-- base: above n take exactly n+1 isolated sheets.
private abbrev Tower := Σ n : ℕ, Fin (n + 1)
private def tower : Tower → ℕ := Sigma.fst
private def label (n : ℕ) : Fin (n + 1) ≃ (tower ⁻¹' {n}) where
  toFun i := ⟨⟨n, i⟩, rfl⟩
  invFun z := Fin.cast (congrArg (· + 1) z.property) z.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨k, i⟩, (rfl : k = n)⟩; rfl

example : IsCoveringMap tower ∧ IsProperMap tower ∧ ¬CompactSpace Tower := by
  have hp := IsCoveringMap.of_discreteTopology tower
  refine ⟨hp, hp.isProperMap_iff_finite_preimage_singleton.mpr (fun n ↦
    finite_coe_iff.mp (Finite.of_equiv _ (label n))), ?_⟩
  intro hc; obtain ⟨N, hN⟩ := uniform_bound hp.isLocalHomeomorph.isLocallyInjective
  let e := (label N).toEmbedding.trans (hN N).some
  have h := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fin, Nat.not_succ_le_self] at h

end ClosedSheetsTest
