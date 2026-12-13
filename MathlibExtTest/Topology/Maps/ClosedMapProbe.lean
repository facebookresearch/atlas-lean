/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Topology.Maps.ClosedMapProbe
import Mathlib.Topology.Maps.Proper.UniversallyClosed
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

open Set Filter Topology Cardinal Ordinal
open scoped OnePoint

namespace ClosedMapProbeTest

-- Closedness of the map by itself does not suffice: the constant map on discrete ℕ is closed.
example : ¬ IsClosedMap (Prod.snd : ℕ × OnePoint ℕ → OnePoint ℕ) := by
  intro h
  have hc := ((ClosedMapProbe.projection_iff _).mp h).isCountablyCompact_univ
  exact not_bddAbove_univ hc.isCompact.bddAbove

-- An injective map with finite fibers fails the probe when the map itself is not closed.
example : (∀ z : OnePoint ℕ, IsCompact (((↑) : ℕ → OnePoint ℕ) ⁻¹' {z})) ∧
    ¬ IsClosedMap (Prod.map ((↑) : ℕ → OnePoint ℕ) (id : OnePoint ℕ → OnePoint ℕ)) := by
  constructor
  · intro z
    exact ((subsingleton_singleton (a := z)).preimage OnePoint.coe_injective).finite.isCompact
  · intro h
    have hc := (ClosedMapProbe.onePoint_nat_iff.mp h).1 _ isClosed_univ
    rw [image_univ] at hc
    have hin := (hc.closure_eq ▸ OnePoint.denseRange_coe (X := ℕ) ∞ :
      ∞ ∈ range ((↑) : ℕ → OnePoint ℕ))
    obtain ⟨n, hn⟩ := hin
    exact OnePoint.coe_ne_infty _ hn

-- Every sequence of countable ordinals is confined to a compact interval of countable ordinals.
private lemma ordinal_compactness : CountablyCompactSpace (Iio (ω₁ : Ordinal.{0})) := by
  constructor
  apply IsCountablyCompact.of_seq_clusterPt
  intro u _
  let s := ⨆ n, (u n).val
  have hs : s < ω₁ := Ordinal.iSup_lt_omega_one fun n ↦ (u n).property
  have hb : ∀ n, (u n).val ≤ s := fun n ↦ le_ciSup Ordinal.bddAbove_of_small n
  obtain ⟨x, hx, hcx⟩ := (isCompact_Icc (α := Ordinal.{0}) (a := 0) (b := s))
    |>.exists_mapClusterPt_of_frequently (l := atTop) (f := fun n ↦ (u n).val)
      (Eventually.of_forall (fun n ↦ show (u n).val ∈ Icc 0 s from ⟨zero_le, hb n⟩)).frequently
  let a : Iio (ω₁ : Ordinal.{0}) := ⟨x, hx.2.trans_lt hs⟩
  exact ⟨a, mem_univ _, IsInducing.subtypeVal.mapClusterPt_iff.mp hcx⟩

private lemma ordinal_noncompact : ¬ CompactSpace (Iio (ω₁ : Ordinal.{0})) := by
  intro h
  have hk := isCompact_iff_compactSpace.mpr h
  have h0 : (0 : Ordinal.{0}) ∈ Iio ω₁ := (Cardinal.isSuccLimit_omega 1).bot_lt
  obtain ⟨x, hx, hmax⟩ := hk.exists_isGreatest ⟨0, h0⟩
  exact (not_le.mpr (lt_add_one x)) (hmax ((Cardinal.isSuccLimit_omega 1).add_one_lt hx))

-- The fixed probe passes here even though an unrestricted product probe fails.
example : IsClosedMap (Prod.snd : Iio (ω₁ : Ordinal.{0}) × OnePoint ℕ → OnePoint ℕ) ∧
    ¬ IsProperMap (fun _ : Iio (ω₁ : Ordinal.{0}) ↦ ()) :=
  ⟨(ClosedMapProbe.projection_iff _).mpr ordinal_compactness,
    fun h ↦ ordinal_noncompact ((isProperMap_const_iff ()).mp h)⟩

example : ¬ IsClosedMap (Prod.map (fun _ : Iio (ω₁ : Ordinal.{0}) ↦ ())
    (id : Ultrafilter (Iio (ω₁ : Ordinal.{0})) → _)) := by
  intro h
  exact ordinal_noncompact ((isProperMap_const_iff ()).mp
    (isProperMap_iff_isClosedMap_ultrafilter.mpr ⟨continuous_const, h⟩))

end ClosedMapProbeTest
