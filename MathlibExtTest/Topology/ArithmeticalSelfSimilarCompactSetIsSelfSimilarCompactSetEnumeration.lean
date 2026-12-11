/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsSelfSimilarCompactSetEnumeration

/-!
# Consequences of the self-similar compact set enumeration

For positive module, the enumeration supplies distinct positive points at indices zero,
`ω`, and `ω ^ 2`, includes zero, bounds the set by its maximum, and proves the set infinite.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 1.
-/

namespace MathlibExtTest.Topology
namespace ArithmeticalSelfSimilarCompactSetIsSelfSimilarCompactSetEnumeration

open MetaMathlibExt Ordinal Set

example {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hμ : 0 < μ)
    (hK : IsSelfSimilarCompactSet K μ ρ) :
    ∃ x y z : ℝ, x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ 0 < x ∧ 0 < z ∧
      z < y ∧ y < x ∧ 0 ∈ K ∧ K ⊆ Icc 0 x := by
  obtain ⟨f, hf, hfK, htop, hpos, hbound⟩ := isSelfSimilarCompactSet_enumeration hμ hK
  have h12 : (1 : Ordinal.{0}) < 2 := by exact_mod_cast (by decide : (1 : ℕ) < 2)
  have hωsq : ω < (ω ^ (2 : Ordinal.{0})) := by
    simpa only [opow_one] using
      (opow_lt_opow_iff_right one_lt_omega0).mpr h12
  have hsqtop : (ω ^ (2 : Ordinal.{0})) < ω ^ ω :=
    (opow_lt_opow_iff_right one_lt_omega0).mpr (ofNat_lt_omega0 2)
  have hωtop : ω < (ω ^ ω : Ordinal.{0}) := hωsq.trans hsqtop
  have hmem {a : Ordinal.{0}} (ha : a ≤ ω ^ ω) : f a ∈ K :=
    hfK ▸ mem_image_of_mem f (mem_Iic.mpr ha)
  refine ⟨f 0, f ω, f (ω ^ (2 : Ordinal)), hmem zero_le, hmem hωtop.le,
    hmem hsqtop.le, hpos, ?_, ?_, ?_, ?_, hbound⟩
  · rw [← htop]
    exact hf (mem_Iic.mpr hsqtop.le) (mem_Iic.mpr le_rfl) hsqtop
  · exact hf (mem_Iic.mpr hωtop.le) (mem_Iic.mpr hsqtop.le) hωsq
  · exact hf (mem_Iic.mpr zero_le) (mem_Iic.mpr hωtop.le) omega0_pos
  · rw [← htop]
    exact hmem le_rfl

example {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hμ : 0 < μ)
    (hK : IsSelfSimilarCompactSet K μ ρ) : K.Infinite := by
  obtain ⟨f, hf, hfK, -, -, -⟩ := isSelfSimilarCompactSet_enumeration hμ hK
  have hω : ω ≤ (ω ^ ω : Ordinal.{0}) := by
    simpa only [opow_one] using opow_le_opow_right omega0_pos one_lt_omega0.le
  have hmem (n : ℕ) : (n : Ordinal.{0}) ∈ Iic (ω ^ ω) :=
    mem_Iic.mpr ((natCast_lt_omega0 n).le.trans hω)
  have hinj : Function.Injective (fun n : ℕ => f (n : Ordinal)) := by
    intro m n hmn
    exact Nat.cast_inj.mp (hf.injOn (hmem m) (hmem n) hmn)
  exact infinite_of_injective_forall_mem hinj fun n =>
    hfK ▸ mem_image_of_mem f (hmem n)

end ArithmeticalSelfSimilarCompactSetIsSelfSimilarCompactSetEnumeration
end MathlibExtTest.Topology
