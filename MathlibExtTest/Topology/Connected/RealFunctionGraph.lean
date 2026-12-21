/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.RealFunctionGraph
import Counterexamples.TopologistsSineCurve
import Mathlib.Tactic

/-! # Closed disconnected and connected nonclosed graphs of single-valued functions -/

open Set Filter Topology Function Real ClosedRealGraph
namespace ClosedRealGraphTest

-- The totalized reciprocal has closed graph: the hyperbola together with the origin.
-- The compact-range test is local: it passes at 1 and fails at 0 for the same function.
example : let f := fun x : ℝ => x⁻¹
    IsClosed f.graph ∧ ¬ IsConnected f.graph ∧
      (∃ K : Set ℝ, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 1) ∧
      ¬ ∃ K : Set ℝ, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 0 := by
  intro f
  have eq : f.graph = {(0, 0)} ∪ {p : ℝ × ℝ | p.1 * p.2 = 1} := by
    ext ⟨x, y⟩; change x⁻¹ = y ↔ (x, y) = (0, 0) ∨ x * y = 1
    by_cases hx : x = 0
    · subst x; simp [eq_comm]
    · simp only [Prod.mk.injEq, hx, false_and, false_or]
      constructor
      · rintro rfl; exact mul_inv_cancel₀ hx
      · intro h; field_simp [hx]; linarith
  have closed : IsClosed f.graph := eq ▸ isClosed_singleton.union
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
  have bad : ¬ ContinuousAt f 0 := fun hc =>
    not_tendsto_atTop_of_tendsto_nhds (hc.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_inv_nhdsGT_zero
  have cc : IsConnected f.graph ↔ Continuous f := (four_iff closed).out 3 1
  exact ⟨closed, fun h => bad (cc.mp h).continuousAt,
    (continuousAt_iff_compact_range closed 1).mp (continuousAt_inv₀ one_ne_zero),
    fun h => bad ((continuousAt_iff_compact_range closed 0).mpr h)⟩

-- A bounded discontinuous function with a connected, nonclosed graph. Only the origin,
-- not the whole limiting vertical segment of the closed topologist's sine curve, belongs
-- to this graph above zero. The negative half-line supplies the rest of the real domain.
open TopologistsSineCurve in
example : let f := fun x : ℝ => if 0 < x then sin x⁻¹ else 0
    (∀ x, |f x| ≤ 1) ∧ IsConnected f.graph ∧ ¬ IsClosed f.graph ∧ ¬ ContinuousAt f 0 := by
  intro f
  let L := (fun x : ℝ => (x, (0 : ℝ))) '' Iic 0
  have hL : IsConnected L :=
    isConnected_Iic.image _ (continuous_id.prodMk continuous_const).continuousOn
  have hS : IsConnected S := isConnected_Ioi.image _ <| continuousOn_id.prodMk <|
    continuous_sin.comp_continuousOn fun x hx =>
      (continuousAt_inv₀ (ne_of_gt hx)).continuousWithinAt
  have hs0 : (0, 0) ∈ closure S := closure_S.symm ▸ zero_mem_T
  have hi := hS.subset_closure (subset_insert (0, 0) S) (insert_subset hs0 subset_closure)
  have eq : f.graph = L ∪ insert (0, 0) S := by
    ext ⟨x, y⟩; change f x = y ↔ _
    simp only [L, S, mem_union, mem_insert_iff, mem_image, mem_Iic, mem_Ioi, Prod.mk.injEq]
    dsimp [f]; split_ifs with hx
    · constructor
      · intro h; exact Or.inr (Or.inr ⟨x, hx, rfl, h⟩)
      · rintro (⟨t, ht, rfl, _⟩ | ⟨h, _⟩ | ⟨t, _, rfl, h⟩)
        · linarith
        · linarith
        · exact h
    · constructor
      · intro h; exact Or.inl ⟨x, le_of_not_gt hx, rfl, h⟩
      · rintro (⟨_, _, rfl, h⟩ | ⟨_, h⟩ | ⟨t, ht, rfl, _⟩)
        · exact h
        · exact h.symm
        · exact (hx ht).elim
  have bad : ¬ ContinuousAt f 0 := by
    intro hc; have lim := hc.tendsto.comp (xSeq_tendsto 1)
    have eq1 (n : ℕ) : (f ∘ xSeq 1) n = 1 := by
      simp [f, xSeq_pos, sin_inv_xSeq (y := 1) (by norm_num)]
    have h := tendsto_nhds_unique_of_forall lim (tendsto_const_nhds (x := (1 : ℝ))) eq1
    norm_num [f] at h
  have conn : IsConnected f.graph := eq ▸ hL.union
    ⟨(0, 0), ⟨0, le_rfl, rfl⟩, mem_insert _ _⟩ hi
  have nc : ¬ IsClosed f.graph := by
    intro h; have sub : S ⊆ f.graph := eq ▸ (subset_insert _ _).trans subset_union_right
    have pt : (0, 1) ∈ closure S := closure_S.symm ▸ (Or.inr ⟨1, by norm_num, rfl⟩ : (0, 1) ∈ T)
    have impossible := closure_minimal sub h pt
    change f 0 = 1 at impossible; norm_num [f] at impossible
  exact ⟨fun x => by dsimp [f]; split <;> simp [abs_sin_le_one], conn, nc, bad⟩

end ClosedRealGraphTest
