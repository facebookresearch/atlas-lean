/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.SplitLimit
import Mathlib.Order.Filter.AtTopBot.ModEq

/-! # The split limit, its quotient, and the assumptions on the slice and the limit fiber -/

open Set Filter Topology OnePoint SplitLimit
namespace SplitLimitTest

-- The example is not compact: the compact-Hausdorff theorem for the native component
-- quotient would otherwise separate the two limits. All but finitely many finite slices
-- lie entirely on the same side of any clopen partition as the retained endpoints.
example : let B : Set unitInterval := {0, 1}
    ¬ CompactSpace (space B) ∧ ∀ U : Set (space B), IsClopen U →
      ∀ᶠ n in atTop, ∀ y : unitInterval, slice B n y ∈ U ↔ rim B ⟨0, Or.inl rfl⟩ ∈ U := by
  intro B
  let b : B := ⟨0, Or.inl rfl⟩
  have := endpoint_example.1
  refine ⟨fun _ => endpoint_example.2.2.2.2.2 inferInstance, ?_⟩
  intro U hU; obtain ⟨V, hv, rfl⟩ := (clopen_iff ⟨0, Or.inl rfl⟩ U).mp hU
  have ht : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) :=
    (continuous_iff_from_nat id).mp continuous_id
  by_cases h : ∞ ∈ V
  · filter_upwards [ht (hv.isOpen.mem_nhds h)] with n hn
    intro y; simpa [h] using hn
  · filter_upwards [ht (hv.isClosed.isOpen_compl.mem_nhds h)] with n hn
    intro y; simpa [h] using hn

-- If the slices are disconnected, a clopen set can distinguish points at the SAME finite
-- height. It cannot be pulled back from height, even when the full limit fiber is retained.
example : let B : Set Bool := univ
    ∃ U : Set (space B), IsClopen U ∧ ∀ V : Set (OnePoint ℕ), U ≠ (height B) ⁻¹' V := by
  intro B
  let U := (fun z : space B => z.val.2) ⁻¹' {true}
  have closedOpen : IsClopen ({true} : Set Bool) := ⟨isClosed_singleton, isOpen_discrete _⟩
  refine ⟨U, closedOpen.preimage (continuous_snd.comp continuous_subtype_val), ?_⟩
  intro V eq
  have yes : slice B 0 true ∈ U := by simp [U]
  have no : slice B 0 false ∉ U := by simp [U]
  rw [eq] at yes no; apply no; simpa using yes

-- With no retained limit point, arbitrary unions of finite slices are clopen, not only
-- those whose traces are finite or cofinite. Use the even slices as a witness.
example : let B : Set Unit := ∅
    ∃ U : Set (space B), IsClopen U ∧
      ¬ ∃ V : Set (OnePoint ℕ), IsClopen V ∧ U = (height B) ⁻¹' V := by
  intro B
  let V := ((↑) : ℕ → OnePoint ℕ) '' {n | Even n}
  let W := ((↑) : ℕ → OnePoint ℕ) '' {n | ¬ Even n}
  let U := (height B) ⁻¹' V
  have union : Uᶜ = (height B) ⁻¹' W := by
    ext ⟨⟨t, y⟩, hy⟩; cases t using OnePoint.rec with
    | infty => exact (hy rfl).elim
    | coe n => simp [U, V, W]
  refine ⟨U, ⟨isOpen_compl_iff.mp (union ▸ (OnePoint.isOpenMap_coe _ (isOpen_discrete _)).preimage
    (height B).continuous), (OnePoint.isOpenMap_coe _ (isOpen_discrete _)).preimage
    (height B).continuous⟩, ?_⟩
  rintro ⟨S, hS, eq⟩
  have trace (n : ℕ) : (n : OnePoint ℕ) ∈ S ↔ Even n := by
    have e := Set.ext_iff.mp eq (slice B n ())
    simpa [U, V] using e.symm
  have ht : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) :=
    (continuous_iff_from_nat id).mp continuous_id
  by_cases hin : ∞ ∈ S
  · obtain ⟨n, odd, hn⟩ := (Nat.frequently_odd.and_eventually (ht (hS.isOpen.mem_nhds hin))).exists
    exact (Nat.not_even_iff_odd.mpr odd) ((trace n).mp hn)
  · have out : ∀ᶠ n : ℕ in atTop, (n : OnePoint ℕ) ∉ S := ht (hS.compl.isOpen.mem_nhds hin)
    obtain ⟨n, ev, hn⟩ := (Nat.frequently_even.and_eventually out).exists
    exact hn ((trace n).mpr ev)

end SplitLimitTest
