/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Zorn

/-!
# Finite bases of upward-closed sets in a well-quasi-order

In a preorder whose order is a well-quasi-order, every upward-closed set is
the upward closure of a finite subset. The basis is a maximal antichain of
minimal representatives, because in a preorder the minimal elements themselves
need not form an antichain.

## Main results

* `upward_closed_finite_basis`: every upward-closed set in a well-quasi-order
  has a finite basis.
-/

@[expose] public section

set_option autoImplicit false

/-- Every upward-closed set in a well-quasi-order has a finite basis: a finite
`B ⊆ U` such that `y ∈ U` exactly when some `b ∈ B` has `b ≤ y`. The empty
set is allowed, with basis `∅`. -/
theorem upward_closed_finite_basis {S : Type*} [Preorder S]
    (hwqo : WellQuasiOrdered ((· ≤ ·) : S → S → Prop)) {U : Set S}
    (hU : IsUpperSet U) :
    ∃ B : Set S, B.Finite ∧ B ⊆ U ∧ ∀ y, (y ∈ U ↔ ∃ b ∈ B, b ≤ y) := by
  let : WellQuasiOrderedLE S := ⟨hwqo⟩
  have hmin : ∀ y ∈ U, ∃ m, Minimal (· ∈ U) m ∧ m ≤ y := by
    intro y hy
    obtain ⟨m, hmy, hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hy
    exact ⟨m, hm, hmy⟩
  have hchain : ∀ c ⊆ {D : Set S | (∀ x ∈ D, Minimal (· ∈ U) x) ∧
      IsAntichain (· ≤ ·) D}, IsChain (· ⊆ ·) c →
      ∃ ub ∈ {D : Set S | (∀ x ∈ D, Minimal (· ∈ U) x) ∧ IsAntichain (· ≤ ·) D},
        ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      obtain ⟨hsmin, -⟩ := hcS hs
      exact hsmin x hxs
    · intro a ha b hb hne
      obtain ⟨s₁, hs₁, ha₁⟩ := Set.mem_sUnion.mp ha
      obtain ⟨s₂, hs₂, hb₂⟩ := Set.mem_sUnion.mp hb
      obtain ⟨-, hsanti₁⟩ := hcS hs₁
      obtain ⟨-, hsanti₂⟩ := hcS hs₂
      rcases eq_or_ne s₁ s₂ with rfl | hne12
      · exact hsanti₂ ha₁ hb₂ hne
      · rcases hchain hs₁ hs₂ hne12 with h | h
        · exact hsanti₂ (h ha₁) hb₂ hne
        · exact hsanti₁ ha₁ (h hb₂) hne
  obtain ⟨B, hBmax⟩ := zorn_subset _ hchain
  obtain ⟨hBmin, hBanti⟩ := hBmax.prop
  have hBfin : B.Finite := hBanti.finite_of_wellQuasiOrdered hwqo
  have hBU : B ⊆ U := fun b hb => (hBmin b hb).prop
  have hcov : ∀ y ∈ U, ∃ b ∈ B, b ≤ y := by
    intro y hy
    obtain ⟨m, hm, hmy⟩ := hmin y hy
    by_contra hnone
    have hnone' : ∀ b ∈ B, ¬ b ≤ y := fun b hb hle => hnone ⟨b, hb, hle⟩
    have hmB : m ∉ B := fun h => hnone ⟨m, h, hmy⟩
    have hins : insert m B ∈
        {D : Set S | (∀ x ∈ D, Minimal (· ∈ U) x) ∧ IsAntichain (· ≤ ·) D} := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Set.mem_insert_iff] at hx
        rcases hx with rfl | hxB
        · exact hm
        · exact hBmin x hxB
      · intro a ha b hb hne
        rw [Set.mem_insert_iff] at ha hb
        rcases ha with rfl | haB <;> rcases hb with rfl | hbB
        · exact absurd rfl hne
        · exact fun hmb =>
            hnone ⟨b, hbB, ((hBmin b hbB).le_of_le hm.prop hmb).trans hmy⟩
        · exact fun ham => hnone ⟨a, haB, ham.trans hmy⟩
        · exact hBanti haB hbB hne
    have hsub : insert m B ⊆ B := hBmax.le_of_ge hins (Set.subset_insert m B)
    exact hmB (hsub (Set.mem_insert m B))
  refine ⟨B, hBfin, hBU, fun y => ⟨?_, ?_⟩⟩
  · exact fun hy => hcov y hy
  · rintro ⟨b, hbB, hble⟩
    exact hU hble (hBU hbB)
