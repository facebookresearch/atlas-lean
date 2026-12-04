/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A large subspace avoiding a finite family of subspaces

Let `U` be a subspace of a finite-dimensional real vector space and `W` a finite family of subspaces
with `dim (U ⊓ w) ≤ ℓ'` for every `w ∈ W`, where `ℓ' ≤ dim U`. Then `U` contains a subspace `U'` of
dimension `dim U - ℓ'` meeting every `w ∈ W` only in `0`.

## Main declarations

* `Submodule.exists_le_finrank_eq_disjoint_of_finrank_inf_le`
-/

@[expose] public section

open Submodule Module

namespace Submodule

/-- In a finite-dimensional real space, if `dim (U ⊓ w) ≤ ℓ' ≤ dim U` for each subspace `w` in
a finite family `W`, then some `U' ≤ U` of dimension `dim U - ℓ'` is disjoint from every `w ∈ W`. -/
theorem exists_le_finrank_eq_disjoint_of_finrank_inf_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (U : Submodule ℝ V) (W : Finset (Submodule ℝ V)) (ℓ' : ℕ)
    (hℓ' : ℓ' ≤ finrank ℝ ↥U)
    (hW : ∀ w ∈ W, finrank ℝ ↥(U ⊓ w) ≤ ℓ') :
    ∃ U' : Submodule ℝ V, U' ≤ U ∧ finrank ℝ ↥U' = finrank ℝ ↥U - ℓ' ∧
      ∀ w ∈ W, Disjoint U' w := by
  suffices h : ∀ k ≤ finrank ℝ ↥U - ℓ',
      ∃ S : Submodule ℝ V, S ≤ U ∧ finrank ℝ ↥S = k ∧ ∀ w ∈ W, Disjoint S w by
    exact h _ le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨⊥, bot_le, finrank_bot ℝ V, fun _ _ => disjoint_bot_left⟩
  | succ n ih =>
    obtain ⟨S, hSU, hSrk, hSd⟩ := ih (Nat.le_of_succ_le hk)
    have hSltU : S < U := lt_of_le_of_finrank_lt_finrank hSU (by omega)
    have hsup_lt : ∀ w ∈ W, S ⊔ (U ⊓ w) < U := by
      intro w hw
      apply lt_of_le_of_finrank_lt_finrank (sup_le hSU inf_le_left)
      have h1 := finrank_add_le_finrank_add_finrank S (U ⊓ w)
      have h2 := hW w hw
      omega
    have ⟨⟨v, hv_U⟩, hvp⟩ : ∃ x : ↥U, ∀ (i : Option {w // w ∈ W}),
        x ∉ (match i with
          | none => S.comap U.subtype
          | some ⟨w, _⟩ => (S ⊔ (U ⊓ w)).comap U.subtype) := by
      apply Submodule.exists_forall_notMem_of_forall_ne_top
      intro i
      match i with
      | none =>
        intro htop
        rw [comap_subtype_eq_top] at htop
        exact absurd (le_antisymm hSU htop) (ne_of_lt hSltU)
      | some ⟨w, hw⟩ =>
        intro htop
        rw [comap_subtype_eq_top] at htop
        exact absurd (le_antisymm (sup_le hSU inf_le_left) htop) (ne_of_lt (hsup_lt w hw))
    have hv_nS : v ∉ (S : Set V) := by
      have := hvp none; simp only [mem_comap] at this; exact this
    have hv_nsup : ∀ w ∈ W, v ∉ (S ⊔ (U ⊓ w) : Submodule ℝ V) := by
      intro w hw
      have := hvp (some ⟨w, hw⟩); simp only [mem_comap] at this; exact this
    have hv0 : v ≠ 0 := fun h => hv_nS (h ▸ S.zero_mem)
    refine ⟨S ⊔ span ℝ {v}, sup_le hSU (span_le.mpr (Set.singleton_subset_iff.mpr hv_U)),
      ?_, fun w hw => ?_⟩
    · have hd : Disjoint S (span ℝ {v}) := by
        rw [disjoint_iff, eq_bot_iff]
        intro x hx
        rw [mem_inf] at hx
        obtain ⟨hxS, hxv⟩ := hx
        rw [mem_span_singleton] at hxv
        obtain ⟨c, hc⟩ := hxv
        by_cases hc0 : c = 0
        · simp only [hc0, zero_smul] at hc; exact hc ▸ zero_mem ⊥
        · exfalso; apply hv_nS
          have hveq : v = c⁻¹ • x := by
            rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          exact hveq ▸ S.smul_mem _ hxS
      have h := finrank_sup_add_finrank_inf_eq S (span ℝ {v})
      rw [hd.eq_bot, finrank_bot, hSrk, finrank_span_singleton hv0] at h
      linarith
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [mem_inf] at hx
      obtain ⟨hx_sup, hx_w⟩ := hx
      rw [mem_sup] at hx_sup
      obtain ⟨s, hs, t, ht, hst⟩ := hx_sup
      rw [mem_span_singleton] at ht
      obtain ⟨c, rfl⟩ := ht
      have hx_U : x ∈ U := (sup_le hSU (span_le.mpr (Set.singleton_subset_iff.mpr hv_U)))
        (mem_sup.mpr ⟨s, hs, c • v, mem_span_singleton.mpr ⟨c, rfl⟩, hst⟩)
      have hcv : c • v ∈ (S ⊔ (U ⊓ w) : Submodule ℝ V) := by
        have hxmem : x ∈ (S ⊔ (U ⊓ w) : Submodule ℝ V) :=
          mem_sup_right (mem_inf.mpr ⟨hx_U, hx_w⟩)
        have hsmem : s ∈ (S ⊔ (U ⊓ w) : Submodule ℝ V) := mem_sup_left hs
        have hsub : x - s ∈ (S ⊔ (U ⊓ w) : Submodule ℝ V) := sub_mem hxmem hsmem
        rwa [show x - s = c • v from by rw [← hst, add_sub_cancel_left]] at hsub
      by_cases hc0 : c = 0
      · simp only [hc0, zero_smul, add_zero] at hst
        have hxS : x ∈ S := by rw [← hst]; exact hs
        have hxinf : x ∈ S ⊓ w := mem_inf.mpr ⟨hxS, hx_w⟩
        rwa [disjoint_iff.mp (hSd w hw)] at hxinf
      · exact absurd (show v ∈ (S ⊔ (U ⊓ w) : Submodule ℝ V) from by
          have : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          exact this ▸ (S ⊔ (U ⊓ w)).smul_mem _ hcv) (hv_nsup w hw)

end Submodule
