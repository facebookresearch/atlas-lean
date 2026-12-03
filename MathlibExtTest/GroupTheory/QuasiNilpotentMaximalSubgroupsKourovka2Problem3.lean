/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.QuasiNilpotentMaximalSubgroupsKourovka2Problem3
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

open MathlibExt.GroupTheory.QuasiNilpotentMaximalSubgroupsKourovka2Problem3Wanted
open DihedralGroup Subgroup

private abbrev Rot : Subgroup (DihedralGroup 3) := zpowers (r 1)
private abbrev Ref : Subgroup (DihedralGroup 3) := zpowers (sr 0)

-- Prime indices and coprime orders independently verify the maximal-subgroup case.
example : IsCoatom Rot ∧ IsCoatom Ref ∧ BerkovichKravchukCondition Rot Ref := by
  have hRot : Rot.index = 2 := by
    rw [index_eq_card_div, DihedralGroup.nat_card]
    change 2 * 3 / Nat.card (zpowers (r (1 : ZMod 3))) = 2
    rw [Nat.card_zpowers, orderOf_r_one]
  have hRef : Ref.index = 3 := by
    rw [index_eq_card_div, DihedralGroup.nat_card]
    change 2 * 3 / Nat.card (zpowers (sr (0 : ZMod 3))) = 3
    rw [Nat.card_zpowers, orderOf_sr]
  have hInf : Rot ⊓ Ref = ⊥ := by
    refine eq_bot_iff.mpr fun g hg ↦ mem_bot.mpr (orderOf_eq_one_iff.mp ?_)
    have ha := orderOf_dvd_of_mem_zpowers hg.1
    have hb := orderOf_dvd_of_mem_zpowers hg.2
    rw [orderOf_r_one] at ha
    rw [orderOf_sr] at hb
    exact Nat.dvd_one.mp (Nat.dvd_gcd ha hb)
  refine ⟨Rot.isCoatom_of_index_prime (by rw [hRot]; exact Nat.prime_two),
    Ref.isCoatom_of_index_prime (by rw [hRef]; exact Nat.prime_three), .of_inf_normal ?_⟩
  rw [hInf]
  infer_instance

private theorem mem_ref_of_conj_mem_ref (g : DihedralGroup 3)
    (h : g * sr 0 * g⁻¹ ∈ Ref) : g ∈ Ref := by
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_sr] at h
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
  have hir : i = 0 ∨ i = 1 := by
    have hil := Finset.mem_range.mp hi
    omega
  have he : g * sr 0 * g⁻¹ = sr 0 := by
    rcases hir with rfl | rfl
    · have hc : g * sr 0 * g⁻¹ = 1 := by simpa using heq.symm
      have hn : (sr 0 : DihedralGroup 3) = 1 := by
        have := congrArg (fun x ↦ g⁻¹ * x * g) hc
        simpa [← mul_assoc] using this
      cases hn
    · simpa using heq.symm
  cases g with
  | r j =>
    have h' : (0 : ZMod 3) - j + -j = 0 := sr.inj he
    fin_cases j
    · change r (0 : ZMod 3) ∈ Ref
      rw [r_zero]
      exact Ref.one_mem
    · exact ((by decide : (0 : ZMod 3) - 1 + -1 ≠ 0) h').elim
    · exact ((by decide : (0 : ZMod 3) - 2 + -2 ≠ 0) h').elim
  | sr j =>
    have h' : j - (0 - j) = 0 := sr.inj he
    fin_cases j
    · exact mem_zpowers _
    · exact ((by decide : (1 : ZMod 3) - (0 - 1) ≠ 0) h').elim
    · exact ((by decide : (2 : ZMod 3) - (0 - 2) ≠ 0) h').elim

private abbrev C₂ := Multiplicative (ZMod 2)

-- In S₃ × C₂, these subgroups are incomparable and their intersection is self-normalizing
-- in S₃ × {1}. This checks the obstruction without using Mazurov's counterexample proof.
example : ¬ BerkovichKravchukCondition
    ((⊤ : Subgroup (DihedralGroup 3)).prod (⊥ : Subgroup C₂))
    (Ref.prod (⊤ : Subgroup C₂)) := by
  let A := (⊤ : Subgroup (DihedralGroup 3)).prod (⊥ : Subgroup C₂)
  let B := Ref.prod (⊤ : Subgroup C₂)
  have hInf : A ⊓ B = Ref.prod (⊥ : Subgroup C₂) := by
    ext x
    simp [A, B, mem_prod, and_comm]
  change ¬ BerkovichKravchukCondition A B
  apply BerkovichKravchukCondition.not_of_incomparable_of_normalizer_inf_eq
  · intro h
    have hr : ((r (1 : ZMod 3), 1) : DihedralGroup 3 × C₂) ∈ A := ⟨mem_top _, one_mem _⟩
    have hpow := orderOf_dvd_of_mem_zpowers (mem_prod.mp (h hr)).1
    rw [orderOf_r_one, orderOf_sr] at hpow
    omega
  · intro h
    have hx : ((1, Multiplicative.ofAdd (1 : ZMod 2)) : DihedralGroup 3 × C₂) ∈ B :=
      ⟨one_mem _, mem_top _⟩
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (mem_bot.mp (mem_prod.mp (h hx)).2)
  · rw [hInf]
    refine le_antisymm ?_ (le_inf le_normalizer (prod_mono le_top le_rfl))
    intro g hg
    have hRef : ((sr (0 : ZMod 3), 1) : DihedralGroup 3 × C₂) ∈ Ref.prod (⊥ : Subgroup C₂) :=
      ⟨mem_zpowers _, one_mem _⟩
    have hc := (mem_normalizer_iff.mp hg.1 _).mp hRef
    exact ⟨mem_ref_of_conj_mem_ref g.1 (mem_prod.mp hc).1, (mem_prod.mp hg.2).2⟩

example : ¬ quasiNilpotentIffGammaQuasiNilpotent := quasiNilpotentIffGammaQuasiNilpotent_refuted
