/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ZassenhausButterfly
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Tests for the Zassenhaus butterfly lemma -/

open Subgroup QuotientGroup DihedralGroup

namespace ButterflyTest

private abbrev S := DihedralGroup 3
private abbrev Z := Multiplicative ℤ

-- A reflection subgroup of the symmetries of a triangle.
private def reflection : Subgroup S where
  carrier := {x | x = 1 ∨ x = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro x (rfl | rfl) <;> simp

private abbrev A := reflection.prod (⊤ : Subgroup Z)
private abbrev A' := reflection.prod (⊥ : Subgroup Z)
private abbrev B := (⊥ : Subgroup S).prod (⊤ : Subgroup Z)

private theorem ha : A' ≤ A := prod_mono le_rfl bot_le
private instance : (A'.subgroupOf A).Normal := by
  have : (reflection.subgroupOf reflection).Normal := by simp
  exact Subgroup.prod_subgroupOf_prod_normal

-- Relative normality cannot be replaced by ambient normality.
example : ¬ A'.Normal := by
  intro h
  have hh := h.conj_mem ((sr 0, 1) : S × Z) (show _ ∈ A' from ⟨Or.inr rfl, rfl⟩)
    ((r 1, 1) : S × Z)
  have bad := hh.1
  change r 1 * sr 0 * (r 1 : S)⁻¹ = 1 ∨ r 1 * sr 0 * (r 1 : S)⁻¹ = sr 0 at bad
  revert bad
  decide

-- With `B' = ⊥`, the wings are different: the reflection lies only in the left wing.
-- The common integer generator survives in both quotients and is carried to itself.
private abbrev C := A ⊓ B
private abbrev L := A' ⊔ C
private abbrev R := (⊥ : Subgroup (S × Z)) ⊔ C
private abbrev L₀ := (A' ⊔ (A ⊓ ⊥)).subgroupOf L
private abbrev R₀ := ((⊥ : Subgroup (S × Z)) ⊔ (A' ⊓ B)).subgroupOf R
private def generator : C := ⟨(1, Multiplicative.ofAdd 1), ⟨⟨reflection.one_mem, trivial⟩,
  ⟨rfl, trivial⟩⟩⟩

example : L ≠ R := by
  intro h
  have hL : (sr 0, 1) ∈ L := (le_sup_left : A' ≤ L) ⟨Or.inr rfl, rfl⟩
  rw [h] at hL
  have hB : (sr 0, 1) ∈ B := (sup_le bot_le (inf_le_right : C ≤ B)) hL
  exact (by decide : (sr 0 : S) ≠ r 0) hB.1

example : ∃ hl : L₀.Normal, ∃ hr : R₀.Normal, letI := hl; letI := hr
    ∃ e : L ⧸ L₀ ≃* R ⧸ R₀,
      let x : L := inclusion le_sup_right generator
      let y : R := inclusion le_sup_right generator
      e (QuotientGroup.mk x) = QuotientGroup.mk y ∧
        (QuotientGroup.mk x : L ⧸ L₀) ≠ 1 ∧ (QuotientGroup.mk y : R ⧸ R₀) ≠ 1 := by
  obtain ⟨hl, hr, e, he⟩ := zassenhaus_butterfly ha (bot_le : (⊥ : Subgroup (S × Z)) ≤ B)
  have hx : (QuotientGroup.mk (inclusion le_sup_right generator) : L ⧸ L₀) ≠ 1 := by
    intro h
    have hmem := (QuotientGroup.eq_one_iff _).mp h
    change (generator : S × Z) ∈ A' ⊔ (A ⊓ ⊥) at hmem
    rw [inf_bot_eq, sup_bot_eq] at hmem
    exact (by decide : (Multiplicative.ofAdd (1 : ℤ) : Z) ≠ 1) hmem.2
  refine ⟨hl, hr, e, he generator, hx, ?_⟩
  intro hy
  exact hx (e.injective ((he generator).trans (hy.trans e.map_one.symm)))

-- The exported equivalence is data: no normality instances for the wings are input by the caller.
example : zassenhausButterflyEquiv ha (bot_le : (⊥ : Subgroup (S × Z)) ≤ B)
    (QuotientGroup.mk (inclusion le_sup_right generator)) =
      QuotientGroup.mk (inclusion le_sup_right generator) :=
  (zassenhaus_butterfly ha (bot_le : (⊥ : Subgroup (S × Z)) ≤ B)).choose_spec.choose_spec.choose_spec _

end ButterflyTest
