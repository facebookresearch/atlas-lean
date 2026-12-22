/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.TorOrders.Spectrum
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

noncomputable section
open CategoryTheory ModuleCat.TorOrders
open scoped AddSubgroup
namespace TorOrderTests
local notation "T" => Tor (ModuleCat ℤ) 1
local notation "M₁₂" => ModuleCat.of ℤ (ZMod 12)
local notation "M₁₈" => ModuleCat.of ℤ (ZMod 18)

private lemma two_order : addOrderOf (2 : ZMod 12) = 6 :=
  (ZMod.addOrderOf_coe 2 (by decide : 12 ≠ 0)).trans (by decide)
private lemma three_order : addOrderOf (3 : ZMod 18) = 6 :=
  (ZMod.addOrderOf_coe 3 (by decide : 18 ≠ 0)).trans (by decide)
private def a₆ : (ZMod 12)[6] := ⟨2, AddSubgroup.torsionBy.nsmul_iff.mpr (by decide)⟩
private abbrev i₆ := cyclicLeg 6 (3 : ZMod 18) three_order
private def t₆ := witness (A := M₁₂) 6 (by decide) i₆ a₆

example : i₆ 1 = (3 : ZMod 18) := cyclicLeg_one ..
example : ((cyclicEquiv 6 M₁₂ (by decide)) ((cyclicEquiv 6 M₁₂ (by decide)).symm a₆)).val = 2 :=
  congrArg Subtype.val ((cyclicEquiv 6 M₁₂ (by decide)).apply_symm_apply a₆)
example : cyclicBoundary 6 M₁₂ (by decide) ((cyclicEquiv 6 M₁₂ (by decide)).symm a₆) = 2 := by
  rw [← cyclicEquiv_val, AddEquiv.apply_symm_apply]; rfl
example : t₆ = ((T).obj M₁₂).map i₆ ((cyclicEquiv 6 M₁₂ (by decide)).symm a₆) := witness_apply ..
private lemma t₆_order : addOrderOf t₆ = 6 := by
  let _ := cyclicLeg_mono 6 (3 : ZMod 18) three_order
  exact (witness_order (A := M₁₂) 6 (by decide) i₆ a₆).trans two_order
example : 6 • t₆ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (t₆_order ▸ dvd_refl _)
example : 3 • t₆ ≠ 0 := by
  intro h; have h₃ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [t₆_order] at h₃; exact (by decide : ¬ 6 ∣ 3) h₃
example : ∃ x : ((T).obj M₁₂).obj M₁₈, addOrderOf x = 6 := ⟨t₆, t₆_order⟩
example : ¬ ∃ x : ((T).obj M₁₂).obj M₁₈, addOrderOf x = 4 := by
  intro h; obtain ⟨b, hb⟩ := ((exists_order_iff 4 (ZMod 12) (ZMod 18) (by decide)).mp h).2
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ZModModule.char_nsmul_eq_zero 18 b)
  rw [hb] at hd; exact (by decide : ¬ 4 ∣ 18) hd

-- Neither of the inputs below is a torsion group, but their common order survives.
example : ∃ x : ((T).obj (ModuleCat.of ℤ (ℤ × ZMod 12))).obj (ModuleCat.of ℤ (ZMod 18 × ℤ)),
    addOrderOf x = 6 := by
  apply (exists_order_iff 6 _ _ (by decide)).mpr
  exact ⟨⟨(0, 2), by rw [Prod.addOrderOf_mk, two_order, addOrderOf_zero]; decide⟩,
    ⟨(3, 0), by rw [Prod.addOrderOf_mk, three_order, addOrderOf_zero]; decide⟩⟩

-- There is no single bound on the orders, even though every individual class has finite order.
local notation "D" => AddCircle (1 : ℚ)
example (n : ℕ) (hn : 0 < n) : ∃ x : ((T).obj (ModuleCat.of ℤ D)).obj (ModuleCat.of ℤ D),
    addOrderOf x = n := by
  have h : ∃ a : D, addOrderOf a = n := ⟨_, AddCircle.addOrderOf_period_div hn⟩
  exact (exists_order_iff n D D hn).mpr ⟨h, h⟩
example (x : ((T).obj (ModuleCat.of ℤ D)).obj (ModuleCat.of ℤ D)) : addOrderOf x ≠ 0 :=
  (addOrderOf_pos_iff.mpr (all_torsion _ _ x)).ne'

variable (G H : Type) [AddCommGroup G] [AddCommGroup H]
example : ∃ x : ((T).obj (ModuleCat.of ℤ G)).obj (ModuleCat.of ℤ H), addOrderOf x = 1 :=
  ⟨0, addOrderOf_zero⟩
example (x : ((T).obj (ModuleCat.of ℤ G)).obj (ModuleCat.of ℤ H)) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := isOfFinAddOrder_iff_nsmul_eq_zero.mp (all_torsion _ _ x)

end TorOrderTests
