/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.Prufer
import MathlibExt.NumberTheory.Padics.Expansion
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic

open CategoryTheory Abelian AddCommGrpCat.Prufer

noncomputable section

private instance smallExt : HasExt.{0} AddCommGrpCat.{0} := hasExt_of_enoughInjectives _

private abbrev D := AddCircle (1 : ℚ)
private abbrev G := AddCommGrpCat.of ↥(AddCommGroup.primaryComponent D 3)
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev u : Ext.{0} G Z 1 :=
  (Ext.mk₀ (AddCommGrpCat.ofHom (AddCommGroup.primaryComponent D 3).subtype)).comp rationalClass rfl

-- Nine times the rational extension splits on the subgroup of order nine, but not on the
-- subgroup of order twenty-seven. These are restrictions of one class, not cardinality checks.
example : (Ext.mk₀ (AddCommGrpCat.ofHom (cyclicStage 3 2))).comp ((9 : ℕ) • u) rfl = 0 ∧
    (Ext.mk₀ (AddCommGrpCat.ofHom (cyclicStage 3 3))).comp ((9 : ℕ) • u) rfl ≠ 0 := by
  have h : extEquiv 3 u = 1 := extEquiv_rationalClass 3
  have h9 : extEquiv 3 ((9 : ℕ) • u) = (9 : ℤ_[3]) := by rw [map_nsmul, h]; norm_num
  constructor
  · apply (restrict_eq_zero_iff 3 2 _).mpr
    rw [h9, show (9 : ℤ_[3]) = ((9 : ℕ) : ℤ_[3]) from rfl, map_natCast]
    decide
  · intro he
    have bad := (restrict_eq_zero_iff 3 3 _).mp he
    rw [h9, show (9 : ℤ_[3]) = ((9 : ℕ) : ℤ_[3]) from rfl, map_natCast] at bad
    exact (by decide : (9 : ZMod (3 ^ 3)) ≠ 0) bad

-- A genuine fractional 3-adic extension: the rational sequence has a half in Ext, but that
-- half is not an integer multiple of the sequence. This rules out confusing the answer with ℤ.
example : ∃ e : Ext.{0} G Z 1, (2 : ℕ) • e = u ∧ ∀ k : ℤ, k • u ≠ e := by
  have hunit : IsUnit (2 : ℤ_[3]) := PadicInt.isUnit_iff.mpr (by
    exact (PadicInt.norm_intCast_eq_one_iff (p := 3) (z := 2)).mpr (by decide))
  obtain ⟨v, hv⟩ := hunit
  let b : ℤ_[3] := ↑v⁻¹
  have hb : 2 * b = 1 := by rw [← hv]; exact v.mul_inv
  have hu : extEquiv 3 u = 1 := extEquiv_rationalClass 3
  refine ⟨(extEquiv 3).symm b, (extEquiv 3).injective ?_, fun k hk ↦ ?_⟩
  · rw [map_nsmul, AddEquiv.apply_symm_apply, hu, nsmul_eq_mul]; exact hb
  · have he := congrArg (extEquiv 3) hk
    rw [map_zsmul, hu, zsmul_one, AddEquiv.apply_symm_apply] at he
    rw [← he] at hb
    have hint : (2 : ℤ) * k = 1 := by
      apply Int.cast_injective (α := ℤ_[3]); push_cast; exact hb
    omega

-- A pullback calculation uses a nonidentity map of the Prüfer group, rather than scalar
-- multiplication on the target coordinate alone. On the order-27 stage this map sends 5 to 15.
example :
    let f := (endEquiv 3).symm 3
    f (cyclicStage 3 3 5) = cyclicStage 3 3 15 ∧
      (Ext.mk₀ (AddCommGrpCat.ofHom f)).comp u rfl = (3 : ℕ) • u := by
  intro f
  have hf : endEquiv 3 f = 3 := (endEquiv 3).apply_symm_apply _
  constructor
  · rw [endEquiv_apply_stage, hf]
    congr 1
    rw [show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, map_natCast]
    decide
  · apply (extEquiv 3).injective
    rw [extEquiv_pullback, map_nsmul, show extEquiv 3 u = 1 from extEquiv_rationalClass 3, hf]
    norm_num

-- This is the uncountable Ext alternative in Proposition 3F.12 for the Prüfer group.
-- Counting p-adic digit sequences in fact gives the exact cardinal of the categorical Ext group.
open Cardinal in
example (p : ℕ) [Fact p.Prime] :
    #(Ext.{0} (AddCommGrpCat.of ↥(AddCommGroup.primaryComponent D p)) Z 1) = 𝔠 := by
  rw [mk_congr (extEquiv p).toEquiv,
    mk_congr (Equiv.ofBijective _ (PadicInt.padicExpansion_bijective (p := p))), mk_arrow]
  simpa only [lift_id, mk_fin, mk_nat] using nat_power_aleph0 (Fact.out : p.Prime).two_le

end
