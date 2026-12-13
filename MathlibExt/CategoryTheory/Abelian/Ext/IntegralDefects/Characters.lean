/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Restriction of rational-circle characters to a torsion subgroup
-/

public noncomputable section
namespace AddCommGrpCat.IntegralDefects
open scoped AddSubgroup
local notation "D" => AddCircle (1 : ℚ)
variable (n : ℕ) (A : Type*) [AddCommGroup A]

private def restrict : (A →+ D) →+ (A[n] →+ D) :=
  (CharacterModule.dual (AddSubgroup.torsionBy A n).subtype.toIntLinearMap).toAddMonoidHom

private lemma restrict_onto : Function.Surjective (restrict n A) :=
  CharacterModule.dual_surjective_of_injective (AddSubgroup.torsionBy A n).subtype.toIntLinearMap
    Subtype.val_injective

/-- **A rational-circle character is a multiple exactly when it kills the corresponding torsion.**
For an abelian group $A$ and $n>0$, a character $c:A\to\mathbb Q/\mathbb Z$ is $n$ times
another character if and only if its restriction to $A[n]$ is zero. Indeed it then descends
along $A\to nA$, and the resulting character on $nA$ extends to $A$ by injectivity.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 9(a, b), printed pp. 320–321, for the integral Ext criteria. The character
criterion used to identify the obstruction is derived here. -/
lemma character_multiple (c : A →+ D) : (∃ b : A →+ D, n • b = c) ↔
    ∀ a : A[n], c a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ a
    change n • b a = 0
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp a.property, map_zero]
  · intro h
    let m := nsmulAddMonoidHom (α := A) n
    have hk : m.rangeRestrict.ker ≤ c.ker := fun a ha =>
      h ⟨a, AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val ha)⟩
    let v := m.rangeRestrict.liftOfSurjective m.rangeRestrict_surjective ⟨c, hk⟩
    obtain ⟨b, hb⟩ := CharacterModule.dual_surjective_of_injective m.range.subtype.toIntLinearMap
      Subtype.val_injective v
    refine ⟨b, AddMonoidHom.ext fun a => ?_⟩
    change n • b a = c a
    rw [← map_nsmul]; exact (DFunLike.congr_fun hb (m.rangeRestrict a)).trans
      (AddMonoidHom.liftOfRightInverse_comp_apply ..)

-- Restriction, with exactly its kernel divided out.
def restrictionEquiv : ((A →+ D) ⧸ (nsmulAddMonoidHom (α := A →+ D) n).range) ≃+ (A[n] →+ D) :=
  (QuotientAddGroup.quotientAddEquivOfEq (show (nsmulAddMonoidHom (α := A →+ D) n).range =
    (restrict n A).ker by
      ext c
      change (∃ b : A →+ D, n • b = c) ↔ restrict n A c = 0
      rw [character_multiple]; exact ⟨fun h => AddMonoidHom.ext h, fun e a =>
        DFunLike.congr_fun e a⟩)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (restrict_onto n A))

lemma restrictionEquiv_mk (c : A →+ D) (a : A[n]) :
    restrictionEquiv n A (QuotientAddGroup.mk c) a = c a := by
  unfold restrictionEquiv; rfl

variable {A}
private def angle : ZMod n →+ D :=
  ZMod.lift n ⟨CharacterModule.int.divByNat n, CharacterModule.int.divByNat_self n⟩

private lemma angle_cast (j : ℤ) : angle n j = (↑((j : ℚ) / n) : D) := by
  rw [angle, ZMod.lift_coe]; change j • (↑((n : ℚ)⁻¹) : D) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, div_eq_mul_inv]

private def intoTorsion : ZMod n →+ D[n] := (angle n).codRestrict _ fun a =>
  AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero n, map_zero])

private lemma angle_bijective (hn : 0 < n) : Function.Bijective (intoTorsion n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr; intro a ha
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
    have h : angle n j = 0 := congrArg Subtype.val ha
    rw [angle, ZMod.lift_coe] at h
    change j • (↑((n : ℚ)⁻¹) : D) = 0 at h
    have o := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) hn
    rw [one_div] at o
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (o ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr h)
  · intro x
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hn).mp
      (AddSubgroup.torsionBy.nsmul_iff.mp x.property)
    exact ⟨(m : ℤ), Subtype.ext ((angle_cast n m).trans (by simpa using hm))⟩

-- The residue marking used on the values of a bounded character.
def residueEquiv (hn : 0 < n) : ZMod n ≃+ D[n] := AddEquiv.ofBijective _ (angle_bijective n hn)

lemma residueEquiv_cast (hn : 0 < n) (j : ℤ) :
    ((residueEquiv n hn (j : ZMod n)).val : D) = ↑((j : ℚ) / n) := angle_cast n j

-- The chosen denominator identifies all bounded characters with residue-valued maps.
def boundedValues (hn : 0 < n) (hk : ∀ a : A, n • a = 0) : (A →+ D) ≃+ (A →+ ZMod n) where
  toFun c := (residueEquiv n hn).symm.toAddMonoidHom.comp
    (c.codRestrict _ fun a => AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, hk, map_zero]))
  invFun f := (AddSubgroup.torsionBy D n).subtype.comp ((residueEquiv n hn).toAddMonoidHom.comp f)
  left_inv c := AddMonoidHom.ext fun a =>
    congrArg Subtype.val ((residueEquiv n hn).apply_symm_apply _)
  right_inv f := AddMonoidHom.ext fun a => (residueEquiv n hn).symm_apply_apply (f a)
  map_add' c d := by
    ext a; apply (residueEquiv n hn).injective
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      map_add, AddEquiv.apply_symm_apply]; rfl

lemma boundedValues_read (hn : 0 < n) (hk : ∀ a : A, n • a = 0) (c : A →+ D) (x : A) :
    (residueEquiv n hn (boundedValues n hn hk c x)).val = c x :=
  congrArg Subtype.val ((residueEquiv n hn).apply_symm_apply _)

end AddCommGrpCat.IntegralDefects
