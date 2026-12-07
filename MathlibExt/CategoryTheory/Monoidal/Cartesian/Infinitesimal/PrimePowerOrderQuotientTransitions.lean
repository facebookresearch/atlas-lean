/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Transitions between relative order quotients in a fixed prime-power ring

For nested order ideals, quotienting by the intermediate ideal reduces the
residue modulus. Inclusion of the intermediate relative quotient into the
larger relative quotient instead multiplies the marked coordinate by a power
of the prime. The included quotient is the kernel of the reduction map.
-/

@[expose] public noncomputable section

namespace CategoryTheory.higherInfinitesimals

variable {p n k l m : ℕ}

local notation "τ" j:arg => (n ⌈/⌉ (j + 1))

/-- The native quotient map with the same numerator and a larger denominator. -/
abbrev primePowerOrderQuotientTransition (hkl : k ≤ l) :
    PrimePowerOrderQuotient p n k m →+ PrimePowerOrderQuotient p n l m :=
  QuotientAddGroup.map (primePowerOrderSubgroup p n k m) (primePowerOrderSubgroup p n l m)
    (AddMonoidHom.id _) (fun _ hx ↦ primePowerOrderIdeal_mono p n hkl hx)

/-- The native quotient map of the numerator inclusion, with the denominator held fixed. -/
abbrev primePowerOrderQuotientInclusion (hlm : l ≤ m) :
    PrimePowerOrderQuotient p n k l →+ PrimePowerOrderQuotient p n k m :=
  QuotientAddGroup.quotientMapAddSubgroupOfOfLe
    (A' := (primePowerOrderIdeal p n k).toAddSubgroup)
    (B' := (primePowerOrderIdeal p n k).toAddSubgroup) le_rfl
    (primePowerOrderIdeal_mono p n hlm)

/-- The numerator inclusion is injective on the relative quotients. -/
theorem primePowerOrderQuotientInclusion_injective (hlm : l ≤ m) :
    Function.Injective (primePowerOrderQuotientInclusion (p := p) (n := n) (k := k) hlm) := by
  unfold primePowerOrderQuotientInclusion QuotientAddGroup.quotientMapAddSubgroupOfOfLe
  exact (QuotientAddGroup.map_injective_iff _ _ _ _).mpr fun _ hx ↦ hx

/-- The kernel is exactly the image of the actual intermediate relative quotient. -/
theorem primePowerOrderQuotientTransition_ker (hkl : k ≤ l) (hlm : l ≤ m) :
    (primePowerOrderQuotientTransition (p := p) (n := n) (m := m) hkl).ker =
      (primePowerOrderQuotientInclusion (p := p) (n := n) (k := k) hlm).range := by
  ext q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup p n k m) q
  rw [AddMonoidHom.mem_ker]
  change QuotientAddGroup.mk' (primePowerOrderSubgroup p n l m) a = 0 ↔ _
  rw [show QuotientAddGroup.mk' (primePowerOrderSubgroup p n l m) a = 0 ↔
    a.val ∈ primePowerOrderIdeal p n l from QuotientAddGroup.eq_zero_iff a]
  constructor
  · intro ha
    refine ⟨QuotientAddGroup.mk' (primePowerOrderSubgroup p n k l) ⟨a.val, ha⟩, ?_⟩
    exact congrArg (QuotientAddGroup.mk' (primePowerOrderSubgroup p n k m)) (Subtype.ext rfl)
  · rintro ⟨q, hq⟩
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup p n k l) q
    let c : primePowerOrderIdeal p n m := ⟨b.val, primePowerOrderIdeal_mono p n hlm b.property⟩
    have hc : QuotientAddGroup.mk' (primePowerOrderSubgroup p n k m) c =
        QuotientAddGroup.mk' (primePowerOrderSubgroup p n k m) a := hq
    have hcl : QuotientAddGroup.mk' (primePowerOrderSubgroup p n l m) c = 0 :=
      (QuotientAddGroup.eq_zero_iff c).mpr b.property
    exact (QuotientAddGroup.eq_zero_iff a).mp
      ((congrArg (primePowerOrderQuotientTransition (p := p) (n := n) (m := m) hkl) hc).symm.trans
        hcl)

private theorem threshold_anti (hkl : k ≤ l) : τ l ≤ τ k :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos l)).mpr
    (((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).mp le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hkl)))

/-- The target residue modulus divides the source residue modulus. -/
theorem primePowerOrderQuotientTransition_dvd (hkl : k ≤ l) :
    p ^ (τ l - τ m) ∣ p ^ (τ k - τ m) :=
  Nat.pow_dvd_pow p (Nat.sub_le_sub_right (threshold_anti (n := n) hkl) _)

/-- Under the marked generators the quotient transition is the native residue reduction. -/
theorem primePowerOrderQuotientTransition_equiv (hp : p.Prime) (hkl : k ≤ l) (hlm : l ≤ m)
    (x : ZMod (p ^ (τ k - τ m))) :
    primePowerOrderQuotientTransition hkl
      (primePowerOrderQuotientEquiv (n := n) hp (hkl.trans hlm) x) =
    primePowerOrderQuotientEquiv (n := n) hp hlm
      (ZMod.castHom (primePowerOrderQuotientTransition_dvd (m := m) hkl) _ x) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast (ZMod.castHom
    (primePowerOrderQuotientTransition_dvd (p := p) (n := n) (m := m) hkl)
    (ZMod (p ^ (τ l - τ m)))) z,
    primePowerOrderQuotientEquiv_intCast, primePowerOrderQuotientEquiv_intCast]
  rfl

/-- The additive coordinate inclusion from the intermediate quotient multiplies integer lifts
by the ratio of the larger and intermediate marked moduli. -/
def primePowerOrderResidueInclusion (hkl : k ≤ l) (hlm : l ≤ m) :
    ZMod (p ^ (τ k - τ l)) →+ ZMod (p ^ (τ k - τ m)) :=
  ZMod.lift _ ⟨(AddMonoidHom.mulLeft ((p : ZMod (p ^ (τ k - τ m))) ^ (τ l - τ m))).comp
    (Int.castAddHom _), by
    have h₁ := threshold_anti (n := n) hkl
    have h₂ := threshold_anti (n := n) hlm
    change (p : ZMod (p ^ (τ k - τ m))) ^ (τ l - τ m) *
      (((p ^ (τ k - τ l) : ℕ) : ℤ) : ZMod (p ^ (τ k - τ m))) = 0
    rw [Int.cast_natCast, Nat.cast_pow, ← pow_add,
      show τ l - τ m + (τ k - τ l) = τ k - τ m by omega, ← Nat.cast_pow, ZMod.natCast_self]⟩

/-- Under the marked generators the quotient inclusion multiplies by `p^(τ l - τ m)`.
This is an additive inclusion into the larger residue group, not a residue reduction. -/
theorem primePowerOrderQuotientInclusion_equiv (hp : p.Prime) (hkl : k ≤ l) (hlm : l ≤ m)
    (x : ZMod (p ^ (τ k - τ l))) :
    primePowerOrderQuotientInclusion hlm (primePowerOrderQuotientEquiv (n := n) hp hkl x) =
      primePowerOrderQuotientEquiv (n := n) hp (hkl.trans hlm)
        (primePowerOrderResidueInclusion (p := p) (n := n) hkl hlm x) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [primePowerOrderQuotientEquiv_intCast]
  have hx : primePowerOrderResidueInclusion (p := p) (n := n) hkl hlm (z : ZMod _) =
      (((p ^ (τ l - τ m) : ℕ) : ℤ) * z : ℤ) := by
    rw [primePowerOrderResidueInclusion, ZMod.lift_coe]
    change (p : ZMod (p ^ (τ k - τ m))) ^ (τ l - τ m) * (z : ZMod _) = _
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow]
  rw [hx, primePowerOrderQuotientEquiv_intCast]
  apply congrArg (QuotientAddGroup.mk' (primePowerOrderSubgroup p n k m))
  apply Subtype.ext
  change (z • ((p : ZMod (p ^ n)) ^ τ l)) =
    (((p ^ (τ l - τ m) : ℕ) : ℤ) * z) • ((p : ZMod (p ^ n)) ^ τ m)
  rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_pow,
    mul_comm ((p : ZMod (p ^ n)) ^ (τ l - τ m)), mul_assoc, ← pow_add,
    Nat.sub_add_cancel (threshold_anti (n := n) hlm)]

end CategoryTheory.higherInfinitesimals
