/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Modulus reduction for relative prime-power order quotients

With the two orders fixed, reducing `ZMod (p^n)` to `ZMod (p^m)` maps both
order ideals into their counterparts. In the marked coordinates of the
relative quotients, an integer representative is multiplied by the prime power
at the difference of the two numerator thresholds. The denominator thresholds
ensure that the scaled representative is independent of its lift.
-/

@[expose] public noncomputable section

namespace CategoryTheory.higherInfinitesimals

variable {p m n k l : ℕ}

local notation "τ[" n "," k "]" => (n ⌈/⌉ (k + 1))
local notation "d[" n "]" => (τ[n,k] - τ[n,l])
local notation "shift" => (τ[n,l] - τ[m,l])
local notation "reduce[" h "]" => ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m))

private theorem threshold_mono (k : ℕ) (hmn : m ≤ n) : τ[m,k] ≤ τ[n,k] :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos k)).2
    (hmn.trans ((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).1 le_rfl))

private theorem threshold_anti (n : ℕ) (hkl : k ≤ l) : τ[n,l] ≤ τ[n,k] :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos l)).2
    (((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).1 le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hkl)))

/-- Modulus reduction on an order ideal is the restriction of the native ring map. -/
def primePowerOrderIdealModulusReduction (h : m ≤ n) (k : ℕ) :
    primePowerOrderIdeal p n k →+ primePowerOrderIdeal p m k where
  toFun x := ⟨reduce[h] x.val, by
    have hx : (p : ZMod (p ^ n)) ^ τ[n,k] ∣ x.val := Ideal.mem_span_singleton.mp x.property
    have hy := map_dvd (reduce[h]) hx
    rw [map_pow, map_natCast] at hy
    exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ (threshold_mono k h)).trans hy)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The native additive quotient map reducing the modulus on both order ideals. -/
def primePowerOrderQuotientModulusReduction (h : m ≤ n) :
    PrimePowerOrderQuotient p n k l →+ PrimePowerOrderQuotient p m k l :=
  QuotientAddGroup.map (primePowerOrderSubgroup p n k l) (primePowerOrderSubgroup p m k l)
    (primePowerOrderIdealModulusReduction h l) (by
      intro x hx
      exact (primePowerOrderIdealModulusReduction (p := p) h k ⟨x.val, hx⟩).property)

/-- The target denominator divides the source denominator multiplied by the coordinate scale. -/
theorem primePowerOrderModulusReduction_dvd (p : ℕ) (h : m ≤ n) (hkl : k ≤ l) :
    p ^ d[m] ∣ p ^ (shift + d[n]) := by
  apply Nat.pow_dvd_pow
  have hnum := threshold_mono (m := m) (n := n) l h
  have hden := threshold_mono (m := m) (n := n) k h
  have hs := threshold_anti n hkl
  have ht := threshold_anti m hkl
  omega

/-- The marked coordinate map scales integer representatives and reduces them in the target
cyclic group. This definition does not require divisibility of the unscaled moduli. -/
def primePowerOrderResidueModulusReduction (h : m ≤ n) (hkl : k ≤ l) :
    ZMod (p ^ d[n]) →+ ZMod (p ^ d[m]) :=
  ZMod.lift _ ⟨(AddMonoidHom.mulLeft ((p : ZMod (p ^ d[m])) ^ shift)).comp
    (Int.castAddHom _), by
    change (p : ZMod (p ^ d[m])) ^ shift * (((p ^ d[n] : ℕ) : ℤ) : ZMod _) = 0
    rw [Int.cast_natCast, Nat.cast_pow, ← pow_add, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact primePowerOrderModulusReduction_dvd p h hkl⟩

/-- In marked coordinates, the class of an integer is scaled by the numerator threshold shift. -/
@[simp]
theorem primePowerOrderResidueModulusReduction_intCast (h : m ≤ n) (hkl : k ≤ l) (a : ℤ) :
    primePowerOrderResidueModulusReduction (p := p) h hkl (a : ZMod (p ^ d[n])) =
      (p : ZMod (p ^ d[m])) ^ shift * (a : ZMod (p ^ d[m])) := by
  rw [primePowerOrderResidueModulusReduction, ZMod.lift_coe]
  rfl

/-- The literal relative quotient map is the scaled residue map under the native marked
cyclic equivalences. -/
theorem primePowerOrderQuotientModulusReduction_equiv (hp : p.Prime) (h : m ≤ n) (hkl : k ≤ l)
    (x : ZMod (p ^ d[n])) :
    primePowerOrderQuotientModulusReduction h (primePowerOrderQuotientEquiv (n := n) hp hkl x) =
      primePowerOrderQuotientEquiv (n := m) hp hkl
        (primePowerOrderResidueModulusReduction h hkl x) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [primePowerOrderQuotientEquiv_intCast, primePowerOrderResidueModulusReduction_intCast]
  have hcast : (p : ZMod (p ^ d[m])) ^ shift * (a : ZMod (p ^ d[m])) =
      (((p ^ shift : ℕ) : ℤ) * a : ℤ) := by
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow]
  rw [hcast, primePowerOrderQuotientEquiv_intCast, primePowerOrderQuotientModulusReduction,
    QuotientAddGroup.map_mk']
  apply congrArg (QuotientAddGroup.mk' (primePowerOrderSubgroup p m k l))
  apply Subtype.ext
  change reduce[h] (a • ((p : ZMod (p ^ n)) ^ τ[n,l])) =
    (((p ^ shift : ℕ) : ℤ) * a) • ((p : ZMod (p ^ m)) ^ τ[m,l])
  rw [map_zsmul, map_pow, map_natCast, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, Nat.cast_pow, mul_comm ((p : ZMod (p ^ m)) ^ shift), mul_assoc,
    ← pow_add, Nat.sub_add_cancel (threshold_mono l h)]

/-- In the target marked group the image is the range of multiplication by the scale. -/
theorem primePowerOrderResidueModulusReduction_range (h : m ≤ n) (hkl : k ≤ l) :
    (primePowerOrderResidueModulusReduction (p := p) h hkl).range =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ d[m])) ^ shift)).range := by
  ext y
  change (∃ x, primePowerOrderResidueModulusReduction (p := p) h hkl x = y) ↔
    ∃ z : ZMod (p ^ d[m]), (p : ZMod (p ^ d[m])) ^ shift * z = y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨a, (primePowerOrderResidueModulusReduction_intCast h hkl a).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨a, primePowerOrderResidueModulusReduction_intCast h hkl a⟩

/-- The range of the native quotient reduction is detected by multiplication by the scale
in the target marked group. -/
theorem mem_primePowerOrderQuotientModulusReduction_range_iff (hp : p.Prime) (h : m ≤ n)
    (hkl : k ≤ l) (y : PrimePowerOrderQuotient p m k l) :
    y ∈ (primePowerOrderQuotientModulusReduction h).range ↔
      (primePowerOrderQuotientEquiv (n := m) hp hkl).symm y ∈
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ d[m])) ^ shift)).range := by
  rw [← primePowerOrderResidueModulusReduction_range (p := p) h hkl]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := (primePowerOrderQuotientEquiv (n := n) hp hkl).surjective q
    rw [primePowerOrderQuotientModulusReduction_equiv hp h hkl, AddEquiv.symm_apply_apply]
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨primePowerOrderQuotientEquiv (n := n) hp hkl x, ?_⟩
    rw [primePowerOrderQuotientModulusReduction_equiv hp h hkl, hx, AddEquiv.apply_symm_apply]

end CategoryTheory.higherInfinitesimals
