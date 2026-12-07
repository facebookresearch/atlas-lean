/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotientTransitions

/-! A prime-power relative quotient transition splits additively exactly when one of the
adjacent threshold gaps vanishes. In the other case the target generator has smaller additive
order than any of its preimages under residue reduction. -/

@[expose] public noncomputable section

namespace CategoryTheory.higherInfinitesimals

variable {p n k l m : ℕ}
local notation "τ[" n "," j "]" => n ⌈/⌉ (j + 1)
local notation "Q[" p "," n "," k "," m "]" => PrimePowerOrderQuotient p n k m

/-- Equal denominator thresholds give a native section by reversing the change of denominator. -/
def primePowerOrderQuotientSectionOfDenominatorEq (h : τ[n,k] = τ[n,l]) :
    Q[p,n,l,m] →+ Q[p,n,k,m] :=
  QuotientAddGroup.map (primePowerOrderSubgroup p n l m) (primePowerOrderSubgroup p n k m)
    (AddMonoidHom.id _) (fun x hx ↦ by
      change x.val ∈ primePowerOrderIdeal p n k
      change x.val ∈ primePowerOrderIdeal p n l at hx
      simpa only [primePowerOrderIdeal, h] using hx)

/-- With equal denominator thresholds the reverse quotient map is a right inverse. -/
theorem primePowerOrderQuotientSectionOfDenominatorEq_rightInverse
    (hkl : k ≤ l) (h : τ[n,k] = τ[n,l]) :
    Function.RightInverse (primePowerOrderQuotientSectionOfDenominatorEq (p := p) (m := m) h)
      (primePowerOrderQuotientTransition hkl) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup p n l m) q
  rfl

private theorem threshold_anti (n : ℕ) {a b : ℕ} (hab : a ≤ b) : τ[n,b] ≤ τ[n,a] :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos b)).mpr
    (((ceilDiv_le_iff_le_mul (Nat.succ_pos a)).mp le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hab)))

private theorem no_torsion_preimage {a b : ℕ} (hp : p.Prime) (hb : 0 < b) (hab : b < a)
    (x : ZMod (p ^ a)) (hd : p ^ b ∣ p ^ a) (hx : p ^ b • x = 0) :
    ZMod.castHom hd (ZMod (p ^ b)) x ≠ 1 := by
  let _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos _).ne'⟩
  let _ : Fact (1 < p) := ⟨hp.one_lt⟩
  have hxnat : ((p ^ b * x.val : ℕ) : ZMod (p ^ a)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hx
  have hall := (ZMod.natCast_eq_zero_iff _ _).mp hxnat
  have hpow := (Nat.pow_dvd_pow p (Nat.succ_le_of_lt hab)).trans hall
  rw [pow_succ] at hpow
  have hval : p ∣ x.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hpow
  intro ht
  have hdiv : p ∣ p ^ b := by simpa only [pow_one] using Nat.pow_dvd_pow p hb
  let r := ZMod.castHom hdiv (ZMod p)
  have hread := congrArg r ht
  have hcast : ZMod.castHom hd (ZMod (p ^ b)) x = (x.val : ZMod (p ^ b)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [hcast, map_natCast, map_one, (ZMod.natCast_eq_zero_iff _ _).mpr hval] at hread
  exact zero_ne_one hread

/-- The actual relative quotient transition admits an additive section precisely when the
first gap is zero (the reverse change of denominator is defined) or the second gap is zero
(the target is trivial). -/
theorem primePowerOrderQuotientTransition_splits_iff (hp : p.Prime) (hkl : k ≤ l) (hlm : l ≤ m) :
    (∃ s : Q[p,n,l,m] →+ Q[p,n,k,m], Function.RightInverse s
      (primePowerOrderQuotientTransition hkl)) ↔ τ[n,k] = τ[n,l] ∨ τ[n,l] = τ[n,m] := by
  constructor
  · rintro ⟨s, hs⟩
    by_contra! h
    let a := τ[n,k] - τ[n,m]
    let b := τ[n,l] - τ[n,m]
    have h₁ := threshold_anti n hkl
    have h₂ := threshold_anti n hlm
    have hb : 0 < b := by dsimp [b]; omega
    have hab : b < a := by dsimp [a, b]; omega
    let es : ZMod (p ^ a) ≃+ Q[p,n,k,m] := primePowerOrderQuotientEquiv hp (hkl.trans hlm)
    let et : ZMod (p ^ b) ≃+ Q[p,n,l,m] := primePowerOrderQuotientEquiv hp hlm
    let x := es.symm (s (et 1))
    have hx : p ^ b • x = 0 := by
      have ht : p ^ b • (1 : ZMod (p ^ b)) = 0 := by
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
      change p ^ b • es.symm (s (et 1)) = 0
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, ht, map_zero, map_zero, map_zero]
    let hd : p ^ b ∣ p ^ a := primePowerOrderQuotientTransition_dvd (m := m) hkl
    have hr : ZMod.castHom hd (ZMod (p ^ b)) x = 1 := by
      apply et.injective
      have he : primePowerOrderQuotientTransition hkl (es x) =
          et (ZMod.castHom hd (ZMod (p ^ b)) x) :=
        primePowerOrderQuotientTransition_equiv hp hkl hlm x
      rw [← he]
      change primePowerOrderQuotientTransition hkl (es (es.symm (s (et 1)))) = et 1
      rw [AddEquiv.apply_symm_apply, hs]
    exact no_torsion_preimage hp hb hab x hd hx hr
  · rintro (h | h)
    · exact ⟨primePowerOrderQuotientSectionOfDenominatorEq h,
        primePowerOrderQuotientSectionOfDenominatorEq_rightInverse hkl h⟩
    · refine ⟨0, fun q ↦ ?_⟩
      rw [AddMonoidHom.zero_apply, map_zero]
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup p n l m) q
      symm
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      change x.val ∈ primePowerOrderIdeal p n l
      simpa only [primePowerOrderIdeal, h] using x.property

end CategoryTheory.higherInfinitesimals
