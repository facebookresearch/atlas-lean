/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic

namespace MetaMathlibExt
open Finset
private instance forwardFieldPrime : Fact (Nat.Prime 3793) := ⟨by norm_num⟩
private abbrev F := ZMod 3793
private abbrev U := Fˣ
private abbrev f : U →* U := powMonoidHom 1208
private lemma sizeU : Nat.card U=3792 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime forwardFieldPrime.out]
private lemma cert (a n : ℕ) (ok : Mathlib.Tactic.Primality.powMod a n 3793 = 1)
    (tests : n.primeFactorsList.all (fun q ↦ Mathlib.Tactic.Primality.powMod a (n / q) 3793 != 1))
    (pos : 0 < n) : orderOf (a:F)=n := by
  have t (k : ℕ) : (a:F)^k=1 ↔ Mathlib.Tactic.Primality.powMod a k 3793=1 := by
    rw [Mathlib.Tactic.Primality.powMod_def,← Nat.cast_pow,← Nat.cast_one (R:=F),
      ZMod.natCast_eq_natCast_iff]; rfl
  apply orderOf_eq_of_pow_and_pow_div_prime ((t _).mpr ok); intro q hq hd
  have h := List.all_eq_true.mp tests q ((Nat.mem_primeFactorsList_iff_dvd pos.ne' hq).mpr hd)
  exact fun eq ↦ (bne_iff_ne.mp h) ((t _).mp eq)
private lemma kerSize : Nat.card f.ker = 8 := by rw [IsCyclic.card_powMonoidHom_ker,sizeU]; decide
private lemma imageSize : Nat.card f.range = 474 := by
  rw [IsCyclic.card_powMonoidHom_range,sizeU]; decide
private lemma imageEq : f.range = (powMonoidHom 474 : U →* U).ker := by
  have incl : f.range ≤ (powMonoidHom 474 : U →* U).ker := by
    rintro _ ⟨v,rfl⟩; change (v^1208)^474=1; rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard v).trans (sizeU ▸ (by decide : 3792∣1208*474)))
  have card : Nat.card (powMonoidHom 474 : U →* U).ker=474 := by
    rw [IsCyclic.card_powMonoidHom_ker,sizeU]; decide
  exact Subgroup.eq_of_le_of_card_ge incl (le_of_eq (card.trans imageSize.symm))
private lemma count (y : U) : Nat.card {v : U // v^1208=y}=if y^474=1 then 8 else 0 := by
  classical
  by_cases h : y^474=1
  · rw [ite_eq_left h]; have hy : y∈f.range := imageEq ▸ h
    obtain ⟨u,hu⟩ := hy
    let e : f.ker ≃ {v : U // v^1208=y} :=
      { toFun := fun v ↦ ⟨u*v.val,by change f (_*_)=_; rw [map_mul,v.property,hu,mul_one]⟩
        invFun := fun v ↦ ⟨u⁻¹*v.val,by
          change f (_*_)=1; rw [map_mul,map_inv,hu]
          change y⁻¹*v.val^1208=1; rw [v.2,inv_mul_cancel]⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun v ↦ Subtype.ext (by simp) }
    rw [← Nat.card_congr e,kerSize]
  · rw [ite_eq_right h]; apply Nat.card_eq_zero.mpr; left; constructor; rintro ⟨v,hv⟩
    exact h (show y∈(powMonoidHom 474 : U →* U).ker from imageEq ▸ (show y∈f.range from ⟨v,hv⟩))

/-- **The forward power map in the finite field of order 3793.**
Seven generates the multiplicative group. Raising the given residue 454 to the participant's
exponent 1208 gives 2156, an element of order 237. The image has 474 elements, namely the
units whose 474th powers are one, and each has exactly eight preimages.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §3.5, Exercise 3.4, pp. 67–68,
<https://wstein.org/ent/ent.pdf#page=75>. The exercise supplies the participant's exponent;
the description and counts of the power-map fibers are derived. -/
public theorem forward_power_image_and_fibers_at_3793 :
    Nat.Prime 3793 ∧ orderOf (7 : ZMod 3793)=3792 ∧ (454:ZMod 3793)^1208=2156 ∧
    orderOf (2156:ZMod 3793)=237 ∧
    Nat.card (powMonoidHom 1208 : (ZMod 3793)ˣ →* (ZMod 3793)ˣ).ker=8 ∧
    Nat.card (powMonoidHom 1208 : (ZMod 3793)ˣ →* (ZMod 3793)ˣ).range=474 ∧
    ∀ u : (ZMod 3793)ˣ, (u∈(powMonoidHom 1208 : (ZMod 3793)ˣ →* (ZMod 3793)ˣ).range ↔ u^474=1) ∧
      Nat.card {v : (ZMod 3793)ˣ // v^1208=u}=if u^474=1 then 8 else 0 := by
  refine ⟨forwardFieldPrime.out,cert 7 3792 (by decide +kernel) (by decide +kernel) (by decide),
    by decide +kernel,cert 2156 237 (by decide +kernel) (by decide +kernel) (by decide),
    kerSize,imageSize,?_⟩
  exact fun u ↦ ⟨by rw [imageEq]; rfl,count u⟩

end MetaMathlibExt
