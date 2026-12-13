/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace DecimalLifts
public def sign (s : Bool) : ℤ := if s then -1 else 1
private def digit (u : Bool) : ℤ := if u then 1 else 0
private lemma strip (k : ℕ) (a b : ℤ) (hb : b % 4 = 2)
    (h : (2 : ℤ) ^ (k + 3) ∣ a * b) : (2:ℤ) ^ (k + 2) ∣ a := by
  have eq : b=2*(b/2) := by omega
  obtain ⟨t,ht⟩ := h
  have hd : (2:ℤ)^(k+2) ∣ b/2*a := by
    refine ⟨t,?_⟩; rw [pow_succ] at ht
    nlinarith only [ht,congrArg (fun x : ℤ => a*x) eq]
  exact Int.prime_two.pow_dvd_of_dvd_mul_left _ (by omega) hd
private lemma two (k : ℕ) (x : ℤ) : (2:ℤ)^(k+3) ∣ x^2-1 ↔ ∃ s,(2:ℤ)^(k+2) ∣ x-sign s := by
  constructor
  · intro h; rw [show x^2-1=(x-1)*(x+1) by ring] at h
    have d : (2:ℤ) ∣ (x-1)*(x+1) := (dvd_pow_self 2 (by omega : k+3≠0)).trans h
    rcases Int.prime_two.dvd_mul.mp d with l|l
    all_goals by_cases e : x%4=1
    all_goals first | exact ⟨false,strip k (x-1) (x+1) (by omega) h⟩ | exact ⟨true,strip k
      (x+1) (x-1) (by omega) (by simpa only [mul_comm (x-1) (x+1)] using h)⟩
  · rintro ⟨s,t,ht⟩; have e : x=sign s+2^(k+2)*t := by linarith
    refine ⟨sign s*t+2^(k+1)*t^2,?_⟩; rw [e]
    cases s <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,pow_succ] <;> ring
private lemma five (n : ℕ) (x : ℤ) : (5:ℤ)^n ∣ x^2-1 ↔ ∃ s,(5:ℤ)^n ∣ x-sign s := by
  have p : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rw [show x^2-1=(x-1)*(x+1) by ring]; constructor
  · intro h; by_cases d : (5:ℤ) ∣ x-1
    · refine ⟨false,?_⟩; change (5:ℤ)^n ∣ x-1
      exact p.pow_dvd_of_dvd_mul_left _ (by omega : ¬(5:ℤ)∣x+1)
        (by simpa only [mul_comm (x-1) (x+1)] using h)
    · exact ⟨true,by simpa [sign] using p.pow_dvd_of_dvd_mul_left _ d h⟩
  · rintro ⟨s,h⟩; cases s
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by simpa [sign] using h : (5:ℤ)^n∣x+1) _
public abbrev D (k : ℕ) := ZMod (2^(k+3))
public abbrev V (k : ℕ) := ZMod (5^(k+3))
public abbrev R (k : ℕ) := ZMod (10^(k+3))
public abbrev Code := Bool×Bool×Bool
private def dy (k : ℕ) (s u : Bool) : D k := ((sign s+2^(k+2)*digit u:ℤ):D k)
private def crt (k : ℕ) : R k ≃+* D k×V k :=
  (ZMod.ringEquivCongr (show 10^(k+3)=2^(k+3)*5^(k+3) by rw [←mul_pow]; rfl)).trans
    (ZMod.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _))
/-- The two signs and the extra choice at the power of two. -/
public def rep (k : ℕ) (b : Code) : R k := (crt k).symm (dy k b.1 b.2.2,(sign b.2.1:V k))
private lemma sqTest {n : ℕ} (x : ℤ) : (x:ZMod n)^2=1 ↔ (n:ℤ)∣x^2-1 := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [sub_eq_zero]
private lemma dyRoots (k : ℕ) (x : D k) : x^2=1 ↔ ∃ s u,x=dy k s u := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x; rw [sqTest,Nat.cast_pow,Nat.cast_ofNat,two]
  constructor
  · rintro ⟨s,t,ht⟩; have h : a=sign s+2^(k+2)*t := by linarith
    let u := decide (t%2=1); refine ⟨s,u,?_⟩
    have e : t=2*(t/2)+digit u := by dsimp [u,digit]; split <;> simp_all <;> omega
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr; refine ⟨-(t/2),?_⟩
    rw [h]; push_cast; rw [pow_succ (2:ℤ) (k+2)]; linear_combination -(2:ℤ)^(k+2)*e
  · rintro ⟨s,u,h⟩; refine ⟨s,?_⟩; have d := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
    obtain ⟨j,hj⟩ := d; push_cast at hj; rw [pow_succ (2:ℤ) (k+2)] at hj
    exact ⟨digit u-2*j,by linarith only [hj]⟩
private lemma fiveRoots (k : ℕ) (x : V k) : x^2=1 ↔ ∃ s,x=(sign s:V k) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x; rw [sqTest,Nat.cast_pow,Nat.cast_ofNat,five]
  apply exists_congr; intro s; rw [eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; rfl
private lemma allRoots (k : ℕ) (x : R k) : x^2=1 ↔ ∃ b,x=rep k b := by
  constructor
  · intro h; have e := congrArg (crt k) h; rw [map_pow,map_one] at e
    obtain ⟨s,u,hu⟩ := (dyRoots k _).mp (congrArg Prod.fst e)
    obtain ⟨t,ht⟩ := (fiveRoots k _).mp (congrArg Prod.snd e)
    refine ⟨(s,t,u),?_⟩; apply (crt k).injective; rw [rep,RingEquiv.apply_symm_apply]
    exact Prod.ext hu ht
  · rintro ⟨⟨s,t,u⟩,rfl⟩; apply (crt k).injective
    rw [map_pow,map_one,rep,RingEquiv.apply_symm_apply]
    exact Prod.ext ((dyRoots k _).mpr ⟨s,u,rfl⟩) ((fiveRoots k _).mpr ⟨t,rfl⟩)
private lemma inj (k : ℕ) : Function.Injective (rep k) := by
  rintro ⟨s,t,u⟩ ⟨S,T,U⟩ h; apply_fun crt k at h
  simp only [rep,RingEquiv.apply_symm_apply] at h; obtain ⟨a,b⟩ := Prod.mk.inj h
  have e4 : (4:ℕ) ∣ 2^(k+3) := Nat.pow_dvd_pow 2 (by omega : 2≤k+3)
  have e5 : 5 ∣ 5^(k+3) := dvd_pow_self 5 (by omega)
  have h4 := congrArg (ZMod.castHom e4 (ZMod 4)) a; have h5 := congrArg (ZMod.castHom e5 (ZMod 5)) b
  have zero : (2:ZMod 4)^(k+2)=0 := by rw [pow_add,show (2:ZMod 4)^2=0 by decide +kernel,mul_zero]
  simp only [dy,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,map_add,map_mul,map_pow,
    map_ofNat,map_intCast,zero,zero_mul,add_zero] at h4
  simp only [map_intCast] at h5
  obtain rfl : s=S := (by decide +kernel : ∀ a b, (sign a:ZMod 4)=sign b → a=b) _ _ h4
  obtain rfl : t=T := (by decide +kernel : ∀ a b, (sign a:ZMod 5)=sign b → a=b) _ _ h5
  have nz : (2:D k)^(k+2)≠0 := by
    intro hh
    have d : (2:ℕ)^(k+3) ∣ 2^(k+2) := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hh)
    have z := Nat.le_of_dvd (by positivity) d; rw [pow_succ 2 (k+2)] at z
    have positive : 0<(2:ℕ)^(k+2) := by positivity
    omega
  cases u <;> cases U <;> first | rfl | (simp [dy,digit] at a; contradiction)
/-- Reduction by one decimal place. -/
public def reduce (k : ℕ) : R (k+1) →+* R k := ZMod.castHom (Nat.pow_dvd_pow 10 (by omega)) _
private lemma reduced (k : ℕ) (s t u : Bool) : reduce k (rep (k+1) (s,t,u))=rep k (s,t,false) := by
  let d := ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : k+3≤k+1+3)) (D k)
  let v := ZMod.castHom (Nat.pow_dvd_pow 5 (by omega : k+3≤k+1+3)) (V k)
  apply (crt k).injective
  have fst := Subsingleton.elim (((RingHom.fst (D k) (V k)).comp (crt k).toRingHom).comp
    (reduce k)) (d.comp ((RingHom.fst _ _).comp (crt (k+1)).toRingHom))
  have snd := Subsingleton.elim (((RingHom.snd (D k) (V k)).comp (crt k).toRingHom).comp
    (reduce k)) (v.comp ((RingHom.snd _ _).comp (crt (k+1)).toRingHom))
  let x := rep (k+1) (s,t,u); have e := DFunLike.congr_fun fst x; have f := DFunLike.congr_fun snd x
  change ((crt k) (reduce k x)).1=d (((crt (k+1)) x).1) at e
  change ((crt k) (reduce k x)).2=v (((crt (k+1)) x).2) at f
  dsimp only [x] at e f
  simp only [rep,RingEquiv.apply_symm_apply,dy,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,map_add,map_mul,map_pow,map_intCast,map_ofNat] at e f ⊢
  have zero : (2:D k)^(k+1+2)=0 := by exact_mod_cast (ZMod.natCast_self (2^(k+3)))
  rw [zero,zero_mul,add_zero] at e; exact Prod.ext (by simpa [digit] using e) f
private lemma lifts (k : ℕ) (v : Code) (y : R (k + 1)) : y ^ 2 = 1 ∧ reduce k y = rep k v ↔
    v.2.2=false ∧ (y=rep (k+1) (v.1,v.2.1,false) ∨ y=rep (k+1) (v.1,v.2.1,true)) := by
  obtain ⟨s,t,u⟩ := v; constructor
  · rintro ⟨hy,he⟩; obtain ⟨⟨a,b,c⟩,rfl⟩ := (allRoots _ _).mp hy; rw [reduced] at he
    have eq := inj k he; cases eq; cases c <;> simp
  · rintro ⟨h,rfl|rfl⟩ <;> cases u <;> simp_all [allRoots,reduced]
public def stable (k : ℕ) : Finset (R k) := Finset.univ.image (fun st : Bool×Bool => rep k
    (st.1,st.2,false))
public def transient (k : ℕ) : Finset (R k) := Finset.univ.image (fun st : Bool×Bool => rep k
    (st.1,st.2,true))
end DecimalLifts
open DecimalLifts

/-- **The eight square roots of one and their lifts at twenty decimal places.**
For n≥3, x²=1 modulo 10ⁿ has eight roots. Modulo 5ⁿ the sign is ±1; modulo 2ⁿ it is ±1,
possibly shifted by 2ⁿ⁻¹. These three independent choices give distinct roots. Only the four
unshifted choices lift to the next decimal place. Each has exactly two lifts, one unshifted
and one shifted, so exactly one of them can lift again.

At n=20 the four surviving residues are 1,15487480163574218751,84512519836425781249 and
99999999999999999999. The other four are 34512519836425781249,49999999999999999999,
50000000000000000001 and 65487480163574218751. The complementary idempotents modulo 10²⁰
are e=92256259918212890625 and 1−e=7743740081787109376, with e≡1 modulo 2²⁰ and e≡0
modulo 5²⁰. The mixed sign 2e−1 thus ends in Gauss’s nine digits 425781249. All assertions
concern finite rings and their reduction maps.

Source: F. Lemmermeyer, *Gauss and p-adic numbers*,
[§4, pp. 9–12](https://arxiv.org/pdf/2510.11559#page=10). The finite lifting multiplicities follow by separating the two prime powers. -/
public theorem the_eight_square_roots_of_one_and_their_lifts_at_twenty_decimal_places :
    (∀ k,Function.Injective (rep k)) ∧ (∀ k,∀ x : R k,x^2=1 ↔ ∃ b,x=rep k b) ∧
    (∀ k (v : Code) (y : R (k+1)),y^2=1 ∧ reduce k y=rep k v ↔ v.2.2=false ∧ (y=rep (k+1)
      (v.1,v.2.1,false) ∨ y=rep (k+1) (v.1,v.2.1,true))) ∧
    stable 17={1,15487480163574218751,84512519836425781249,99999999999999999999} ∧
    transient 17={34512519836425781249,49999999999999999999,50000000000000000001,
      65487480163574218751} ∧
    (let e : R 17 := 92256259918212890625; e^2=e ∧ 1-e=7743740081787109376 ∧
      2*e-1=84512519836425781249) :=
  ⟨inj,allRoots,lifts,by decide +kernel,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
