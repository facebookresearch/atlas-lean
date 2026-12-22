/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FifthRootTest

private lemma fiveRoots {p : ℕ} [hp : Fact p.Prime] :
    (∃ z : ZMod p,z^5=1 ∧ z≠1) ↔ p%5=1 := by
  let primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : Fintype.card (ZMod p)ˣ=p-1 := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  have pp := hp.out.pos
  constructor
  · rintro ⟨z,h,ne⟩; have nz : z≠0 := by rintro rfl; norm_num at h
    let u := Units.mk0 z nz
    have o : orderOf u=5 :=
      orderOf_eq_prime (by apply Units.ext; exact h)
        (fun eq => ne (congrArg Units.val eq))
    have dv : 5∣p-1 := by rw [←hc,←o]; exact orderOf_dvd_card
    omega
  · intro e; obtain ⟨u,ho⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 5 (by rw [hc]; omega)
    exact ⟨u.val,congrArg Units.val (ho ▸ pow_orderOf_eq_one u),fun ne => by
      have h₁ : u=1 := Units.ext ne; rw [h₁,orderOf_one] at ho; omega⟩
private lemma quad {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5)
    (s : ZMod p) (hs : s ^ 2 = 5) :
    IsSquare (-5+2*s) ↔ p%5=1 := by
  have two : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0; rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun d => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp d)
  have five : (5:ZMod p)≠0 := by
    change ((5:ℕ):ZMod p)≠0; rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun d => h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp d)
  let t := (s-1)/2
  have ts : 2*t=s-1 := by dsimp [t]; field_simp
  have eq : t^2+t-1=0 := by dsimp [t]; field_simp; linear_combination hs
  have tn : t≠0 := by rintro h; simp [h] at eq
  have id : t^4*(t^2-4)= -5+2*s := by
    linear_combination (t^4-t^3-2*t^2+t-3)*eq+2*ts
  have issq : IsSquare (-5+2*s) ↔ ∃ d : ZMod p,d^2=t^2-4 := by
    constructor
    · rintro ⟨u,hu⟩; use u/t^2; field_simp; linear_combination -hu-id
    · rintro ⟨d,hd⟩; use t^2*d; linear_combination -id-t^4*hd
  have droot : (∃ d : ZMod p,d^2=t^2-4) ↔ ∃ z : ZMod p,z^2-t*z+1=0 := by
    constructor
    · rintro ⟨d,hd⟩; use (t+d)/2; field_simp; linear_combination hd
    · rintro ⟨z,hz⟩; exact ⟨2*z-t,by linear_combination 4*hz⟩
  rw [issq,droot,←fiveRoots]; constructor
  · rintro ⟨z,hz⟩; refine ⟨z,?_,?_⟩
    · linear_combination (z-1)*(z^2+(1+t)*z+1)*hz+(z-1)*z^2*eq
    · rintro rfl; have ht : t=2 := by linear_combination -hz
      rw [ht] at eq; exact five (by linear_combination eq)
  · rintro ⟨z,hz,ne⟩
    have cyc : z^4+z^3+z^2+z+1=0 := by
      have h : (z-1)*(z^4+z^3+z^2+z+1)=0 := by linear_combination hz
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
    have h : (z^2-t*z+1)*(z^2+(1+t)*z+1)=0 := by linear_combination cyc-z^2*eq
    rcases mul_eq_zero.mp h with h|h
    · exact ⟨z,h⟩
    · exact ⟨z^2,by linear_combination (z^2-(1+t)*z+1)*h+z^2*eq⟩
private lemma nonzero {p : ℕ} [hp : Fact p.Prime] (h5 : p ≠ 5) (s : ZMod p) (hs : s ^ 2 = 5) :
    -5+2*s≠0 := by
  have five : (5:ZMod p)≠0 := by
    change ((5:ℕ):ZMod p)≠0; rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun d => h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp d)
  intro h; exact five (by linear_combination -(2*s+5)*h+4*hs)

end FifthRootTest

open FifthRootTest in
/-- **The conductor five quartic residue test from a square root of five.**
Let p be an odd prime other than five, and s either square root of five modulo p. Then −5+2s
is nonzero. It is a square modulo p exactly when p is a fourth power modulo five, equivalently
when p is one modulo five. Thus the Legendre symbol of −5+2s is the rational quartic symbol
of p modulo five on its quadratic-residue domain. The square test succeeds at 11 and fails at 19.

Source: Franz Lemmermeyer, *Rational Quartic Reciprocity*, [Theorem 1, pp. 1–2](https://arxiv.org/pdf/1310.6591#page=1).
This specializes the theorem to m=5, A=−5, B=2, C=1; the proof uses primitive fifth roots. -/
public theorem the_conductor_five_quartic_residue_test_from_a_square_root_of_five :
    (∀ (p : ℕ) [Fact p.Prime],p≠2 → p≠5 → ∀ s : ZMod p,s^2=5 →
      IsSquare (p:ZMod 5) ∧ -5+2*s≠0 ∧ (IsSquare (-5+2*s) ↔ p%5=1) ∧
      (IsSquare (-5+2*s) ↔ ∃ a : ZMod 5,a^4=(p:ZMod 5)) ∧
      legendreSym p ((-5+2*s).val:ℤ)=(if p%5=1 then 1 else -1)) ∧
    (∀ s : ZMod 11,s^2=5 → IsSquare (-5+2*s)) ∧ (∀ s : ZMod 19,s^2=5 → ¬IsSquare (-5+2*s)) := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro p hp h2 h5 s hs; have q := quad h2 h5 s hs
  have nz := nonzero h5 s hs
  have z : (p:ZMod 5)≠0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr
    (fun dv => h5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp.out).mp dv).symm)
  have eq : (p:ZMod 5)=1 ↔ p%5=1  := by
    rw [←(ZMod.val_injective 5).eq_iff,ZMod.val_natCast]; rfl
  have quart := (by decide +kernel : ∀ x : ZMod 5,x≠0 → (x=1 ↔ ∃ a : ZMod 5,a^4=x)) _ z
  let primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pres : IsSquare (p:ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide) h2).mpr
       ⟨s,by simpa [sq] using hs.symm⟩
  refine ⟨pres,nz,q,q.trans (eq.symm.trans quart),?_⟩
  let a := -5+2*s; have cast : (((a.val:ℤ):ZMod p))=a := by simp
  by_cases h : p%5=1
  · rw [ite_eq_left h]
    exact (legendreSym.eq_one_iff p (cast ▸ nz)).mpr (cast.symm ▸ q.mpr h)
  · rw [ite_eq_right h]
    apply (legendreSym.eq_neg_one_iff p).mpr
    rw [cast]; exact fun k => h (q.mp k)

end MetaMathlibExt
