/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElevenPeriods
private local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
public abbrev R := ZMod (11^8)
public def red : R →+* ZMod 11 := ZMod.castHom (by decide : 11 ∣ 11^8) _
/-- The four primitive fifth roots in increasing order of their residues modulo eleven. -/
public def z : Fin 4 → R := ![174625993,15659054,205122373,33310341]
public def a (x : R) := x+x^4
public def b (x : R) := x^2+x^3
public def g (x : R) := a x-b x
private lemma unit {x : R} (h : red x ≠ 0) : IsUnit x := by
  rw [←ZMod.natCast_zmod_val x] at h ⊢; rw [map_natCast] at h
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 11) (by decide : 0<8)).mpr
    (fun k => h ((ZMod.natCast_eq_zero_iff ..).mpr k))
private lemma uniq {x y : R} (h : x ^ 5 = 1) (k : y ^ 5 = 1) (e : red x = red y) : x = y := by
  let s := x^4+x^3*y+x^2*y^2+x*y^3+y^4
  have hy : red y≠0 := by
    intro v; have m := congrArg red k; rw [map_pow,map_one,v,zero_pow (by decide)] at m
    exact (by decide +kernel : (0:ZMod 11)≠1) m
  have w : red s=5*(red y)^4 := by simp only [s,map_add,map_mul,map_pow,e]; ring
  have nz : red s≠0 := w ▸ mul_ne_zero (by decide +kernel) (pow_ne_zero _ hy)
  have E : (x-y)*s=0 := by dsimp [s]; linear_combination h-k
  exact sub_eq_zero.mp ((unit nz).mul_left_eq_zero.mp E)
private lemma roots (x : R) : x^5=1 ∧ x≠1 ↔ ∃ i,x=z i := by
  have facts : ∀ i : Fin 4,(z i)^5=1 ∧ z i≠1 := by decide +kernel
  constructor
  · rintro ⟨h,ne⟩; have e : (red x)^5=1 := by rw [←map_pow,h,map_one]
    have small : ∀ y : ZMod 11,y^5=1 → y=1 ∨ ∃ i : Fin 4,y=red (z i) := by decide +kernel
    rcases small _ e with k|⟨i,k⟩
    · exact (ne (uniq h (by simp : (1:R)^5=1) (by simpa using k))).elim
    · exact ⟨i,uniq h (facts i).1 k⟩
  · rintro ⟨i,rfl⟩; exact facts i
private lemma periodRoots (x : R) : x^2+x-1=0 ↔ x=190285047 ∨ x=24073833 := by
  let a : R := 190285047; let b : R := 24073833
  have ab : a+b= -1 ∧ a*b= -1 := by decide +kernel
  have e : (x-a)*(x-b)=x^2+x-1 := by linear_combination -x*ab.1+ab.2
  change _ ↔ x=a ∨ x=b; rw [←e]; constructor
  · intro h; by_cases k : red x=red a
    · left; apply sub_eq_zero.mp; apply (unit (x:=x-b) ?_).mul_left_eq_zero.mp h
      rw [map_sub,k]; decide +kernel
    · have u : IsUnit (x-a) := unit (by rw [map_sub]; exact sub_ne_zero.mpr k)
      exact Or.inr (sub_eq_zero.mp (u.mul_right_eq_zero.mp h))
  · rintro (rfl|rfl) <;> simp
private lemma squares (x : R) : x^2=5 ↔ x=166211214 ∨ x=48147667 := by
  let a : R := 166211214; let b : R := 48147667
  have ab : a+b=0 ∧ a*b= -5 := by decide +kernel
  have e : (x-a)*(x-b)=x^2-5 := by linear_combination -x*ab.1+ab.2
  change _ ↔ x=a ∨ x=b; rw [←sub_eq_zero,←e]; constructor
  · intro h; by_cases k : red x=red a
    · left; apply sub_eq_zero.mp; apply (unit (x:=x-b) ?_).mul_left_eq_zero.mp h
      rw [map_sub,k]; decide +kernel
    · have u : IsUnit (x-a) := unit (by rw [map_sub]; exact sub_ne_zero.mpr k)
      exact Or.inr (sub_eq_zero.mp (u.mul_right_eq_zero.mp h))
  · rintro (rfl|rfl) <;> simp
end ElevenPeriods
open ElevenPeriods

/-- **Fifth-root periods and both square roots of five modulo the eighth power of eleven.**
Modulo M=11⁸=214358881 the four nonidentity fifth roots z, reducing respectively to 3,4,5,9
modulo eleven, are 174625993,15659054,205122373,33310341. Put a=z+z⁴, b=z²+z³ and g=a−b.
For the first two roots (a,b)=(190285047,24073833); for the last two these are exchanged.
Inverting z preserves the two periods, whereas squaring z exchanges them. These are exactly
the roots of T²+T−1, and g takes both square roots of 5, each twice. The root for z≡3,4 is
166211214=4+4·11+10·11²+4·11³+9·11⁵+5·11⁶+8·11⁷; its negative is 48147667 modulo M.
The signs refer to the fifth roots in this finite ring, not to a choice of real square root.

Source: F. Lemmermeyer, *Gauss and p-adic numbers*,
[§3, pp. 7–9](https://arxiv.org/pdf/2510.11559#page=8). The periods are computed at precision 11⁸. -/
public theorem fifth_root_periods_and_both_square_roots_of_five_modulo_the_eighth_power_of_eleven :
    (∀ x : R,x^5=1 ∧ x≠1 ↔ ∃ i,x=z i) ∧ (∀ x : R,x^2+x-1=0 ↔ x=190285047 ∨ x=24073833) ∧
    (∀ x : R,x^2=5 ↔ x=166211214 ∨ x=48147667) ∧ Function.Injective z ∧
    (∀ i : Fin 4,red (z i)=![3,4,5,9] i ∧ a (z i)=![190285047,190285047,24073833,24073833] i ∧
      b (z i)=![24073833,24073833,190285047,190285047] i ∧
      g (z i)=![166211214,166211214,48147667,48147667] i ∧ a (z i^4)=a (z i) ∧ a (z i^2)=b
        (z i)) := by
  refine ⟨roots,periodRoots,squares,?_,by decide +kernel⟩
  intro i j e; exact (by decide +kernel : ∀ i j : Fin 4,z i=z j → i=j) i j e
end MetaMathlibExt
