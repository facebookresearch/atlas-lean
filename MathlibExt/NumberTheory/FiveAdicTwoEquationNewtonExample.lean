/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A coupled two-variable Newton calculation over the five-adic integers -/

namespace MetaMathlibExt
open PadicInt Polynomial

local instance fateneInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev O := ℤ_[5]
private abbrev N {R : Type*} [CommRing R] (y : R) := 1-6*y^3-5*y
private abbrev D {R : Type*} [CommRing R] (y : R) := y^2+y-5
private abbrev P {R : Type*} [CommRing R] (y : R) := (N y)^2+y*(N y)*(D y)+5*(D y)^2

private lemma res (x : O) : toZMod x=0 ↔ ‖x‖<1 := by
  rw [← RingHom.mem_ker,ker_toZMod,maximalIdeal_eq_span_p,Ideal.mem_span_singleton,
    norm_lt_one_iff_dvd]

private lemma simple : ∃! z : O × O, z.1^3+z.1*z.2+6*z.2^3-1=0 ∧
    z.1^2*z.2+z.1*z.2^2+5*z.2=0 ∧ toZMod z.1=0 ∧ toZMod z.2=1 := by
  let G := P (X : ℤ[X])
  have E (y : O) : G.aeval y=P y := by simp [G,P,N,D,map_ofNat]
  have ed : G.derivative.aeval (1:O)=439 := by
    norm_num [G,P,N,D,map_ofNat,derivative_mul,derivative_pow]
  have dnorm : ‖(439:O)‖=1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 439)
  have gnorm : ‖P (1:O)‖<1 := (res _).mp (by norm_num [P,N,D,map_ofNat]; decide +kernel)
  obtain ⟨y,Y,L,_,unique⟩ := hensels_lemma (F:=G) (a:=1) (by rw [E,ed,dnorm,one_pow]; exact gnorm)
  rw [E] at Y; rw [ed,dnorm] at L unique
  have y1 : toZMod y=1 := by have H := (res _).mpr L; rwa [map_sub,map_one,sub_eq_zero] at H
  have unit {b : O} (B : toZMod b ≠ 0) : IsUnit b := by
    apply PadicInt.isUnit_iff.mpr; apply le_antisymm (norm_le_one _)
    exact le_of_not_gt (mt (res _).mpr B)
  have du : IsUnit (D y) := unit (by
    simp only [D,map_sub,map_add,map_pow,map_ofNat,y1]; decide +kernel)
  obtain ⟨d,hd⟩ := du
  let x := N y * (↑d⁻¹ : O)
  have xd : x*D y=N y := by dsimp [x]; rw [← hd,mul_assoc,d.inv_mul,mul_one]
  have dn : D y ≠ 0 := hd ▸ d.ne_zero
  have Q (x y : O) (h : x*D y=N y) (p : P y=0) (ne : D y≠0) : x^2+x*y+5=0 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 ne) : ∀ {a b : O}, D y^2*a=D y^2*b → a=b)
    dsimp [P] at p; linear_combination (x*D y+N y+y*D y)*h+p
  have q := Q x y xd Y dn
  have f0 : x^3+x*y+6*y^3-1=0 := by dsimp [D,N] at xd; linear_combination (x-y)*q+xd
  have x0 := congrArg toZMod xd
  simp only [D,N,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,y1] at x0
  have xx : toZMod x=0 := (show ∀ a : ZMod 5, a*(1^2+1-5)=1-6*1^3-5*1 → a=0 by decide) _ x0
  refine ⟨(x,y),⟨f0,by change x^2*y+x*y^2+5*y=0; linear_combination y*q,xx,y1⟩,?_⟩
  rintro ⟨a,b⟩ ⟨f,g,_,B⟩; change a^3+a*b+6*b^3-1=0 at f; change a^2*b+a*b^2+5*b=0 at g
  change toZMod b=1 at B
  have bn : b≠0 := by intro hz; rw [hz,map_zero] at B; exact zero_ne_one B
  have q' : a^2+a*b+5=0 :=
    (mul_eq_zero.mp (show b*(a^2+a*b+5)=0 by linear_combination g)).resolve_left bn
  have ab : a*D b=N b := by dsimp [D,N]; linear_combination f-(a-b)*q'
  have Z : P b=0 := by dsimp [P]; linear_combination (D b)^2*q'-(a*D b+N b+b*D b)*ab
  have by' := unique b (by rwa [E]) ((res _).mp (by rw [map_sub,map_one,B,sub_self]))
  subst b; exact Prod.ext (mul_right_cancel₀ dn (ab.trans xd.symm)) rfl

private def step (z : ℚ × ℚ) : ℚ × ℚ :=
  let (x,y) := z
  let f := x^3+x*y+6*y^3-1; let g := x^2*y+x*y^2+5*y
  let a := 3*x^2+y; let b := x+18*y^2; let c := 2*x*y+y^2; let d := x^2+2*x*y+5
  let δ := a*d-b*c
  (x-(d*f-b*g)/δ, y-(a*g-c*f)/δ)

private lemma component (z : ℚ) (k : ℕ) (hn : ¬ (5 : ℤ) ∣ (z / 5^k).num)
    (hd : ¬5 ∣ (z / 5^k).den) : padicNorm 5 z=(1/5:ℚ)^k := by
  let u := z/5^k
  have un : padicNorm 5 u=1 := by
    calc padicNorm 5 u = padicNorm 5 ((u.num:ℚ)/u.den) := congrArg _ (Rat.num_div_den u).symm
         _ = 1 := by rw [padicNorm.div,(padicNorm.int_eq_one_iff _).mpr hn,
                       (padicNorm.nat_eq_one_iff _).mpr hd]; norm_num
  have five : padicNorm 5 5=1/5 := by simpa using padicNorm.padicNorm_p (p:=5) (by decide)
  have pw (j : ℕ) : padicNorm 5 ((5:ℚ)^j)=(1/5)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,padicNorm.mul,ih,five,pow_succ]
  rw [show z=u*5^k by dsimp [u]; field_simp,padicNorm.mul,un,one_mul,pw]

/-- **A coupled system has a unique five-adic lift and four computed Newton steps.**
The equations $x^3+xy+6y^3-1=x^2y+xy^2+5y=0$ have a unique solution reducing to $(0,1)$.
Starting there, the rational Newton iterates begin $(-5,1)$ and $(-5360/1637,862/1637)$.
The maximum coordinate absolute values of the first four corrections are $5^{-1},5^{-2}$,
$5^{-4},5^{-8}$.

Source: K. Conrad, [*A multivariable Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/multivarhensel.pdf),
Example 3.4, pp. 3–4. -/
public theorem five_adic_two_equation_newton_example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∃! z : ℤ_[5] × ℤ_[5], z.1 ^ 3 + z.1 * z.2 + 6 * z.2 ^ 3 - 1 = 0 ∧
      z.1 ^ 2 * z.2 + z.1 * z.2 ^ 2 + 5 * z.2 = 0 ∧ toZMod z.1 = 0 ∧ toZMod z.2 = 1) ∧
    let next (z : ℚ × ℚ) := let (x, y) := z
      let f := x ^ 3 + x * y + 6 * y ^ 3 - 1; let g := x ^ 2 * y + x * y ^ 2 + 5 * y
      let a := 3 * x ^ 2 + y; let b := x + 18 * y ^ 2
      let c := 2 * x * y + y ^ 2; let d := x ^ 2 + 2 * x * y + 5
      (x - (d*f-b*g)/(a*d-b*c), y - (a*g-c*f)/(a*d-b*c))
    let z (i : ℕ) := next^[i] (0, 1)
    z 1 = (-5, 1) ∧ z 2 = (-5360 / 1637, 862 / 1637) ∧ ∀ i : Fin 4,
      max (padicNorm 5 ((z (i.val + 1)).1 - (z i.val).1))
        (padicNorm 5 ((z (i.val + 1)).2 - (z i.val).2)) = (1 / 5 : ℚ) ^ (2 ^ i.val) := by
  let z (i : ℕ) := step^[i] (0,1)
  refine ⟨simple,by decide +kernel,by decide +kernel,?_⟩
  intro i; change max (padicNorm 5 ((z (i.val+1)).1-(z i.val).1))
    (padicNorm 5 ((z (i.val+1)).2-(z i.val).2)) = _
  have fst : ∀ j : Fin 4, let a := ((z (j.val+1)).1-(z j.val).1)/5^(2^j.val)
      ¬ (5:ℤ) ∣ a.num ∧ ¬5 ∣ a.den := by decide +kernel
  have snd : ∀ j : Fin 4, j≠0 → let a := ((z (j.val+1)).2-(z j.val).2)/5^(2^j.val)
      ¬ (5:ℤ) ∣ a.num ∧ ¬5 ∣ a.den := by decide +kernel
  rw [component _ _ (fst i).1 (fst i).2]
  by_cases I : i=0
  · subst i; rw [show (z ((0:Fin 4).val+1)).2-(z (0:Fin 4).val).2=0 by decide +kernel]
    rw [padicNorm.zero]; decide +kernel
  · rw [component _ _ (snd i I).1 (snd i I).2,max_self]

end MetaMathlibExt
