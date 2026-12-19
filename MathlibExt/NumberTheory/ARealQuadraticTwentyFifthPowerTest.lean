/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CBMSLocalPrimes
open scoped QuadraticAlgebra
public abbrev K (p : ℕ) := QuadraticAlgebra (ZMod p) 170 0
public def eps (p : ℕ) : K p := ⟨13,1⟩
public def inert (p : ℕ) := ∀ x : ZMod p, x^2≠170
public def powerTest (p : ℕ) := ∃ t : K p, t^25=eps p
public noncomputable def ap (p : ℕ) : ℤ := (p:ℤ) - (Nat.card {z : ZMod p × ZMod p //
    z.2^2+z.2=z.1^3-z.1} : ℤ)
public def first (p : ℕ) := p.Prime ∧ ¬p∣2*37*170*5 ∧ p%25=24 ∧ inert p
public def localTests (p : ℕ) := first p ∧ (5:ℤ)∣ap p ∧ ¬(25:ℤ)∣ap p ∧ powerTest p
private def fp {A : Type*} [Monoid A] (a : A) : ℕ → A
  | 0 => 1
  | n+1 => let b:=fp a ((n+1)/2); if (n+1)%2=0 then b*b else b*b*a
private lemma fp_eq {A : Type*} [Monoid A] (a : A) (n : ℕ) : fp a n=a^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [fp]
    | succ n =>
      rw [fp,ih _ (by omega)]; split <;> rename_i hp
      · rw [←pow_add]; congr 1; omega
      · rw [←pow_add,←pow_succ]; congr 1; omega
private def chi {p : ℕ} [Fact p.Prime] (x : ZMod p) : ℤ :=
  if x=0 then 0 else if fp x (p/2)=1 then 1 else -1
private lemma chi_eq {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : ZMod p) :
    chi x=legendreSym p x.val := by
  have xx : (((x.val:ℕ):ℤ):ZMod p)=x := by simp
  have e := legendreSym.eq_pow p (x.val:ℤ); rw [xx] at e
  unfold chi; rw [fp_eq]; split <;> rename_i h
  · exact ((legendreSym.eq_zero_iff ..).mpr (xx.trans h)).symm
  rcases legendreSym.eq_one_or_neg_one p (fun z => h (xx.symm.trans z)) with c|c
  · rw [c] at e ⊢; simp only [Int.cast_one] at e; simp [e.symm]
  · rw [c] at e ⊢; have ne : (-1:ZMod p)≠1 := by
      intro h; have hh : (2:ZMod p)=0 := by linear_combination -h
      have dv : p∣2 := (ZMod.natCast_eq_zero_iff ..).mp hh
      have := Nat.le_of_dvd (by decide : 0<2) dv; omega
    simp [←e,ne]
private def expr {p : ℕ} (x : ZMod p) := 4*(x^3-x)+1
private lemma fibers {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : ZMod p) :
    (Nat.card {y : ZMod p // y^2+y=x^3-x} : ℤ)=chi (expr x)+1 := by
  classical
  have two : (2:ZMod p)≠0 := by
    intro h; have hd : p∣2 := (ZMod.natCast_eq_zero_iff ..).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  let eqv : {y : ZMod p // y^2+y=x^3-x} ≃ {z : ZMod p // z^2=expr x} := {
    toFun:=fun y => ⟨2*y.1+1,by unfold expr; linear_combination 4*y.2⟩
    invFun:=fun z => ⟨(z.1-1)/2,by field_simp; unfold expr at *; linear_combination z.2⟩
    left_inv:=fun y => Subtype.ext (by dsimp; field_simp; ring)
    right_inv:=fun y => Subtype.ext (by dsimp; field_simp; ring) }
  rw [Nat.card_congr eqv,chi_eq hp]
  have r := legendreSym.card_sqrts p (by omega) (expr x).val
  simpa [Nat.card_eq_fintype_card,Fintype.card_subtype] using r
private def fsum (p : ℕ) [Fact p.Prime] := ∑ x : ZMod p, chi (expr x)
private lemma traceEq {p : ℕ} [Fact p.Prime] (hp : 2 < p) : ap p = -fsum p := by
  classical
  let eqv : {z : ZMod p×ZMod p // z.2^2+z.2=z.1^3-z.1} ≃
      (x : ZMod p) × {y : ZMod p // y^2+y=x^3-x} := {
    toFun:=fun z => ⟨z.1.1,z.1.2,z.2⟩
    invFun:=fun ⟨x,y⟩ => ⟨(x,y.1),y.2⟩
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl }
  rw [ap,Nat.card_congr eqv,Nat.card_sigma,Nat.cast_sum]; unfold fsum
  simp_rw [fibers hp]; simp [Finset.sum_add_distrib,ZMod.card]
private lemma powNo {p : ℕ} [Fact p.Prime] (hi : inert p) (nz : eps p ≠ 0)
    (hd : 25 * ((p * p - 1) / 25) = p * p - 1)
      (h : fp (eps p) ((p * p - 1) / 25) ≠ 1) : ¬powerTest p := by
  let irred : Fact (∀ r:ZMod p,r^2≠170+0*r) := ⟨by simpa [inert] using hi⟩
  let ft : Fintype (K p) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
  have cnt : Fintype.card (K p)=p*p := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _),Fintype.card_prod,ZMod.card]
  rintro ⟨r,hr⟩; have rn : r≠0 := by rintro rfl; exact nz (hr.symm.trans (by simp))
  have z:=FiniteField.pow_card_sub_one_eq_one r rn; rw [cnt] at z
  apply h; rw [fp_eq,←hr,←pow_mul,hd]; exact z
public def ten : Fin 10 → ℕ := ![149,199,349,449,1049,1399,1549,1699,1999,2099]
public def traces : Fin 10 → ℤ := ![-5,2,6,36,-4,-25,-14,65,39,-55]
private lemma small {p : ℕ} (hp : p ≤ 2500) (pr : p.Prime) (hc : p % 25 = 24) : p = 149 ∨ p = 199 ∨
    p=349 ∨ p=449 ∨ p=499 ∨ p=599 ∨ p=1049 ∨ p=1249 ∨ p=1399 ∨ p=1499 ∨ p=1549 ∨ p=1699 ∨
      p=1949 ∨ p=1999 ∨ p=2099 ∨ p=2399 := by
  have k : p/25<100 := by omega
  let i : Fin 100 := ⟨p/25,k⟩
  have eq : p=25*i.val+24 := by dsimp [i]; omega
  revert pr; rw [eq]
  exact (by decide +kernel : ∀ i : Fin 100,(25*i.val+24).Prime → 25*i.val+24=149 ∨
    25*i.val+24=199 ∨ 25*i.val+24=349 ∨ 25*i.val+24=449 ∨ 25*i.val+24=499 ∨ 25*i.val+24=599 ∨
      25*i.val+24=1049 ∨ 25*i.val+24=1249 ∨ 25*i.val+24=1399 ∨ 25*i.val+24=1499 ∨
        25*i.val+24=1549 ∨ 25*i.val+24=1699 ∨ 25*i.val+24=1949 ∨ 25*i.val+24=1999 ∨
        25*i.val+24=2099 ∨ 25*i.val+24=2399) i
private instance pr149 : Fact (Nat.Prime 149) := ⟨by decide +kernel⟩
private lemma in149 : inert 149 := by unfold inert; decide +kernel
private lemma at149 : ap 149=-5 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no149 : ¬powerTest 149 := powNo in149 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr199 : Fact (Nat.Prime 199) := ⟨by decide +kernel⟩
private lemma in199 : inert 199 := by unfold inert; decide +kernel
private lemma at199 : ap 199=2 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no199 : ¬powerTest 199 := powNo in199 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr349 : Fact (Nat.Prime 349) := ⟨by decide +kernel⟩
private lemma in349 : inert 349 := by unfold inert; decide +kernel
private lemma at349 : ap 349=6 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no349 : ¬powerTest 349 := powNo in349 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr449 : Fact (Nat.Prime 449) := ⟨by decide +kernel⟩
private lemma in449 : inert 449 := by unfold inert; decide +kernel
private lemma at449 : ap 449=36 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no449 : ¬powerTest 449 := powNo in449 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr1049 : Fact (Nat.Prime 1049) := ⟨by decide +kernel⟩
private lemma in1049 : inert 1049 := by unfold inert; decide +kernel
private lemma at1049 : ap 1049=-4 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no1049 : ¬powerTest 1049 := powNo in1049 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr1399 : Fact (Nat.Prime 1399) := ⟨by decide +kernel⟩
private lemma in1399 : inert 1399 := by unfold inert; decide +kernel
private lemma at1399 : ap 1399=-25 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no1399 : ¬powerTest 1399 := powNo in1399 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr1549 : Fact (Nat.Prime 1549) := ⟨by decide +kernel⟩
private lemma in1549 : inert 1549 := by unfold inert; decide +kernel
private lemma at1549 : ap 1549=-14 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no1549 : ¬powerTest 1549 := powNo in1549 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr1699 : Fact (Nat.Prime 1699) := ⟨by decide +kernel⟩
private lemma in1699 : inert 1699 := by unfold inert; decide +kernel
private lemma at1699 : ap 1699=65 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no1699 : ¬powerTest 1699 := powNo in1699 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr1999 : Fact (Nat.Prime 1999) := ⟨by decide +kernel⟩
private lemma in1999 : inert 1999 := by unfold inert; decide +kernel
private lemma at1999 : ap 1999=39 := (traceEq (by decide)).trans (by decide +kernel)
private lemma no1999 : ¬powerTest 1999 := powNo in1999 (by decide +kernel) (by decide)
    (by decide +kernel)
private instance pr2099 : Fact (Nat.Prime 2099) := ⟨by decide +kernel⟩
private lemma in2099 : inert 2099 := by unfold inert; decide +kernel
private lemma at2099 : ap 2099=-55 := (traceEq (by decide)).trans (by decide +kernel)
private lemma at2099yes : powerTest 2099 := ⟨eps 2099, by decide +kernel⟩
private lemma coverage (p : ℕ) (hp : p ≤ 2500) : first p ↔ ∃ j, ten j = p := by
  constructor
  · rintro ⟨pr,_,hc,h⟩
    rcases small hp pr hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact (h 121 (by decide +kernel)).elim
    · exact (h 295 (by decide +kernel)).elim
    · exact ⟨4,rfl⟩
    · exact (h 328 (by decide +kernel)).elim
    · exact ⟨5,rfl⟩
    · exact (h 468 (by decide +kernel)).elim
    · exact ⟨6,rfl⟩
    · exact ⟨7,rfl⟩
    · exact (h 147 (by decide +kernel)).elim
    · exact ⟨8,rfl⟩
    · exact ⟨9,rfl⟩
    · exact (h 410 (by decide +kernel)).elim
  · rintro ⟨j,rfl⟩; fin_cases j
    · change first 149; exact ⟨pr149.out,by decide +kernel,by decide,in149⟩
    · change first 199; exact ⟨pr199.out,by decide +kernel,by decide,in199⟩
    · change first 349; exact ⟨pr349.out,by decide +kernel,by decide,in349⟩
    · change first 449; exact ⟨pr449.out,by decide +kernel,by decide,in449⟩
    · change first 1049; exact ⟨pr1049.out,by decide +kernel,by decide,in1049⟩
    · change first 1399; exact ⟨pr1399.out,by decide +kernel,by decide,in1399⟩
    · change first 1549; exact ⟨pr1549.out,by decide +kernel,by decide,in1549⟩
    · change first 1699; exact ⟨pr1699.out,by decide +kernel,by decide,in1699⟩
    · change first 1999; exact ⟨pr1999.out,by decide +kernel,by decide,in1999⟩
    · change first 2099; exact ⟨pr2099.out,by decide +kernel,by decide,in2099⟩
private lemma allTr (j : Fin 10) : ap (ten j)=traces j := by
  fin_cases j
  · exact at149
  · exact at199
  · exact at349
  · exact at449
  · exact at1049
  · exact at1399
  · exact at1549
  · exact at1699
  · exact at1999
  · exact at2099
private lemma powers (j : Fin 10) : powerTest (ten j) ↔ j=9 := by
  fin_cases j
  · exact iff_of_false no149 (by decide)
  · exact iff_of_false no199 (by decide)
  · exact iff_of_false no349 (by decide)
  · exact iff_of_false no449 (by decide)
  · exact iff_of_false no1049 (by decide)
  · exact iff_of_false no1399 (by decide)
  · exact iff_of_false no1549 (by decide)
  · exact iff_of_false no1699 (by decide)
  · exact iff_of_false no1999 (by decide)
  · exact iff_of_true at2099yes rfl
private lemma uniquePrime (p : ℕ) (hp : p ≤ 2500) : localTests p ↔ p = 2099 := by
  constructor
  · rintro ⟨h,_,_,hw⟩; obtain ⟨j,rfl⟩:=(coverage _ hp).mp h
    obtain rfl:=(powers j).mp hw; rfl
  · rintro rfl; refine ⟨(coverage _ hp).mpr ⟨9,rfl⟩,?_,?_,at2099yes⟩ <;> rw [at2099] <;> decide
end CBMSLocalPrimes
open CBMSLocalPrimes

/-- **A twenty-fifth-power condition for the conductor-thirty-seven curve.**
For $E:y^2+y=x^3-x$, $K=\mathbb Q(\sqrt{170})$, and $p=5$, exactly one prime
$\ell\le2500$ meets all four local conditions of Definition 10.17: $\ell=2099$.
Outside $2\cdot37\cdot170\cdot5$, the inert primes congruent to $-1$ modulo 25 are
$149,199,349,449,1049,1399,1549,1699,1999,2099$. Their traces
$a_\ell=\ell+1-\#E(\mathbb F_\ell)$ are $-5,2,6,36,-4,-25,-14,65,39,-55$.
Exactly one factor of 5 divides the traces at 149, 1699 and 2099. The fundamental unit
$13+\sqrt{170}$ is a twenty-fifth power in the quadratic residue field only at 2099,
where its twenty-fifth power equals itself. These are finite local conditions.

Source: Henri Darmon, *Rational points on modular elliptic curves*,
[Chapter 10, Definition 10.17, p. 118](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=128). -/
public theorem a_twenty_fifth_power_condition_for_the_conductor_thirty_seven_curve :
    (∀ p≤2500, first p ↔ ∃ j,ten j=p) ∧ (∀ j,ap (ten j)=traces j) ∧
    (∀ j:Fin 10, powerTest (ten j) ↔ j=9) ∧ (eps 2099)^25=eps 2099 ∧
    (∀ p≤2500, localTests p ↔ p=2099) :=
  ⟨coverage,allTr,powers,by decide +kernel,uniquePrime⟩
end MetaMathlibExt
