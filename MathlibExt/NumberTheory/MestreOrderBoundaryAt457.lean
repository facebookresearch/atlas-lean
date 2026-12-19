/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Mestre457
open Function WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public local instance primeField : Fact (Nat.Prime 457) := ⟨by decide +kernel⟩
public abbrev K := ZMod 457
@[expose] public def W (b : K) : WeierstrassCurve K := ⟨0,0,0,0,b⟩
public abbrev E (b : K) := (W b).toAffine
private def pt (b x y : K) [h : (E b).IsElliptic] (q : y ^ 2 = x ^ 3 + b) : (E b).Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by simpa [W] using q)))
/-- A square root when one exists; zero is used for a nonsquare. -/
private def rt (x : K) : K := ((#[0,456,377,312,455,0,282,359,297,454,0,0,290,0,386,0,453,336,
    240,409,
    0,414,0,0,350,452,0,435,261,253,0,0,320,0,374,0,451,0,273,0,
    0,0,241,0,0,0,0,426,334,450,400,278,0,0,389,366,315,352,325,0,
    0,0,0,294,449,396,0,404,242,0,0,0,434,419,0,268,361,0,0,254,
    0,448,0,0,371,0,0,332,0,0,0,0,0,0,262,0,243,0,354,0,
    447,0,304,0,0,0,0,307,413,287,425,0,392,0,283,301,408,0,0,433,
    0,446,0,0,0,0,244,318,274,0,310,255,0,323,330,0,291,0,0,0,
    0,382,0,379,445,0,298,356,0,0,418,279,368,363,0,269,0,385,245,0,
    0,0,263,376,0,399,0,0,432,444,0,313,0,0,403,424,0,0,0,0,
    0,0,0,0,0,256,0,0,395,328,0,388,246,0,0,295,443,412,0,0,
    343,373,0,341,358,345,0,0,0,0,0,0,0,0,339,407,321,0,347,431,
    275,0,0,0,284,442,0,288,247,417,316,0,264,337,0,0,0,270,365,349,
    0,257,423,391,0,0,0,0,0,0,0,0,326,280,305,0,441,370,0,0,
    335,302,292,0,0,308,248,0,351,360,0,0,430,0,0,0,0,0,0,0,
    0,0,398,402,0,0,299,0,411,440,0,0,381,0,311,333,0,0,0,258,
    378,0,384,0,265,353,249,319,0,0,416,422,0,394,276,0,406,0,0,0,
    0,271,0,324,439,0,375,429,0,296,387,367,0,0,0,0,285,0,331,0,
    0,314,362,229,0,230,0,289,250,231,355,0,0,0,0,232,0,281,0,259,
    0,438,0,233,0,0,0,0,0,0,372,0,0,234,0,0,390,0,266,0,
    0,410,421,0,428,235,0,0,0,329,293,0,251,415,401,0,0,0,0,236,
    437,397,322,357,0,0,317,272,306,303,277,0,0,0,0,237,0,0,0,405,
    0,260,0,364,0,309,0,0,300,342,344,0,369,238,0,0,340,0,252,346,
    393,436,0,427,0,380,0,0,327,383,286,338,0,239,267,420,348] : Array ℕ)[x.val]!:ℕ)
private def ys (v : K) : Finset K := if (rt v)^2=v then {rt v,-rt v} else ∅
private lemma ym (v y : K) : y∈ys v ↔ y^2=v := by
  by_cases h : (rt v)^2=v
  · rw [ys,ite_eq_left h]; simp only [Finset.mem_insert,Finset.mem_singleton];
    exact (sq_eq_sq_iff_eq_or_eq_neg (a:=y) (b:=rt v)).symm.trans (by rw [h])
  · rw [ys,ite_eq_right h]; simp only [Finset.notMem_empty,false_iff]; intro eq
    have all : ∀ t : K,(rt (t^2))^2=t^2 := by decide +kernel
    exact h (eq ▸ all y)
private def size (b : K) := 1+∑ x : K,(ys (x^3+b)).card
attribute [local irreducible] rt
private lemma num (b : K) [(E b).IsElliptic] : Nat.card (E b).Point=size b := by
  classical
  have e : {v : K×K // (E b).Equation v.1 v.2} ≃ (x : K) × ↥(ys (x^3+b)) :=
    { toFun := fun ⟨⟨x,y⟩,h⟩ => ⟨x,y,(ym ..).mpr (by simpa [equation_iff,W] using h)⟩
      invFun := fun ⟨x,y⟩ => ⟨(x,y.1),(equation_iff ..).mpr (by simpa [W] using (ym ..).mp y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (E b).pointEquiv]; change Nat.card (Option _) = _
  rw [Finite.card_option,Nat.card_congr e,Nat.card_sigma]
  simp [size,Nat.card_eq_fintype_card,add_comm]
private def cyc {G : Type*} [AddCommGroup G] {n : ℕ} (P : G) (h : n • P = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G P,by simpa using h⟩
private lemma cycv {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n] (P : G) (h : n • P = 0)
    (x : ZMod n) : cyc P h x=x.val • P := by
  have e : ((x.val:ℤ):ZMod n)=x := by simp
  calc
    _ = cyc P h ((x.val:ℤ):ZMod n) := congrArg _ e.symm
    _ = (x.val:ℤ) • P := ZMod.lift_coe ..
    _ = _ := natCast_zsmul ..
/-- A point selects a unique integer of the Hasse interval by annihilation. -/
public def witness {G : Type*} [AddCommGroup G] (v : G) := ∃! n : ℕ,416≤n ∧ n≤500 ∧ n • v=0
private abbrev good {G : Type*} [AddCommGroup G] [DecidableEq G] (v : G) :=
    ((Finset.Icc 416 500).filter fun n => n • v=0).card=1
private lemma test {G : Type*} [AddCommGroup G] [DecidableEq G] (v : G) : good v ↔ witness v := by
  rw [good,Finset.card_eq_one]; constructor
  · rintro ⟨n,hn⟩; refine ⟨n,?_,?_⟩
    · have h := hn ▸ (Finset.mem_singleton_self n); simpa [Finset.mem_Icc,and_assoc] using h
    · intro m hm; have e : m∈(Finset.Icc 416 500).filter fun k => k • v=0 := by
        simpa [and_assoc] using hm
      rwa [hn,Finset.mem_singleton] at e
  · rintro ⟨n,hn,hu⟩; refine ⟨n,?_⟩; ext m
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨l,u⟩,h⟩; exact hu m ⟨l,u,h⟩
    · rintro rfl; exact ⟨⟨hn.1,hn.2.1⟩,hn.2.2⟩
private lemma wt {G T : Type*} [AddCommGroup G] [AddCommGroup T] (e : G ≃+ T)
    (x : G) : witness (e x) ↔ witness x := by
  simp only [witness,←map_nsmul,map_eq_zero_iff e e.injective]
private lemma equivCount {G T : Type*} [AddCommGroup G] [AddCommGroup T] [Fintype G]
    [DecidableEq G] (e : G ≃+ T) :
    Nat.card {x : T // witness x}=(Finset.univ.filter fun x : G => good x).card := by
  let b := e.toEquiv.subtypeEquiv (p:=fun x => good x) (q:=witness) fun x => (test x).trans
    (wt e x).symm
  rw [←Nat.card_congr b,Nat.card_eq_fintype_card,Fintype.card_subtype]
private local instance ell0 : (E (-1)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def P0 : (E (-1)).Point := pt (-1) 6 50 (by decide +kernel)
public def Q0 : (E (-1)).Point := pt (-1) 236 43 (by decide +kernel)
private lemma killP0 : 78 • P0=0 := by decide +kernel
private lemma killQ0 : 6 • Q0=0 := by decide +kernel
private def hom0 : (ZMod 78 × ZMod 6) →+ (E (-1)).Point := (cyc P0 killP0).coprod (cyc Q0 killQ0)
private lemma ord0 : addOrderOf P0=78 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP0
  have a : addOrderOf P0∈Nat.divisors 78 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n2 : ¬addOrderOf P0 ∣ 39 := fun h => (by decide +kernel : 39 • P0≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n3 : ¬addOrderOf P0 ∣ 26 := fun h => (by decide +kernel : 26 • P0≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n13 : ¬addOrderOf P0 ∣ 6 := fun h => (by decide +kernel : 6 • P0≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 78,¬x ∣ 39 → ¬x ∣ 26 → ¬x ∣ 6 → x=78) _ a n2 n3 n13
private lemma inject0 : Injective hom0 := by
  suffices ker : ∀ z : (ZMod 78 × ZMod 6),hom0 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom0,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-1)).Point => 6 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 6,mul_nsmul Q0 6 j.val,killQ0,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord0] at dv
  have small : 13 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<6 := by have := i.val_lt; omega
  have c : ∀ x : Fin 6,∀ y : Fin 6,(13*x.val) • P0+y.val • Q0=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size0 : Nat.card (E (-1)).Point=468 := (num _).trans (by decide +kernel)
public def basis0 : (ZMod 78 × ZMod 6) ≃+ (E (-1)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-1)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-1)).Equation v.1 v.2}))
  let finite : Finite (E (-1)).Point := Finite.of_injective (E (-1)).pointEquiv (E
    (-1)).pointEquiv.injective
  apply AddEquiv.ofBijective hom0; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject0,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size0]⟩
private lemma witnesses0 : Nat.card {v : (E (-1)).Point // witness v}=288 :=
    (equivCount basis0).trans (by decide +kernel)
private local instance ell1 : (E (-125)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def P1 : (E (-125)).Point := pt (-125) 21 218 (by decide +kernel)
public def Q1 : (E (-125)).Point := pt (-125) 15 179 (by decide +kernel)
private lemma killP1 : 56 • P1=0 := by decide +kernel
private lemma killQ1 : 8 • Q1=0 := by decide +kernel
private def hom1 : (ZMod 56 × ZMod 8) →+ (E (-125)).Point := (cyc P1 killP1).coprod (cyc Q1 killQ1)
private lemma ord1 : addOrderOf P1=56 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP1
  have a : addOrderOf P1∈Nat.divisors 56 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n2 : ¬addOrderOf P1 ∣ 28 := fun h => (by decide +kernel : 28 • P1≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n7 : ¬addOrderOf P1 ∣ 8 := fun h => (by decide +kernel : 8 • P1≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 56,¬x ∣ 28 → ¬x ∣ 8 → x=56) _ a n2 n7
private lemma inject1 : Injective hom1 := by
  suffices ker : ∀ z : (ZMod 56 × ZMod 8),hom1 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom1,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-125)).Point => 8 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 8,mul_nsmul Q1 8 j.val,killQ1,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord1] at dv
  have small : 7 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<8 := by have := i.val_lt; omega
  have c : ∀ x : Fin 8,∀ y : Fin 8,(7*x.val) • P1+y.val • Q1=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size1 : Nat.card (E (-125)).Point=448 := (num _).trans (by decide +kernel)
public def basis1 : (ZMod 56 × ZMod 8) ≃+ (E (-125)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-125)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-125)).Equation v.1 v.2}))
  let finite : Finite (E (-125)).Point := Finite.of_injective (E (-125)).pointEquiv (E
    (-125)).pointEquiv.injective
  apply AddEquiv.ofBijective hom1; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject1,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size1]⟩
private lemma witnesses1 : Nat.card {v : (E (-125)).Point // witness v}=288 :=
    (equivCount basis1).trans (by decide +kernel)
end
end Mestre457
open Mestre457
attribute [local instance] Mestre457.primeField

/-- **Two elliptic group bases at the boundary of Mestre’s order bound.**
Over 𝔽₄₅₇ the curves y²=x³−1 and y²=x³−125 have 468 and 448 points, with traces −10 and 10.
On the first curve (6,50),(236,43) give independent cyclic generators of orders 78,6.
On the second (21,218),(15,179) give orders 56,8. Thus neither group has a point of order
at least 4√457, since 78² and 56² are both less than 16·457. Nevertheless each has 288 points
killed by exactly one integer in the Hasse interval 416≤m≤500. The unique multiples of
the respective exponents in that interval are 468 and 448. The stronger order threshold and
uniqueness in the interval are different tests.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[§3, pp. 225–227](https://reneschoof.github.io/ctg.pdf#page=9). The bases and witness counts follow from finite group arithmetic. -/
public theorem two_elliptic_group_bases_at_the_boundary_of_mestres_order_bound :
    (Nat.card (E (-1)).Point=468 ∧ Nonempty ((ZMod 78 × ZMod 6) ≃+ (E (-1)).Point) ∧ (∀ z :
      (ZMod 78 × ZMod 6), basis0 z=z.1.val • P0+z.2.val • Q0) ∧ Nat.card {v : (E
        (-1)).Point // witness v}=288) ∧
    (Nat.card (E (-125)).Point=448 ∧ Nonempty ((ZMod 56 × ZMod 8) ≃+ (E (-125)).Point) ∧
      (∀ z : (ZMod 56 × ZMod 8), basis1 z=z.1.val • P1+z.2.val • Q1) ∧ Nat.card {v : (E
        (-125)).Point // witness v}=288) := by
  refine ⟨⟨size0,⟨basis0⟩,fun z => by
      change hom0 z=_; rw [hom0,AddMonoidHom.coprod_apply,cycv,cycv],witnesses0⟩,
    ⟨size1,⟨basis1⟩,fun z => by
        change hom1 z=_; rw [hom1,AddMonoidHom.coprod_apply,cycv,cycv],witnesses1⟩⟩
end MetaMathlibExt
