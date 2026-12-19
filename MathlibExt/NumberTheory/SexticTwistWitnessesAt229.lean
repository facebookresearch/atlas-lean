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
namespace Twists229
open Function WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public local instance primeField : Fact (Nat.Prime 229) := ⟨by decide +kernel⟩
public abbrev K := ZMod 229
@[expose] public def W (b : K) : WeierstrassCurve K := ⟨0,0,0,0,b⟩
public abbrev E (b : K) := (W b).toAffine
private def pt (b x y : K) [h : (E b).IsElliptic] (q : y ^ 2 = x ^ 3 + b) : (E b).Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by simpa [W] using q)))
/-- A square root when one exists; zero is used for a nonsquare. -/
private def rt (x : K) : K := ((#[0,228,0,158,227,163,0,0,0,226,0,195,142,0,181,123,225,186,0,146,
    132,0,0,0,0,224,207,213,0,0,0,0,0,124,0,0,223,138,0,0,
    0,0,202,172,161,198,170,0,174,222,0,153,0,125,0,183,133,168,150,0,
    212,176,156,0,221,0,0,0,143,0,191,206,0,0,0,126,166,0,188,0,
    194,220,178,147,0,139,0,0,0,0,0,159,0,0,134,211,0,201,0,127,
    219,0,0,164,185,0,0,0,197,0,0,180,0,0,0,0,0,0,205,0,
    0,218,0,0,0,128,144,0,0,154,151,0,210,0,135,140,0,0,162,0,
    0,0,0,0,217,0,157,190,182,148,0,193,0,129,200,0,0,0,171,173,
    0,187,0,0,0,169,0,204,175,216,0,209,115,196,116,0,136,0,117,0,
    167,160,0,130,118,177,145,141,0,0,0,0,119,184,0,0,215,0,0,0,
    0,0,120,165,152,0,0,0,0,155,179,0,208,199,121,131,0,149,203,0,
    137,0,0,0,192,214,189,0,122] : Array ℕ)[x.val]!:ℕ)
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
public def witness {G : Type*} [AddCommGroup G] (v : G) := ∃! n : ℕ,200≤n ∧ n≤260 ∧ n • v=0
private abbrev good {G : Type*} [AddCommGroup G] [DecidableEq G] (v : G) :=
    ((Finset.Icc 200 260).filter fun n => n • v=0).card=1
private lemma test {G : Type*} [AddCommGroup G] [DecidableEq G] (v : G) : good v ↔ witness v := by
  rw [good,Finset.card_eq_one]; constructor
  · rintro ⟨n,hn⟩; refine ⟨n,?_,?_⟩
    · have h := hn ▸ (Finset.mem_singleton_self n); simpa [Finset.mem_Icc,and_assoc] using h
    · intro m hm; have e : m∈(Finset.Icc 200 260).filter fun k => k • v=0 := by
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
public def P0 : (E (-1)).Point := pt (-1) 3 22 (by decide +kernel)
public def Q0 : (E (-1)).Point := pt (-1) 62 25 (by decide +kernel)
private lemma killP0 : 42 • P0=0 := by decide +kernel
private lemma killQ0 : 6 • Q0=0 := by decide +kernel
private def hom0 : (ZMod 42 × ZMod 6) →+ (E (-1)).Point := (cyc P0 killP0).coprod (cyc Q0 killQ0)
private lemma ord0 : addOrderOf P0=42 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP0
  have a : addOrderOf P0∈Nat.divisors 42 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n2 : ¬addOrderOf P0 ∣ 21 := fun h => (by decide +kernel : 21 • P0≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n3 : ¬addOrderOf P0 ∣ 14 := fun h => (by decide +kernel : 14 • P0≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n7 : ¬addOrderOf P0 ∣ 6 := fun h => (by decide +kernel : 6 • P0≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 42,¬x ∣ 21 → ¬x ∣ 14 → ¬x ∣ 6 → x=42) _ a n2 n3 n7
private lemma inject0 : Injective hom0 := by
  suffices ker : ∀ z : (ZMod 42 × ZMod 6),hom0 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom0,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-1)).Point => 6 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 6,mul_nsmul Q0 6 j.val,killQ0,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord0] at dv
  have small : 7 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<6 := by have := i.val_lt; omega
  have c : ∀ x : Fin 6,∀ y : Fin 6,(7*x.val) • P0+y.val • Q0=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size0 : Nat.card (E (-1)).Point=252 := (num _).trans (by decide +kernel)
public def basis0 : (ZMod 42 × ZMod 6) ≃+ (E (-1)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-1)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-1)).Equation v.1 v.2}))
  let finite : Finite (E (-1)).Point := Finite.of_injective (E (-1)).pointEquiv (E
    (-1)).pointEquiv.injective
  apply AddEquiv.ofBijective hom0; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject0,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size0]⟩
private lemma witnesses0 : Nat.card {v : (E (-1)).Point // witness v}=0 :=
    (equivCount basis0).trans (by decide +kernel)
private local instance ell1 : (E (-6)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def P1 : (E (-6)).Point := pt (-6) 1 37 (by decide +kernel)
public def Q1 : (E (-6)).Point := 0
private lemma killP1 : 223 • P1=0 := by decide +kernel
private lemma killQ1 : 1 • Q1=0 := by decide +kernel
private def hom1 : (ZMod 223 × ZMod 1) →+ (E (-6)).Point := (cyc P1 killP1).coprod (cyc Q1 killQ1)
private lemma ord1 : addOrderOf P1=223 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP1
  have a : addOrderOf P1∈Nat.divisors 223 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n223 : ¬addOrderOf P1 ∣ 1 := fun h => (by decide +kernel : 1 • P1≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 223,¬x ∣ 1 → x=223) _ a n223
private lemma inject1 : Injective hom1 := by
  suffices ker : ∀ z : (ZMod 223 × ZMod 1),hom1 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom1,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-6)).Point => 1 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 1,mul_nsmul Q1 1 j.val,killQ1,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord1] at dv
  have small : 223 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<1 := by have := i.val_lt; omega
  have c : ∀ x : Fin 1,∀ y : Fin 1,(223*x.val) • P1+y.val • Q1=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size1 : Nat.card (E (-6)).Point=223 := (num _).trans (by decide +kernel)
public def basis1 : (ZMod 223 × ZMod 1) ≃+ (E (-6)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-6)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-6)).Equation v.1 v.2}))
  let finite : Finite (E (-6)).Point := Finite.of_injective (E (-6)).pointEquiv (E
    (-6)).pointEquiv.injective
  apply AddEquiv.ofBijective hom1; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject1,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size1]⟩
private lemma witnesses1 : Nat.card {v : (E (-6)).Point // witness v}=222 :=
    (equivCount basis1).trans (by decide +kernel)
private local instance ell2 : (E (-36)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def P2 : (E (-36)).Point := pt (-36) 3 92 (by decide +kernel)
public def Q2 : (E (-36)).Point := 0
private lemma killP2 : 201 • P2=0 := by decide +kernel
private lemma killQ2 : 1 • Q2=0 := by decide +kernel
private def hom2 : (ZMod 201 × ZMod 1) →+ (E (-36)).Point := (cyc P2 killP2).coprod (cyc Q2 killQ2)
private lemma ord2 : addOrderOf P2=201 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP2
  have a : addOrderOf P2∈Nat.divisors 201 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n3 : ¬addOrderOf P2 ∣ 67 := fun h => (by decide +kernel : 67 • P2≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n67 : ¬addOrderOf P2 ∣ 3 := fun h => (by decide +kernel : 3 • P2≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 201,¬x ∣ 67 → ¬x ∣ 3 → x=201) _ a n3 n67
private lemma inject2 : Injective hom2 := by
  suffices ker : ∀ z : (ZMod 201 × ZMod 1),hom2 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom2,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-36)).Point => 1 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 1,mul_nsmul Q2 1 j.val,killQ2,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord2] at dv
  have small : 201 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<1 := by have := i.val_lt; omega
  have c : ∀ x : Fin 1,∀ y : Fin 1,(201*x.val) • P2+y.val • Q2=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size2 : Nat.card (E (-36)).Point=201 := (num _).trans (by decide +kernel)
public def basis2 : (ZMod 201 × ZMod 1) ≃+ (E (-36)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-36)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-36)).Equation v.1 v.2}))
  let finite : Finite (E (-36)).Point := Finite.of_injective (E (-36)).pointEquiv (E
    (-36)).pointEquiv.injective
  apply AddEquiv.ofBijective hom2; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject2,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size2]⟩
private lemma witnesses2 : Nat.card {v : (E (-36)).Point // witness v}=198 :=
    (equivCount basis2).trans (by decide +kernel)
private local instance ell3 : (E (-216)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def P3 : (E (-216)).Point := pt (-216) 1 48 (by decide +kernel)
public def Q3 : (E (-216)).Point := pt (-216) 38 29 (by decide +kernel)
private lemma killP3 : 52 • P3=0 := by decide +kernel
private lemma killQ3 : 4 • Q3=0 := by decide +kernel
private def hom3 : (ZMod 52 × ZMod 4) →+ (E (-216)).Point := (cyc P3 killP3).coprod (cyc Q3 killQ3)
private lemma ord3 : addOrderOf P3=52 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP3
  have a : addOrderOf P3∈Nat.divisors 52 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n2 : ¬addOrderOf P3 ∣ 26 := fun h => (by decide +kernel : 26 • P3≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n13 : ¬addOrderOf P3 ∣ 4 := fun h => (by decide +kernel : 4 • P3≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 52,¬x ∣ 26 → ¬x ∣ 4 → x=52) _ a n2 n13
private lemma inject3 : Injective hom3 := by
  suffices ker : ∀ z : (ZMod 52 × ZMod 4),hom3 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom3,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-216)).Point => 4 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 4,mul_nsmul Q3 4 j.val,killQ3,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord3] at dv
  have small : 13 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<4 := by have := i.val_lt; omega
  have c : ∀ x : Fin 4,∀ y : Fin 4,(13*x.val) • P3+y.val • Q3=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size3 : Nat.card (E (-216)).Point=208 := (num _).trans (by decide +kernel)
public def basis3 : (ZMod 52 × ZMod 4) ≃+ (E (-216)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-216)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-216)).Equation v.1 v.2}))
  let finite : Finite (E (-216)).Point := Finite.of_injective (E (-216)).pointEquiv (E
    (-216)).pointEquiv.injective
  apply AddEquiv.ofBijective hom3; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject3,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size3]⟩
private lemma witnesses3 : Nat.card {v : (E (-216)).Point // witness v}=0 :=
    (equivCount basis3).trans (by decide +kernel)
private local instance ell4 : (E (-1296)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def P4 : (E (-1296)).Point := pt (-1296) 5 64 (by decide +kernel)
public def Q4 : (E (-1296)).Point := 0
private lemma killP4 : 237 • P4=0 := by decide +kernel
private lemma killQ4 : 1 • Q4=0 := by decide +kernel
private def hom4 : (ZMod 237 × ZMod 1) →+ (E (-1296)).Point := (cyc P4 killP4).coprod
    (cyc Q4 killQ4)
private lemma ord4 : addOrderOf P4=237 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP4
  have a : addOrderOf P4∈Nat.divisors 237 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n3 : ¬addOrderOf P4 ∣ 79 := fun h => (by decide +kernel : 79 • P4≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n79 : ¬addOrderOf P4 ∣ 3 := fun h => (by decide +kernel : 3 • P4≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 237,¬x ∣ 79 → ¬x ∣ 3 → x=237) _ a n3 n79
private lemma inject4 : Injective hom4 := by
  suffices ker : ∀ z : (ZMod 237 × ZMod 1),hom4 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom4,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-1296)).Point => 1 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 1,mul_nsmul Q4 1 j.val,killQ4,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord4] at dv
  have small : 237 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<1 := by have := i.val_lt; omega
  have c : ∀ x : Fin 1,∀ y : Fin 1,(237*x.val) • P4+y.val • Q4=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size4 : Nat.card (E (-1296)).Point=237 := (num _).trans (by decide +kernel)
public def basis4 : (ZMod 237 × ZMod 1) ≃+ (E (-1296)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-1296)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-1296)).Equation v.1 v.2}))
  let finite : Finite (E (-1296)).Point := Finite.of_injective (E (-1296)).pointEquiv (E
    (-1296)).pointEquiv.injective
  apply AddEquiv.ofBijective hom4; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject4,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size4]⟩
private lemma witnesses4 : Nat.card {v : (E (-1296)).Point // witness v}=234 :=
    (equivCount basis4).trans (by decide +kernel)
private local instance ell5 : (E (-7776)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def P5 : (E (-7776)).Point := pt (-7776) 1 34 (by decide +kernel)
public def Q5 : (E (-7776)).Point := 0
private lemma killP5 : 259 • P5=0 := by decide +kernel
private lemma killQ5 : 1 • Q5=0 := by decide +kernel
private def hom5 : (ZMod 259 × ZMod 1) →+ (E (-7776)).Point := (cyc P5 killP5).coprod
    (cyc Q5 killQ5)
private lemma ord5 : addOrderOf P5=259 := by
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killP5
  have a : addOrderOf P5∈Nat.divisors 259 := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have n7 : ¬addOrderOf P5 ∣ 37 := fun h => (by decide +kernel : 37 • P5≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have n37 : ¬addOrderOf P5 ∣ 7 := fun h => (by decide +kernel : 7 • P5≠0)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  exact (by decide +kernel : ∀ x∈Nat.divisors 259,¬x ∣ 37 → ¬x ∣ 7 → x=259) _ a n7 n37
private lemma inject5 : Injective hom5 := by
  suffices ker : ∀ z : (ZMod 259 × ZMod 1),hom5 z=0 → z=0 by
    intro x y h; apply sub_eq_zero.mp; apply ker; rw [map_sub,h,sub_self]
  rintro ⟨i,j⟩ hz; rw [hom5,AddMonoidHom.coprod_apply,cycv,cycv] at hz
  have killed := congrArg (fun x : (E (-7776)).Point => 1 • x) hz
  simp only [nsmul_add,nsmul_zero,←mul_nsmul] at killed
  rw [mul_comm j.val 1,mul_nsmul Q5 1 j.val,killQ5,nsmul_zero,add_zero] at killed
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [ord5] at dv
  have small : 259 ∣ i.val := by omega
  obtain ⟨t,ht⟩ := small
  have bd : t<1 := by have := i.val_lt; omega
  have c : ∀ x : Fin 1,∀ y : Fin 1,(259*x.val) • P5+y.val • Q5=0 → x.val=0 ∧ y.val=0 := by
    decide +kernel
  have z := c ⟨t,bd⟩ ⟨j.val,j.val_lt⟩ (by simpa only [←ht] using hz)
  change t=0 ∧ j.val=0 at z
  have vi : i.val=0 := by omega
  exact Prod.ext ((ZMod.val_eq_zero i).mp vi) ((ZMod.val_eq_zero j).mp z.2)
private lemma size5 : Nat.card (E (-7776)).Point=259 := (num _).trans (by decide +kernel)
public def basis5 : (ZMod 259 × ZMod 1) ≃+ (E (-7776)).Point := by
  let opt : Finite (WithZero {v : K×K // (E (-7776)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K×K // (E (-7776)).Equation v.1 v.2}))
  let finite : Finite (E (-7776)).Point := Finite.of_injective (E (-7776)).pointEquiv (E
    (-7776)).pointEquiv.injective
  apply AddEquiv.ofBijective hom5; apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨inject5,by rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,size5]⟩
private lemma witnesses5 : Nat.card {v : (E (-7776)).Point // witness v}=216 :=
    (equivCount basis5).trans (by decide +kernel)
end
end Twists229
open Twists229
attribute [local instance] Twists229.primeField

/-- **Hasse-interval witnesses on all six sextic twists at 229.**
Over 𝔽₂₂₉ put Eᵢ: y²=x³−6ⁱ for 0≤i<6. Since 6 generates the multiplicative group, these
are the six coefficient classes up to sixth-power scaling. The reduced constants are
228,223,193,13,78,10. The six point counts are 252,223,201,208,237,259, so the traces are
−22,7,29,22,−7,−29. Their invariant factors are (6,42),(1,223),(1,201),(4,52),(1,237),(1,259).
For each curve, count the points killed by exactly one integer m with 200≤m≤260. The counts
are respectively 0,222,198,0,234,216. On the first curve both 210 and 252 kill every point;
on the fourth both 208 and 260 do. The twist y²=x³−8 belongs to the fourth class since
8·33⁶=216 in the field.

Cornacchia’s equation u²+3v²=4·229 has positive solutions (7,17),(22,12),(29,5), supplying
all three absolute traces. From the two admissible odd roots 189 and 269 one obtains the
remainders 458,189,80,29 and 458,269,189,80,29, stopping when the square is less than 916.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[§§3–4, pp. 227–229](https://reneschoof.github.io/ctg.pdf#page=9). The six twists are counted over this prime field. -/
public theorem hasse_interval_witnesses_on_all_six_sextic_twists_at_229 :
    (Nat.card (E (-1)).Point=252 ∧ Nonempty ((ZMod 42 × ZMod 6) ≃+ (E (-1)).Point) ∧ (∀ z :
      (ZMod 42 × ZMod 6), basis0 z=z.1.val • P0+z.2.val • Q0) ∧ Nat.card {v : (E
        (-1)).Point // witness v}=0) ∧
    (Nat.card (E (-6)).Point=223 ∧ Nonempty ((ZMod 223 × ZMod 1) ≃+ (E (-6)).Point) ∧ (∀ z :
      (ZMod 223 × ZMod 1), basis1 z=z.1.val • P1+z.2.val • Q1) ∧ Nat.card {v : (E
        (-6)).Point // witness v}=222) ∧
    (Nat.card (E (-36)).Point=201 ∧ Nonempty ((ZMod 201 × ZMod 1) ≃+ (E (-36)).Point) ∧
      (∀ z : (ZMod 201 × ZMod 1), basis2 z=z.1.val • P2+z.2.val • Q2) ∧ Nat.card {v : (E
        (-36)).Point // witness v}=198) ∧
    (Nat.card (E (-216)).Point=208 ∧ Nonempty ((ZMod 52 × ZMod 4) ≃+ (E (-216)).Point) ∧
      (∀ z : (ZMod 52 × ZMod 4), basis3 z=z.1.val • P3+z.2.val • Q3) ∧ Nat.card {v : (E
        (-216)).Point // witness v}=0) ∧
    (Nat.card (E (-1296)).Point=237 ∧ Nonempty ((ZMod 237 × ZMod 1) ≃+ (E (-1296)).Point) ∧
      (∀ z : (ZMod 237 × ZMod 1), basis4 z=z.1.val • P4+z.2.val • Q4) ∧ Nat.card {v : (E
        (-1296)).Point // witness v}=234) ∧
    (Nat.card (E (-7776)).Point=259 ∧ Nonempty ((ZMod 259 × ZMod 1) ≃+ (E (-7776)).Point) ∧
      (∀ z : (ZMod 259 × ZMod 1), basis5 z=z.1.val • P5+z.2.val • Q5) ∧ Nat.card {v : (E
        (-7776)).Point // witness v}=216) ∧ Function.Injective (fun i : Fin 228 => (6:K)^i.val) ∧
    ((Finset.Icc 0 30).product (Finset.Icc 0 17)).filter (fun z : ℕ×ℕ =>
      z.1^2+3*z.2^2=916)={(7,17),(22,12),(29,5)} ∧
    (8:K)*33^6=216 ∧ 458%269=189 ∧ 269%189=80 ∧ 189%80=29 := by
  refine ⟨⟨size0,⟨basis0⟩,fun z => by
      change hom0 z=_; rw [hom0,AddMonoidHom.coprod_apply,cycv,cycv],witnesses0⟩,
    ⟨size1,⟨basis1⟩,fun z => by
        change hom1 z=_; rw [hom1,AddMonoidHom.coprod_apply,cycv,cycv],witnesses1⟩,
    ⟨size2,⟨basis2⟩,fun z => by
        change hom2 z=_; rw [hom2,AddMonoidHom.coprod_apply,cycv,cycv],witnesses2⟩,
    ⟨size3,⟨basis3⟩,fun z => by
        change hom3 z=_; rw [hom3,AddMonoidHom.coprod_apply,cycv,cycv],witnesses3⟩,
    ⟨size4,⟨basis4⟩,fun z => by
        change hom4 z=_; rw [hom4,AddMonoidHom.coprod_apply,cycv,cycv],witnesses4⟩,
    ⟨size5,⟨basis5⟩,fun z => by
        change hom5 z=_
        rw [hom5,AddMonoidHom.coprod_apply,cycv,cycv],witnesses5⟩,fun _ _ h =>
          (by decide +kernel : ∀ i j : Fin 228,(6:K)^i.val=6^j.val → i=j) _ _ h,by decide +kernel⟩
end MetaMathlibExt
