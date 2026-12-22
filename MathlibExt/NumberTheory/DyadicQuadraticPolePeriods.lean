/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace DyadicPole
open Function
public local instance primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev R := ℤ_[2]
private abbrev U := Rˣ
private noncomputable abbrev r2 : R →+* ZMod 2 := PadicInt.toZMod
private noncomputable abbrev r4 : R →+* ZMod 4 := PadicInt.toZModPow 2
private lemma unitIff (x : R) : IsUnit x ↔ r2 x=1 := by
  have iff : r2 x=0 ↔ ¬IsUnit x := by
    change x∈RingHom.ker r2 ↔ _; rw [PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]; rfl
  have v : (r2 x=0 ∨ r2 x=1) := (by decide : ∀ y : ZMod 2,y=0 ∨ y=1) _
  constructor
  · intro h; exact v.resolve_left (fun z => (iff.mp z) h)
  · intro h; by_contra ne; exact (by decide : (0:ZMod 2)≠1) ((iff.mpr ne).symm.trans h)
private lemma unitVal (u : R) (h : IsUnit u) : u.valuation=0 := by
  obtain ⟨v,rfl⟩ := h; have eq := congrArg PadicInt.valuation v.mul_inv
  rw [PadicInt.valuation_mul v.ne_zero v⁻¹.ne_zero,PadicInt.valuation_one] at eq; omega
private lemma unitNat (x : R) (h : r4 x = 1) : ∃ y : R, x = 1 + 4 * y := by
  have d : x-1∈RingHom.ker r4 := by rw [RingHom.mem_ker,map_sub,map_one,h,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at d
  obtain ⟨y,e⟩ := d; exact ⟨y,by linear_combination e⟩
private def raw {S : Type*} [CommRing S] (a b c : S) (x : Sˣ) : S := a+b*↑x⁻¹+c*(↑x⁻¹:S)^2
private def secant {S : Type*} [CommRing S] (b c : S) (x y : Sˣ) :=
  -b*(↑x⁻¹:S)*↑y⁻¹-c*((↑x:S)+↑y)*((↑x⁻¹:S)*↑y⁻¹)^2
private lemma diff (a b c : R) (x y : U) : raw a b c x-raw a b c y=secant b c x y*((x:R)-y) := by
  unfold raw secant; let X : R := x; let Y : R := y; let u : R := ↑x⁻¹; let v : R := ↑y⁻¹
  have e : X*u=1 := x.mul_inv; have h : Y*v=1 := y.mul_inv
  change a+b*u+c*u^2-(a+b*v+c*v^2)=(-b*u*v-c*(X+Y)*(u*v)^2)*(X-Y)
  linear_combination (b*v+c*v^2*(X*u+1))*e-(b*u+c*u^2*(Y*v+1))*h
private lemma residueUnit (u : U) : r2 (u:R)=1 := (unitIff _).mp u.isUnit
private lemma oddRaw (a b c : R) (ha : r2 a = 1) (hb : r2 b = 1) (hc : r2 c = 1)
    (x : U) : IsUnit (raw a b c x) := by
  rw [unitIff,raw,map_add,map_add,map_mul,map_mul,map_pow,residueUnit x⁻¹,ha,hb,hc]; decide
private noncomputable def step (a b c : R) (ha : r2 a = 1) (hb : r2 b = 1)
    (hc : r2 c = 1) (x : U) : U := (oddRaw a b c ha hb hc x).unit
private lemma stepVal (a b c : R) (ha hb hc) (x : U) : (step a b c ha hb hc x:R)=raw a b c x := rfl
private def eval4 (a b c x : ZMod 4) := a+b*x+c*x^2
private lemma odd4 (x : R) (h : r2 x = 1) : IsUnit (r4 x) := ((unitIff x).mpr h).map r4
private lemma Fmod (a b c : R) (ha hb hc) (x : U) :
    r4 (step a b c ha hb hc x : R)=eval4 (r4 a) (r4 b) (r4 c) (r4 x) := by
  have product := congrArg r4 x.inv_mul
  rw [map_mul,map_one] at product
  have inv := (by decide +kernel : ∀ x y : ZMod 4,x*y=1 → x=y) _ _ product
  rw [stepVal,raw,map_add,map_add,map_mul,map_mul,map_pow,inv]; rfl
private lemma secMod (b c : R) (x y : U) (eq : r4 (x : R) = r4 (y : R)) :
    r4 (secant b c x y)= -(r4 b)-2*(r4 c) := by
  let U4 := Units.map r4.toMonoidHom; have e : U4 x=U4 y := Units.ext eq
  have form := (by decide +kernel : ∀ B C : ZMod 4,∀ v : (ZMod 4)ˣ,
    -B*(↑v⁻¹:ZMod 4)*↑v⁻¹-C*((v:ZMod 4)+v)*((↑v⁻¹:ZMod 4)*↑v⁻¹)^2= -B-2*C) (r4 b) (r4 c) (U4 y)
  unfold secant; simp only [map_sub,map_mul,map_neg,map_add,map_pow]
  change -r4 b*↑(U4 x)⁻¹*↑(U4 y)⁻¹-r4 c*(↑(U4 x)+↑(U4 y))*(↑(U4 x)⁻¹*↑(U4 y)⁻¹)^2=_
  rw [e]; exact form
private abbrev SquareMap (g : U → U) :=
  (∀ x, r4 (g x : R) = r4 x) ∧ ∀ x y : U, r4 (x:R) = r4 y →
    ∃ t : R,r4 t=1 ∧ (g x:R)-g y=t*((x:R)-y)
private lemma squareMap (a b c : R) (ha hb hc) : SquareMap ((step a b c ha hb hc)^[2]) := by
  let f := step a b c ha hb hc
  have F (x : U) := Fmod a b c ha hb hc x
  have A := odd4 a ha; have B := odd4 b hb; have C := odd4 c hc
  constructor
  · intro x; change r4 (f (f x):R)=r4 x; rw [F,F]
    exact (by decide +kernel : ∀ a b c x : ZMod 4,IsUnit a → IsUnit b → IsUnit c →
      IsUnit x → eval4 a b c (eval4 a b c x)=x)
      _ _ _ _ A B C (x.isUnit.map r4)
  · intro x y e; have eq : r4 (f x:R)=r4 (f y:R) := by rw [F,F,e]
    refine ⟨secant b c (f x) (f y)*secant b c x y,?_,?_⟩
    · rw [map_mul,secMod _ _ _ _ eq,secMod _ _ _ _ e]
      exact (by decide +kernel : ∀ b c : ZMod 4,IsUnit b → IsUnit c →
        (-b-2*c)*(-b-2*c)=1) _ _ B C
    · change raw a b c (f x)-raw a b c (f y)=_; rw [diff]
      change _*(raw a b c x-raw a b c y)=_; rw [diff]; ring
private lemma iterateRule (g : U → U) (h : SquareMap g) (n : ℕ) : SquareMap (g^[n]) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun x y _ => ⟨1,map_one _,(one_mul _).symm⟩⟩
  | succ n ih =>
    constructor
    · intro x; rw [iterate_succ_apply',h.1,ih.1]
    · intro x y e; have eq : r4 (g^[n] x:R)=r4 (g^[n] y:R) := by rw [ih.1,ih.1,e]
      obtain ⟨t,ht,v⟩ := h.2 _ _ eq; obtain ⟨s,hs,w⟩ := ih.2 _ _ e
      exact ⟨t*s,by rw [map_mul,ht,hs,one_mul],
        by rw [iterate_succ_apply',iterate_succ_apply',v,w,mul_assoc]⟩
private lemma repeatDiff (g : U → U) (h : SquareMap g) (x : U) (j : ℕ) :
    ∃ t : R,r4 t=j ∧ (g^[j] x:R)-x=t*((g x:R)-x) := by
  induction j with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨t,ht,e⟩ := ih; obtain ⟨s,hs,k⟩ := (iterateRule g h j).2 (g x) x (h.1 x)
    refine ⟨s+t,by rw [map_add,ht,hs,Nat.cast_succ,add_comm],?_⟩
    rw [iterate_succ_apply]; linear_combination e+k
private lemma reduce24 (t : R) : (ZMod.castHom (by decide : 2∣4) (ZMod 2)) (r4 t)=r2 t := by
  let k := (r4 t).val
  have z : t-(k:R)∈RingHom.ker r4 := by
    rw [RingHom.mem_ker,map_sub,map_natCast]; simp [k]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at z; obtain ⟨y,e⟩ := z
  have eq : r2 t=(k:ZMod 2) := by
    have f : r2 t-(k:ZMod 2)=0 := by
      simpa [map_ofNat,show (2:ZMod 2)=0 by decide] using congrArg r2 e
    exact sub_eq_zero.mp f
  rw [eq,←show (k:ZMod 4)=r4 t by simp [k],map_natCast]
private lemma doubling (g : U → U) (h : SquareMap g) (x : U) :
    ∃ v : Rˣ, ((g^[2]) x:R)-x=2*v*((g x:R)-x) := by
  obtain ⟨s,hs,e⟩ := h.2 (g x) x (h.1 x); obtain ⟨y,hy⟩ := unitNat s hs
  have hu : IsUnit (1+2*y) := (unitIff _).mpr (by simp [map_ofNat,show (2:ZMod 2)=0 by decide])
  exact ⟨hu.unit,by change (g (g x):R)-x=2*(1+2*y)*_; rw [hy] at e; linear_combination e⟩
private lemma power2 (g : U → U) (h : SquareMap g) (x : U) (n : ℕ) :
    ∃ v : Rˣ,(g^[2^n] x:R)-x=(2:R)^n*v*((g x:R)-x) := by
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := ih; obtain ⟨u,z⟩ := doubling (g^[2^n]) (iterateRule g h _) x
    rw [←iterate_mul] at z; refine ⟨u*v,?_⟩; rw [pow_succ (2:ℕ),z,e,Units.val_mul,pow_succ]; ring
private lemma oddStep (g : U → U) (h : SquareMap g) (x : U) (m : ℕ) (odd : Odd m) :
    ∃ v : Rˣ,(g^[m] x:R)-x=v*((g x:R)-x) := by
  obtain ⟨t,ht,e⟩ := repeatDiff g h x m
  have hu : IsUnit t := (unitIff t).mpr (by
    rw [←reduce24,ht,map_natCast]; obtain ⟨j,rfl⟩ := odd
    push_cast; simp [show (2:ZMod 2)=0 by decide])
  exact ⟨hu.unit,e⟩
private lemma localLaw (g : U → U) (h : SquareMap g) (x : U) (neq : g x ≠ x) (n : ℕ) (nz : n ≠ 0) :
    g^[n] x≠x ∧ ((g^[n] x:R)-x).valuation=((g x:R)-x).valuation+n.factorization 2 := by
  obtain ⟨a,m,odd,en⟩ := Nat.exists_eq_two_pow_mul_odd nz
  obtain ⟨u,e⟩ := power2 g h x a; obtain ⟨v,z⟩ := oddStep (g^[2^a]) (iterateRule g h _) x m odd
  rw [←iterate_mul,←en,e] at z
  have nd : (g x:R)-(x:R)≠0 := sub_ne_zero.mpr (fun eq => neq (Units.ext eq))
  have np : (2:R)^a≠0 := pow_ne_zero _ (by norm_num)
  have n0 : (g^[n] x:R)-x≠0 := z ▸ mul_ne_zero v.ne_zero (mul_ne_zero (mul_ne_zero np u.ne_zero) nd)
  refine ⟨fun eq => n0 (by rw [eq,sub_self]),?_⟩
  rw [z,PadicInt.valuation_mul v.ne_zero (mul_ne_zero (mul_ne_zero np u.ne_zero) nd),
    PadicInt.valuation_mul (mul_ne_zero np u.ne_zero) nd,PadicInt.valuation_mul np u.ne_zero,
    unitVal _ u.isUnit,unitVal _ v.isUnit,PadicInt.valuation_pow,
    show (2:R).valuation=1 from PadicInt.valuation_p]
  have div := Nat.prime_two.factorization_pow (k:=a)
  have no : ¬2∣m := by rw [Nat.odd_iff] at odd; omega
  have vm : m.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd no
  have vmul : n.factorization 2=a := by
    rw [en,Nat.factorization_mul (pow_ne_zero _ (by decide)) (by rintro rfl; simp at odd),
      Finsupp.add_apply,div,Finsupp.single_eq_same,vm,add_zero]
  rw [vmul]; omega

/-- The quadratic map on a projective line, with infinity represented separately. -/
public noncomputable def F {K : Type*} [Field K] [DecidableEq K] (a b c : K) : Option K → Option K
  | none => some a
  | some x => if x=0 then none else some ((a*x^2+b*x+c)/x^2)
private def hom {K : Type*} [CommRing K] (a b c : K) (p : K × K) :=
  (a*p.1^2+b*p.1*p.2+c*p.2^2,p.1^2)
private def det {K : Type*} [CommRing K] (p q : K × K) := p.1*q.2-p.2*q.1
private def fac {K : Type*} [CommRing K] (b c : K) (p q : K × K) :=
  -(b*p.1*q.1+c*(p.2*q.1+q.2*p.1))
private lemma determinant {K : Type*} [CommRing K] (a b c : K) (p q : K × K) :
    det (hom a b c p) (hom a b c q)=fac b c p q*det p q := by dsimp [hom,fac,det]; ring
private abbrev Z := ℤ × ℤ
private abbrev V := ZMod 2 × ZMod 2
private def red (p : Z) : V := (p.1,p.2)
private def good (p : Z) := red p≠0
private def proj (p : Z) : Option ℚ := if p.2=0 then none else some ((p.1:ℚ)/p.2)
private lemma modH (a b c : ℤ) (p : Z) : red (hom a b c p)=hom (a:ZMod 2) b c (red p) := by
  ext <;> simp [red,hom]
private lemma modD (p q : Z) : ((det p q:ℤ):ZMod 2)=det (red p) (red q) := by simp [det,red]
private lemma modFactor (b c : ℤ) (p q : Z) :
    ((fac b c p q:ℤ):ZMod 2)=fac (b:ZMod 2) c (red p) (red q) := by
  simp [fac,red]
private lemma goodH (a b c : ℤ) (hc : (c : ZMod 2) = 1) (p : Z)
    (h : good p) : good (hom a b c p) := by
  change red (hom a b c p)≠0; rw [modH,hc]
  exact (by decide +kernel : ∀ a b : ZMod 2,∀ r : V,r≠0 → hom a b 1 r≠0) _ _ _ h
private lemma notBoth (p : Z) (h : good p) : p.1=0 → p.2≠0 := by
  intro a b; exact h (by ext <;> simp [red,a,b])
private lemma atStep (a b c : ℤ) (hc : (c : ZMod 2) = 1) (p : Z) (h : good p) :
    proj (hom a b c p)=F (a:ℚ) b c (proj p) := by
  have cn : c≠0 := by intro e; simp [e] at hc
  by_cases y : p.2=0
  · have x : p.1≠0 := fun e => notBoth p h e y
    simp [proj,hom,F,x,y]
  by_cases x : p.1=0
  · simp [proj,hom,F,x,y]
  · have X : (p.1:ℚ)≠0 := by exact_mod_cast x
    have Y : (p.2:ℚ)≠0 := by exact_mod_cast y
    simp [proj,hom,F,x,y,X,Y]; field_simp
private lemma pointDet (p q : Z) (hp : good p) (hq : good q) : proj p=proj q ↔ det p q=0 := by
  unfold proj det; by_cases Y : p.2=0 <;> by_cases W : q.2=0
  · simp [Y,W]
  · have X : p.1≠0 := fun a => notBoth p hp a Y; simp [Y,W,X]
  · have U : q.1≠0 := fun a => notBoth q hq a W; simp [Y,W,U]
  · have yn : (p.2:ℚ)≠0 := by exact_mod_cast Y
    have wn : (q.2:ℚ)≠0 := by exact_mod_cast W
    simp only [Y,W,ite_false,Option.some.injEq,div_eq_div_iff yn wn,sub_eq_zero]
    rw [mul_comm p.2]; norm_cast
private lemma redEq (p q : Z) (hp : good p) (hq : good q) (d : det p q = 0) : red p = red q := by
  have e := modD p q; rw [d,Int.cast_zero] at e
  exact (by decide +kernel : ∀ p q : V,p≠0 → q≠0 → det p q=0 → p=q) _ _ hp hq e.symm
private lemma pivot (p r : Z) (hp : good p) (hr : good r) (d : det p r = 0) :
    ∃ i j : ℤ,(i:ZMod 2)=1 ∧ (j:ZMod 2)=1 ∧ i*r.1=j*p.1 ∧ i*r.2=j*p.2 := by
  have z := redEq p r hp hr d; have x := congrArg Prod.fst z; have y := congrArg Prod.snd z
  have pick := (by decide +kernel : ∀ r : V,r≠0 → r.1=1 ∨ r.2=1) (red p) hp
  unfold det at d; rcases pick with e|e
  · exact ⟨p.1,r.1,e,x.symm.trans e,mul_comm ..,by linear_combination d⟩
  · exact ⟨p.2,r.2,e,y.symm.trans e,by linear_combination -d,mul_comm ..⟩
private lemma noEven (p q r s : Z) (hp : good p) (hq : good q) (hr : good r) (hs : good s)
    (a : proj p = proj r) (b : proj q = proj s) (t : ℤ) (ht : (t : ZMod 2) = 0)
    (eq : det r s = t * det p q) : det p q = 0 := by
  obtain ⟨i,j,oi,oj,x,y⟩ := pivot p r hp hr ((pointDet p r hp hr).mp a)
  obtain ⟨k,l,ok,ol,v,w⟩ := pivot q s hq hs ((pointDet q s hq hs).mp b)
  have h : (i*k)*det r s=j*l*det p q := by
    unfold det; linear_combination k*s.2*x-k*s.1*y+j*p.1*w-j*p.2*v
  rw [eq,←mul_assoc] at h; by_contra nd; have same := mul_right_cancel₀ nd h
  have z := congrArg (Int.castRingHom (ZMod 2)) same; simp [ht,oi,oj,ok,ol] at z
private lemma representation (x : Option ℚ) : ∃ p : Z,good p ∧ proj p=x := by
  cases x with
  | none => exact ⟨(1,0),by unfold good; decide +kernel,rfl⟩
  | some x =>
    let p : Z := (x.num,x.den); refine ⟨p,?_,?_⟩
    · intro bad; have h := congrArg Prod.fst bad; have d := congrArg Prod.snd bad
      obtain ⟨u,v,e⟩ := Rat.isCoprime_num_den x; have a := congrArg (Int.castRingHom (ZMod 2)) e
      change (x.num:ZMod 2)=0 at h; change ((x.den:ℤ):ZMod 2)=0 at d
      simp only [map_add,map_mul,map_one,Int.coe_castRingHom,h,d,mul_zero,add_zero] at a
      exact zero_ne_one a
    · simp [proj,p,x.den_nz,Rat.num_div_den]
private lemma contracted (a b c : ℤ) (p q : Z) (hc : (c : ZMod 2) = 1) (same : red p = red q)
    (N j : ℕ) (lt : j < N) (kill : (b : ZMod 2) * ((hom (a : ZMod 2) b 1)^[j] (red p)).1 = 0) :
    ∃ t : ℤ,(t:ZMod 2)=0 ∧ det ((hom a b c)^[N] p) ((hom a b c)^[N] q)=t*det p q := by
  let h := hom a b c
  have map (i : ℕ) (x : Z) : red (h^[i] x)=(hom (a:ZMod 2) b 1)^[i] (red x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      change red (hom _ _ _ _)=_; rw [modH,hc,ih]
  have factor (n : ℕ) (x y : Z) : ∃ u : ℤ,det (h^[n] x) (h^[n] y)=u*det x y := by
    induction n with
    | zero => exact ⟨1,(one_mul _).symm⟩
    | succ n ih =>
      obtain ⟨t,e⟩ := ih
      exact ⟨fac b c _ _*t,by rw [iterate_succ_apply',iterate_succ_apply',determinant,e,mul_assoc]⟩
  let X := h^[j] p; let Y := h^[j] q
  have v : ((fac b c X Y:ℤ):ZMod 2)=0 := by
    rw [modFactor]; dsimp only [X,Y]; rw [map,map,←same]
    exact (by decide +kernel : ∀ b c : ZMod 2,∀ x : V,b*x.1=0 → fac b c x x=0) _ _ _ kill
  obtain ⟨u,pre⟩ := factor j p q; obtain ⟨w,post⟩ := factor (N-(j+1)) (h X) (h Y)
  refine ⟨w*fac b c X Y*u,by push_cast; rw [v]; ring,?_⟩
  have e : N=N-(j+1)+(j+1) := by omega
  have part (z : Z) : h^[N] z=h^[N-(j+1)] (h (h^[j] z)) := by
    conv_lhs => rw [e,iterate_add_apply]
    rw [iterate_succ_apply' h j z]
  change det (h^[N] p) (h^[N] q)=_; rw [part p,part q,post,determinant]
  change _*(fac b c X Y*det (h^[j] p) (h^[j] q))=_; rw [pre]; ring

private abbrev K := ℚ_[2]
private noncomputable local instance decK : DecidableEq K := Classical.decEq _
private noncomputable def inc (u : U) : Option K := some ((u:R):K)
private lemma incInj : Injective inc := by
  intro u v e; exact Units.ext (PadicInt.coe_inj.mp (Option.some.inj e))
private lemma unitStep (a b c : ℤ) (ha hb hc) :
    Semiconj inc (step (a:R) b c ha hb hc) (F (a:K) b c) := by
  intro x; have nz : ((x:R):K)≠0 := PadicInt.coe_ne_zero.mpr x.ne_zero
  have ei : ((↑x⁻¹:R):K)*((x:R):K)=1 := by rw [←PadicInt.coe_mul,x.inv_mul,PadicInt.coe_one]
  have ix : ((↑x⁻¹:R):K)=((x:R):K)⁻¹ := mul_right_cancel₀ nz (ei.trans (inv_mul_cancel₀ nz).symm)
  change some (((step (a:R) b c ha hb hc x:R):K))=F _ _ _ (some ((x:R):K))
  rw [F,ite_eq_right nz,Option.some.injEq,stepVal]; unfold raw; push_cast; rw [ix]; field_simp
private noncomputable def castPoint : Option ℚ → Option K := Option.map (algebraMap ℚ K)
private lemma castInj : Injective castPoint := by
  intro x y h; cases x <;> cases y <;> simp_all [castPoint]
private lemma castStep (a b c : ℤ) : Semiconj castPoint (F (a:ℚ) b c) (F (a:K) b c) := by
  rintro (_|x)
  · simp [F,castPoint]
  · by_cases nx : x=0 <;> simp [F,castPoint,nx]
private lemma unitProjective (p : Z)
    (h : red p = (1, 1)) : ∃ u : U, inc u = castPoint (proj p) := by
  have ox : (p.1:ZMod 2)=1 := congrArg Prod.fst h
  have oy : (p.2:ZMod 2)=1 := congrArg Prod.snd h
  have x : IsUnit (p.1:R) := (unitIff _).mpr (by simpa using ox)
  have y : IsUnit (p.2:R) := (unitIff _).mpr (by simpa using oy)
  have ny : p.2≠0 := by intro z; simp [z] at oy
  refine ⟨x.unit/y.unit,?_⟩
  simp only [inc,castPoint,proj,ite_eq_right ny,Option.map_some,Option.some.injEq]
  rw [map_div₀,map_intCast,map_intCast,div_eq_mul_inv,Units.val_mul,PadicInt.coe_mul]
  have e := congrArg (fun t : R => (t:K)) y.unit.inv_mul
  simp only [PadicInt.coe_mul,PadicInt.coe_one,IsUnit.unit_spec,PadicInt.coe_intCast] at e
  change (((p.1:R):K))*_=(_/_); rw [PadicInt.coe_intCast]
  field_simp [show ((p.2:ℤ):K)≠0 by exact_mod_cast ny]; linear_combination (p.1:K)*e
private lemma classification (a b : ZMod 2) (r : V) (good : r ≠ 0) (n : ℕ) (pn : 0 < n)
    (per : IsPeriodicPt (hom a b 1) n r) : (a=1 ∧ b=1 ∧ r=(1,1)) ∨
    ∃ m : Fin 4,0<m.val ∧ (hom a b 1)^[m.val] r=r ∧
      ∃ j : Fin m.val,b*((hom a b 1)^[j.val] r).1=0 := by
  let g := hom a b 1; let m := minimalPeriod g r
  have pos : 0<m := minimalPeriod_pos_of_mem_periodicPts ⟨n,pn,per⟩
  have bound : m≤4 := by simpa [m,V] using (minimalPeriod_le_card (f:=g) (x:=r))
  let k : Fin 5 := ⟨m,by omega⟩
  exact (by decide +kernel : ∀ a b : ZMod 2,∀ r : V,∀ k : Fin 5,r≠0 → 0 < k.val →
    (hom a b 1)^[k.val] r=r →
    (a=1 ∧ b=1 ∧ r=(1,1)) ∨
    ∃ m : Fin 4,0<m.val ∧ (hom a b 1)^[m.val] r=r ∧
      ∃ j : Fin m.val,b*((hom a b 1)^[j.val] r).1=0)
      a b r k good pos (isPeriodicPt_minimalPeriod g r)
private lemma periods (a b c : ℤ) (hc : Odd c) (x : Option ℚ)
    (periodic : x ∈ periodicPts (F (a : ℚ) b c)) :
    minimalPeriod (F (a:ℚ) b c) x∈({1,2,3}:Finset ℕ) := by
  obtain ⟨p,hp,rfl⟩ := representation x
  let f := F (a:ℚ) b c; let g := hom (a:ZMod 2) b 1
  let H := hom a b c; let n := minimalPeriod f (proj p)
  have pn : 0<n := minimalPeriod_pos_of_mem_periodicPts periodic
  have per : IsPeriodicPt f n (proj p) := isPeriodicPt_minimalPeriod ..
  have oc : (c:ZMod 2)=1 := by obtain ⟨j,rfl⟩ := hc; push_cast; simp [show (2:ZMod 2)=0 by decide]
  have gp (i : ℕ) (z : Z) (hz : good z) : good (H^[i] z) := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [iterate_succ_apply']; exact goodH a b c oc _ ih
  have projI (i : ℕ) (z : Z) (hz : good z) : proj (H^[i] z)=f^[i] (proj z) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',atStep a b c oc _ (gp _ _ hz),ih]
  have redI (i : ℕ) (z : Z) : red (H^[i] z)=g^[i] (red z) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',modH,oc,ih]
  have same (i : ℕ) (z : Z) (hz : good z) (e : IsPeriodicPt f i (proj z)) :
      red z=g^[i] (red z) := by
    rw [←redI]; apply redEq _ _ hz (gp _ _ hz); apply (pointDet z (H^[i] z) hz (gp _ _ hz)).mp
    rw [projI _ _ hz]; exact e.symm
  rcases classification (a:ZMod 2) b (red p) hp n pn (same _ _ hp per).symm with
    exc|⟨m,pm,mr,j,kill⟩
  · obtain ⟨oa,ob,rr⟩ := exc; have ha : r2 (a:R)=1 := by simpa using oa
    have hb : r2 (b:R)=1 := by simpa using ob
    have hC : r2 (c:R)=1 := by simpa using oc
    let F0 := step (a:R) b c ha hb hC; let G := F0^[2]
    obtain ⟨u,ue⟩ := unitProjective p rr
    have cg := unitStep a b c ha hb hC; have cast := castStep a b c
    have ret : IsPeriodicPt G n u := by
      change (F0^[2])^[n] u=u; rw [←iterate_mul]; apply incInj; rw [cg.iterate_right _ u,ue]
      exact (per.const_mul 2).map cast
    have eq : G u=u := by
      by_contra ne; exact ((localLaw G (squareMap _ _ _ ha hb hC) u ne n pn.ne').1 ret).elim
    have two : IsPeriodicPt f 2 (proj p) := by
      change f^[2] (proj p)=_; apply castInj
      rw [cast.iterate_right,←ue,←cg.iterate_right]; exact congrArg inc eq
    have le := two.minimalPeriod_le (by decide); change n≤2 at le
    change n∈_; simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  · let q := H^[m.val] p; have hq : good q := gp _ _ hp
    have sameR : red p=red q := (redI m.val p).trans mr |>.symm
    let N := n*m.val; have jN : j.val<N := lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left _ pn)
    obtain ⟨t,ht,e⟩ := contracted a b c p q oc sameR N j.val jN kill
    have backP : f^[N] (proj p)=proj p := per.mul_const m.val
    have backQ : f^[N] (proj q)=proj q := by
      rw [projI _ _ hp,←iterate_add_apply,Nat.add_comm,iterate_add_apply,backP]
    have det0 := noEven p q (H^[N] p) (H^[N] q) hp hq (gp N _ hp) (gp N _ hq)
      (by rw [projI _ _ hp,backP]) (by rw [projI _ _ hq,backQ]) t ht e
    have ret : IsPeriodicPt f m.val (proj p) :=
      ((projI m.val p hp).symm.trans ((pointDet p q hp hq).mpr det0).symm)
    have le := ret.minimalPeriod_le pm; change n≤m.val at le
    change n∈_; simp only [Finset.mem_insert,Finset.mem_singleton]; omega

/-- The unit-disk displacement formula and the congruences of the two successive secants. -/
public def UnitLaw (a b c : ℤ_[2]) (ha : PadicInt.toZMod a = 1) (hb : PadicInt.toZMod b = 1)
    (hc : PadicInt.toZMod c = 1) :=
  let f := step a b c ha hb hc; let g := f^[2]
  (∀ x : ℤ_[2]ˣ,(f x:ℤ_[2])=a+b*↑x⁻¹+c*(↑x⁻¹:ℤ_[2])^2) ∧
  (∀ x y : ℤ_[2]ˣ, r4 (x:R)=r4 y →
    (f x:R)-f y=secant b c x y*((x:R)-y) ∧ r4 (secant b c x y)= -r4 b-2*r4 c) ∧
  SquareMap g ∧ ∀ x : ℤ_[2]ˣ,g x≠x → ∀ n : ℕ,n≠0 →
    g^[n] x≠x ∧ ((g^[n] x:R)-x).valuation=((g x:R)-x).valuation+n.factorization 2
private lemma unitLaw (a b c : R) (ha hb hc) : UnitLaw a b c ha hb hc :=
  ⟨stepVal a b c ha hb hc,fun x y e => ⟨diff a b c x y,secMod b c x y e⟩,
    squareMap a b c ha hb hc,localLaw _ (squareMap a b c ha hb hc)⟩
private lemma examplePeriods : minimalPeriod (F (0:ℚ) 0 1) (some 1)=1 ∧
    minimalPeriod (F (0:ℚ) 0 1) (some 0)=2 ∧ minimalPeriod (F (1:ℚ) 0 (-1)) (some 0)=3 := by
  have prim {g : Option ℚ → Option ℚ} {x : Option ℚ} (n : ℕ) (prime : n.Prime)
      (h : g^[n] x=x) (not1 : g x≠x) : minimalPeriod g x=n := by
    rcases (Nat.dvd_prime prime).mp ((show IsPeriodicPt g n x from h).minimalPeriod_dvd) with a|a
    · exact (not1 (minimalPeriod_eq_one_iff_isFixedPt.mp a)).elim
    · exact a
  have fixed : IsFixedPt (F (0:ℚ) 0 1) (some 1) := by
    change F (0:ℚ) 0 1 (some 1)=some 1; decide +kernel
  exact ⟨minimalPeriod_eq_one_iff_isFixedPt.mpr fixed,
    prim 2 (by decide) (by rfl) (by decide +kernel),
    prim 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
end DyadicPole
open DyadicPole Function
attribute [local instance] primeTwo

/-- **Dyadic period exclusion for quadratic maps with a double pole at zero.**
Let a,b,c be integers with c odd. On the rational projective line let
f(z)=(az²+bz+c)/z², with f(0)=∞ and f(∞)=a. Every rational periodic point has exact
period 1, 2 or 3; no restriction modulo 3 is needed. The homogeneous map is
[X:Y]↦[aX²+bXY+cY²:X²]. Its reduction has no common zero on the projective line over 𝔽₂
and sends 0,1,∞ to ∞,a+b+1,a respectively. For two pairs [X:Y],[U:V], their determinant
X V−Y U is multiplied under one step by −bXU−c(YU+VX). In a common residue class through
which this factor is even, a rational periodic orbit cannot outgrow its reduced cycle.
The other case has odd a,b,c and z a dyadic unit. For units x,y the secant factor is
−b/(xy)−c(x+y)/(x²y²). If x≡y mod 4, this is −b−2c mod 4. Hence g=f² fixes each odd
class modulo 4 and its secant factor is 1 mod 4. If g(x)≠x, then for every n≥1,
gⁿ(x)≠x and v₂(gⁿ(x)−x)=v₂(g(x)−x)+v₂(n). Thus any periodic unit in this case is fixed
by g. For f(z)=1/z², 1 is fixed and 0↔∞; for f(z)=1−1/z², the cycle is 0→∞→1→0.

Source: posed as an exercise in J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*,
Arizona Winter School 2010, [§6, Exercise O and its challenge, p. 21](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=21).
The odd-c hypothesis is the challenge; the argument here proves it directly. -/
public theorem dyadic_period_exclusion_for_quadratic_maps_with_a_double_pole_at_zero :
    (∀ a b c : ℤ,Odd c → ∀ x : Option ℚ,x∈periodicPts (F (a:ℚ) b c) →
      minimalPeriod (F (a:ℚ) b c) x∈({1,2,3}:Finset ℕ)) ∧
    (∀ a b : ZMod 2,(∀ X Y : ZMod 2,(X,Y)≠(0,0) → (a*X^2+b*X*Y+Y^2,X^2)≠(0,0)) ∧
      F a b 1 (some 0)=none ∧ F a b 1 (some 1)=some (a+b+1) ∧ F a b 1 none=some a) ∧
    (∀ (a b c : ℤ_[2]) (ha : PadicInt.toZMod a=1) (hb : PadicInt.toZMod b=1)
      (hc : PadicInt.toZMod c=1),UnitLaw a b c ha hb hc) ∧
    minimalPeriod (F (0:ℚ) 0 1) (some 1)=1 ∧ minimalPeriod (F (0:ℚ) 0 1) (some 0)=2 ∧
    minimalPeriod (F (1:ℚ) 0 (-1)) (some 0)=3 :=
  ⟨periods,by decide +kernel,unitLaw,examplePeriods⟩
end MetaMathlibExt
