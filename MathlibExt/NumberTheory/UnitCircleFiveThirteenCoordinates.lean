/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussianIntPrimeBasics
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open GaussianInt Complex
private instance circleFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance circleThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev G := GaussianInt
private abbrev A : G := ⟨2,1⟩
private abbrev B : G := ⟨2,-1⟩
private abbrev C : G := ⟨3,2⟩
private abbrev D : G := ⟨3,-2⟩
private def g : ℂ := (A:ℂ)/(B:ℂ)
private def h : ℂ := (C:ℂ)/(D:ℂ)
private lemma factors {a b : ℕ} {z : G} (hn : z.norm = (5 ^ a * 13 ^ b : ℕ) ^ 2) :
    ∃ (u : Gˣ) (j l k m : ℕ), z=u.val*(A^j*B^l*C^k*D^m) ∧ j+l=2*a ∧ k+m=2*b := by
  have dv : z ∣ ((A^(2*a)*B^(2*a))*(C^(2*b)*D^(2*b))) := by
    rw [← mul_pow,← mul_pow,show A*B=(5:G) by decide,show C*D=(13:G) by decide]
    refine ⟨star z,?_⟩; rw [← Zsqrtd.norm_eq_mul_conj,hn]; push_cast; ring
  obtain ⟨x,y,hx,hy,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨x₁,x₂,h₁,h₂,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨y₁,y₂,h₃,h₄,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hy
  have prim (z : G) (hp : z.norm.natAbs.Prime) := gaussianInt_prime_of_natAbs_norm_prime hp
  obtain ⟨j,_,u₁,e₁⟩ := (dvd_prime_pow (prim A (by decide)) _).mp h₁
  obtain ⟨l,_,u₂,e₂⟩ := (dvd_prime_pow (prim B (by decide)) _).mp h₂
  obtain ⟨k,_,u₃,e₃⟩ := (dvd_prime_pow (prim C (by decide)) _).mp h₃
  obtain ⟨m,_,u₄,e₄⟩ := (dvd_prime_pow (prim D (by decide)) _).mp h₄
  let u := (u₁*u₂*u₃*u₄)⁻¹
  have e : z=u.val*(A^j*B^l*C^k*D^m) := by
    rw [eq,← e₁,← e₂,← e₃,← e₄]; let v := u₁*u₂*u₃*u₄
    change _ = (↑v⁻¹ : G) * _
    calc _ = (↑v⁻¹ * (v:G))*(x₁*x₂*(y₁*y₂)) := by rw [Units.inv_mul,one_mul]
         _ = _ := by dsimp only [v,Units.val_mul]; ring
  have un : u.val.norm=1 := by
    have h := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    have pos := GaussianInt.norm_nonneg u.val
    exact_mod_cast (by rw [← Int.natAbs_of_nonneg pos]; exact_mod_cast h : u.val.norm=1)
  have norm' (z : G) (n : ℕ) : (z^n).norm=z.norm^n := map_pow (Zsqrtd.normMonoidHom (d := -1)) _ _
  rw [e] at hn; simp only [Zsqrtd.norm_mul,norm',un,one_mul,show A.norm=5 by decide,
    show B.norm=5 by decide,show C.norm=13 by decide,show D.norm=13 by decide] at hn
  have natEq : 5^(j+l)*13^(k+m)=5^(2*a)*13^(2*b) := by
    exact_mod_cast (by
      rw [pow_add,pow_add,mul_assoc]; push_cast at hn; convert hn using 1 <;> ring :
      (5:ℤ)^(j+l)*13^(k+m)=5^(2*a)*13^(2*b))
  have same (p q : ℕ) (pp : p.Prime) (pq : q.Prime) (ne : p≠q) (a b c d : ℕ)
      (e : p^a*q^b=p^c*q^d) : a=c := by
    have z := congrArg (fun n : ℕ ↦ n.factorization p) e
    simpa [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
      Nat.factorization_pow,pp.factorization_self,pq.factorization,ne,ne.symm] using z
  exact ⟨u,j,l,k,m,e,same 5 13 (by decide) (by decide) (by decide) _ _ _ _ natEq,
    same 13 5 (by decide) (by decide) (by decide) _ _ _ _ (by simpa only [mul_comm] using natEq)⟩

/-- A natural common denominator clears both coordinates exactly when its product with the
complex point belongs to the Gaussian integers. -/
public def clearsCircle (n : ℕ) (z : ℂ) := ∃ x : GaussianInt, (x:ℂ) = n*z
private def expression (u : Gˣ) (j k : ℤ) := (u.val:ℂ)*g^j*h^k
private lemma combine (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (j l a : ℕ) (e : j + l = 2 * a) :
    x^j*y^l/(x*y)^a=(x/y)^((j:ℤ)-a) := by
  have E : x^j*y^l * (x/y)^a=(x/y)^j * (x*y)^a := by
    rw [div_pow,div_pow,mul_pow]; field_simp [hx,hy]
    have k : y^l*y^j=y^a*y^a := by rw [←pow_add,←pow_add]; congr 1; omega
    simpa only [pow_two] using k
  rw [zpow_sub₀ (div_ne_zero hx hy),zpow_natCast,zpow_natCast,
    div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hx hy)) (pow_ne_zero _ (div_ne_zero hx hy))]
  exact E
private lemma generate {a b : ℕ} {z : ℂ} (hn : Complex.normSq z = 1)
    (hd : clearsCircle (5 ^ a * 13 ^ b) z) :
    ∃ u j k, z=expression u j k := by
  obtain ⟨x,hx⟩ := hd
  have norm : x.norm=(5^a*13^b:ℕ)^2 := by
    apply Int.cast_injective (α := ℝ); rw [GaussianInt.intCast_real_norm,hx,map_mul,hn,mul_one]
    push_cast; simp only [Complex.normSq_ofNat,map_pow,map_mul]; ring_nf
    simp only [show (25:ℝ)=5^2 by norm_num,show (169:ℝ)=13^2 by norm_num,←pow_mul,Nat.mul_comm]
  obtain ⟨u,j,l,k,m,e,ej,ek⟩ := factors norm
  have ab0 : (A:ℂ)≠0 := (map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide)
  have bb0 : (B:ℂ)≠0 := (map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide)
  have cb0 : (C:ℂ)≠0 := (map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide)
  have db0 : (D:ℂ)≠0 := (map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide)
  have five : (A:ℂ)*B=5 := by
    simpa only [map_mul,map_ofNat] using
      congrArg GaussianInt.toComplex (show A*B=(5:G) by decide)
  have th : (C:ℂ)*D=13 := by
    simpa only [map_mul,map_ofNat] using
      congrArg GaussianInt.toComplex (show C*D=(13:G) by decide)
  refine ⟨u,(j:ℤ)-a,(k:ℤ)-b,?_⟩; dsimp [expression,g,h]
  rw [← combine _ _ ab0 bb0 _ _ _ ej,← combine _ _ cb0 db0 _ _ _ ek,five,th]
  rw [e] at hx; change GaussianInt.toComplex _ = _ at hx
  simp only [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hx
  field_simp; linear_combination -hx

private def numerator (x y : G) (z : ℤ) : G := (if 0≤z then x else y)^(2*z.natAbs)
private lemma signedNum (x y : G) (p : ℕ) (xy : x * y = (p : G)) (hp : 0 < p) (j : ℤ) :
    (numerator x y j : ℂ)=p^j.natAbs*((x:ℂ)/y)^j := by
  have eq := congrArg GaussianInt.toComplex xy; rw [map_mul,map_natCast] at eq
  have nz : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hx : (x:ℂ)≠0 := left_ne_zero_of_mul (eq.trans_ne nz)
  have hy : (y:ℂ)≠0 := right_ne_zero_of_mul (eq.trans_ne nz)
  cases j with
  | ofNat n =>
    change GaussianInt.toComplex (x^(2*n)) = (p:ℂ)^n*((x:ℂ)/y)^n
    rw [map_pow,← eq,mul_pow,div_pow]; field_simp [hy]; ring
  | negSucc n =>
    change GaussianInt.toComplex (y^(2*(n+1))) = (p:ℂ)^(n+1)*((x:ℂ)/y)^(-(n+1:ℕ):ℤ)
    rw [map_pow,← eq,mul_pow,zpow_neg,zpow_natCast,div_pow,inv_div]; field_simp [hx]; ring
private lemma primitiveNum (u : Gˣ) (j k : ℤ) (p : ℕ) (h : p = 5 ∨ p = 13) :
    ¬ (p:G) ∣ u.val*numerator A B j*numerator C D k := by
  rcases h with rfl|rfl
  · let t : ZMod 5 := if 0≤j then 2 else -2
    let f : G →+* ZMod 5 := Zsqrtd.lift ⟨t,by dsimp [t]; split_ifs <;> decide⟩
    have a : f (if 0≤j then A else B) ≠ 0 := by
      by_cases hj : 0≤j <;>
        simp only [f,t,hj,ite_true,ite_false,Zsqrtd.lift_apply_apply] <;> decide +kernel
    have c : f (if 0≤k then C else D) ≠ 0 := by
      by_cases hj : 0≤j <;> by_cases hk : 0≤k <;>
        simp only [f,t,hj,hk,ite_true,ite_false,Zsqrtd.lift_apply_apply] <;> decide +kernel
    rintro ⟨w,e⟩; have eq := congrArg f e
    simp only [numerator,map_mul,map_pow,map_natCast] at eq; norm_num at eq
    rw [show (5:ZMod 5)=0 by decide,zero_mul] at eq
    exact (mul_ne_zero (mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero (2*j.natAbs) a))
      (pow_ne_zero (2*k.natAbs) c)) eq
  · let t : ZMod 13 := if 0≤k then -5 else 5
    let f : G →+* ZMod 13 := Zsqrtd.lift ⟨t,by dsimp [t]; split_ifs <;> decide⟩
    have a : f (if 0≤j then A else B) ≠ 0 := by
      by_cases hj : 0≤j <;> by_cases hk : 0≤k <;>
        simp only [f,t,hj,hk,ite_true,ite_false,Zsqrtd.lift_apply_apply] <;> decide +kernel
    have c : f (if 0≤k then C else D) ≠ 0 := by
      by_cases hk : 0≤k <;>
        simp only [f,t,hk,ite_true,ite_false,Zsqrtd.lift_apply_apply] <;> decide +kernel
    rintro ⟨w,e⟩; have eq := congrArg f e
    simp only [numerator,map_mul,map_pow,map_natCast] at eq; norm_num at eq
    rw [show (13:ZMod 13)=0 by decide,zero_mul] at eq
    exact (mul_ne_zero (mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero (2*j.natAbs) a))
      (pow_ne_zero (2*k.natAbs) c)) eq

private lemma cleared (u : Gˣ) (j k : ℤ) (n : ℕ) :
    clearsCircle n (expression u j k) ↔ 5^j.natAbs * 13^k.natAbs ∣ n := by
  let d := 5^j.natAbs * 13^k.natAbs
  let t := u.val*numerator A B j*numerator C D k
  have val : (t:ℂ)=d*expression u j k := by
    dsimp only [t,d,expression,g,h]
    simp only [GaussianInt.toComplex_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [signedNum A B 5 (by decide) (by decide),signedNum C D 13 (by decide) (by decide)]; ring
  constructor
  · rintro ⟨w,hw⟩; have e : (n:G)*t=(d:G)*w := by
      apply GaussianInt.toComplex_injective
      calc _ = (n:ℂ)*(t:ℂ) := by rw [map_mul,map_natCast]
           _ = (d:ℂ)*(w:ℂ) := by rw [val,hw]; ring
           _ = _ := by rw [map_mul,map_natCast]
    have cop : IsCoprime (d:ℤ) (Int.gcd t.re t.im : ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr; rw [Int.natAbs_natCast,Int.natAbs_natCast]
      apply Nat.coprime_of_dvd; intro p pp pd pg
      change p ∣ 5^j.natAbs*13^k.natAbs at pd
      have alt : p=5 ∨ p=13 := by
        rcases pp.dvd_mul.mp pd with v|v
        · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
            (pp.dvd_of_dvd_pow v)).resolve_left pp.ne_one)
        · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 13)).mp
            (pp.dvd_of_dvd_pow v)).resolve_left pp.ne_one)
      have both := Int.dvd_coe_gcd_iff.mp (Int.natCast_dvd_natCast.mpr pg)
      obtain ⟨a,ha⟩ := both.1; obtain ⟨b,hb⟩ := both.2
      exact primitiveNum u j k p alt ⟨⟨a,b⟩,by change t=(p:G)*⟨a,b⟩; ext <;> simp [ha,hb]⟩
    have rr : (d:ℤ) ∣ n*t.re := ⟨w.re,by simpa using congrArg Zsqrtd.re e⟩
    have ii : (d:ℤ) ∣ n*t.im := ⟨w.im,by simpa using congrArg Zsqrtd.im e⟩
    have gcd : (d:ℤ) ∣ n*(Int.gcd t.re t.im:ℤ) := by
      rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_left rr _) (dvd_mul_of_dvd_left ii _)
    exact Int.natCast_dvd_natCast.mp (cop.dvd_of_dvd_mul_right gcd)
  · rintro ⟨m,rfl⟩; refine ⟨(m:G)*t,?_⟩
    change GaussianInt.toComplex (_*_) = _
    rw [map_mul,map_natCast,val]; push_cast; dsimp [d]; push_cast; ring


private lemma exprOne (u : Gˣ) (j k : ℤ) (eq : expression u j k = 1) : j=0 ∧ k=0 ∧ u=1 := by
  have h : clearsCircle 1 (expression u j k) := ⟨1,by simp [eq]⟩
  have dv := Nat.dvd_one.mp ((cleared u j k 1).mp h)
  have p := Nat.eq_one_of_mul_eq_one_right dv; have q := Nat.eq_one_of_mul_eq_one_left dv
  have hj : j.natAbs = 0 := by by_contra hn; have z := one_lt_pow₀ (by decide : 1<(5:ℕ)) hn; omega
  have hk : k.natAbs = 0 := by by_contra hn; have z := one_lt_pow₀ (by decide : 1<(13:ℕ)) hn; omega
  obtain rfl := Int.natAbs_eq_zero.mp hj; obtain rfl := Int.natAbs_eq_zero.mp hk
  simp only [expression,zpow_zero,mul_one] at eq
  refine ⟨rfl,rfl,Units.ext (GaussianInt.toComplex_injective ?_)⟩; simpa using eq
private lemma exprInj : Function.Injective (fun v : Gˣ × ℤ × ℤ ↦ expression v.1 v.2.1 v.2.2) := by
  rintro ⟨u,j,k⟩ ⟨v,l,m⟩ eq
  have g0 : g≠0 := div_ne_zero
    ((map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide))
    ((map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide))
  have h0 : h≠0 := div_ne_zero
    ((map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide))
    ((map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide))
  let hom := Units.map GaussianInt.toComplex.toMonoidHom
  have uval : GaussianInt.toComplex (u/v).val = (u.val:ℂ)/(v.val:ℂ) := by
    change (((hom (u/v) : ℂˣ) : ℂ)) = _; rw [map_div,Units.val_div_eq_div_val]; rfl
  have kernel : expression (u/v) (j-l) (k-m)=1 := by
    rw [expression,uval,zpow_sub₀ g0,zpow_sub₀ h0]
    rw [show (u.val:ℂ)/(v.val:ℂ)*(g^j/g^l)*(h^k/h^m) = expression u j k/expression v l m by
      dsimp [expression]; ring]
    change expression u j k=expression v l m at eq; rw [eq,div_self]
    exact mul_ne_zero (mul_ne_zero (v.isUnit.map GaussianInt.toComplex).ne_zero
      (zpow_ne_zero _ g0)) (zpow_ne_zero _ h0)
  obtain ⟨x,y,z⟩ := exprOne _ _ _ kernel
  obtain rfl := sub_eq_zero.mp x; obtain rfl := sub_eq_zero.mp y; obtain rfl := div_eq_one.mp z; rfl
private lemma normExpr (u : Gˣ) (j k : ℤ) : normSq (expression u j k)=1 := by
  have eq (v : Gˣ) : normSq (v.val:ℂ)=1 := by
    rw [← GaussianInt.intCast_real_norm]; have w := Zsqrtd.norm_eq_one_iff.mpr v.isUnit
    have e := GaussianInt.norm_nonneg v.val; norm_cast; omega
  have z (a b : G) (e : a.norm=b.norm) (nz : a.norm≠0) : normSq ((a:ℂ)/b)=1 := by
    rw [map_div₀,← GaussianInt.intCast_real_norm,← GaussianInt.intCast_real_norm,e,div_self]
    exact_mod_cast e ▸ nz
  have gg : normSq g=1 := z A B (by decide) (by decide)
  have hh : normSq h=1 := z C D (by decide) (by decide)
  simp [expression,map_zpow₀,gg,hh,eq]
private def level (a b : ℕ) := {z : ℂ | normSq z=1 ∧ ∀ n,clearsCircle n z ↔ 5^a*13^b∣n}
private def coordinate (n : ℕ) := {j : ℤ // j.natAbs=n}
private lemma size (n : ℕ) : Nat.card (coordinate n) = if n=0 then 1 else 2 := by
  cases n with
  | zero =>
    let e : coordinate 0 ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0,rfl⟩,
        left_inv := fun x ↦ Subtype.ext (Int.natAbs_eq_zero.mp x.2).symm,
        right_inv := fun _ ↦ rfl }
    simpa using Nat.card_congr e
  | succ n =>
    let f (x : Bool) : coordinate (n+1) := if x then ⟨(n+1:ℕ),rfl⟩ else ⟨Int.negSucc n,rfl⟩
    have bij : Function.Bijective f := by
      constructor
      · rintro (_|_) (_|_) eq <;> first
          | rfl
          | have z := congrArg Subtype.val eq; dsimp [f] at z; omega
      · rintro ⟨j,hj⟩; cases j with
        | ofNat v => change v=n+1 at hj; subst v; exact ⟨true,rfl⟩
        | negSucc v => change v+1=n+1 at hj; obtain rfl := Nat.succ.inj hj; exact ⟨false,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij)]; simp
private lemma unitSize : Nat.card Gˣ = 4 := by
  let f (i : Fin 4) : Gˣ := (show IsUnit (unitVal i) by
    rw [gaussianInt_isUnit_iff]; fin_cases i <;> decide).unit
  have bij : Function.Bijective f := by
    constructor
    · intro i j h; apply unitVal_inj; simpa [f] using congrArg Units.val h
    · intro u; obtain ⟨i,hi⟩ := unitVal_complete _ u.isUnit
      exact ⟨i,Units.ext (by simpa [f] using hi)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_fin]
private lemma levelSize (a b : ℕ) :
    (level a b).ncard = 4*(if a=0 then 1 else 2)*(if b=0 then 1 else 2) := by
  classical
  let f (c : Gˣ × coordinate a × coordinate b) : level a b :=
    ⟨expression c.1 c.2.1.val c.2.2.val,normExpr ..,fun n ↦ by
      simpa only [c.2.1.2,c.2.2.2] using cleared c.1 c.2.1.val c.2.2.val n⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨u,j,k⟩ ⟨v,l,m⟩ eq
      have E : (u,j.val,k.val)=(v,l.val,m.val) := exprInj (congrArg Subtype.val eq)
      simp only [Prod.mk.injEq] at E ⊢; exact ⟨E.1,Subtype.ext E.2.1,Subtype.ext E.2.2⟩
    · rintro ⟨z,hn,hd⟩; obtain ⟨u,j,k,e⟩ := generate hn ((hd _).mpr dvd_rfl); subst z
      have test (n : ℕ) := (cleared u j k n).symm.trans (hd n)
      have eq : 5^j.natAbs*13^k.natAbs=5^a*13^b :=
        Nat.dvd_antisymm ((test _).mpr dvd_rfl) ((test _).mp dvd_rfl)
      have eq5 := congrArg (fun n : ℕ ↦ n.factorization 5) eq
      have eq13 := congrArg (fun n : ℕ ↦ n.factorization 13) eq
      have five : j.natAbs=a := by
        simpa [Nat.factorization_mul,Nat.factorization_pow,
          Nat.Prime.factorization (by decide : Nat.Prime 5),
          Nat.Prime.factorization (by decide : Nat.Prime 13)] using eq5
      have thirteen : k.natAbs=b := by
        simpa [Nat.factorization_mul,Nat.factorization_pow,
          Nat.Prime.factorization (by decide : Nat.Prime 5),
          Nat.Prime.factorization (by decide : Nat.Prime 13)] using eq13
      exact ⟨(u,⟨j,five⟩,⟨k,thirteen⟩),rfl⟩
  rw [← Nat.card_coe_set_eq,Nat.card_congr (Equiv.ofBijective f bij).symm,Nat.card_prod,
    Nat.card_prod,unitSize,size,size]; ring

/-- **Rational unit-circle coordinates at five and thirteen.**
Identify $(x,y)$ with $x+iy$. Every point of norm one with a common denominator supported on five
and thirteen is uniquely $i^k\alpha^m\beta^n$ with $\alpha=(3+4i)/5$, $\beta=(5+12i)/13$, $0\le k<4$
and $m,n\in\mathbb Z$, and its least common denominator is $5^{|m|}13^{|n|}$. When both exponents
are positive there are sixteen points, when just one is positive there are eight, and at denominator
one there are four.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 2, §§1.1–1.3,
pp. 31–34,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=31>.
Clark gives the two primitive triples and the passage to the rational circle. The unique
coordinates and the exact denominator counts are derived here. -/
public theorem unit_circle_five_thirteen_denominator_coordinates :
    let g := (3+4*Complex.I)/5; let h := (5+12*Complex.I)/13
    (∀ z : ℂ, Complex.normSq z=1 ∧ (∃ a b : ℕ,clearsCircle (5^a*13^b) z) ↔
      ∃! c : GaussianIntˣ × ℤ × ℤ, z=(c.1.val:ℂ)*g^c.2.1*h^c.2.2) ∧
    (∀ (u : GaussianIntˣ) (j k : ℤ) (n : ℕ), clearsCircle n ((u.val:ℂ)*g^j*h^k) ↔
      5^j.natAbs*13^k.natAbs ∣ n) ∧
    (∀ a b : ℕ, Set.ncard {z : ℂ | Complex.normSq z=1 ∧ ∀ n, clearsCircle n z ↔ 5^a*13^b∣n}=
      4*(if a=0 then 1 else 2)*(if b=0 then 1 else 2)) ∧
    (∀ x y : ℕ, x^2+y^2=65^2 → x.Coprime y →
      (min x y,max x y)=(16,63) ∨ (min x y,max x y)=(33,56)) := by
  have G5 : g=(3+4*Complex.I)/5 := by
    dsimp [g]
    apply (div_eq_div_iff (by
      exact (map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide)) (by norm_num)).mpr
    norm_num [GaussianInt.toComplex_def]; ring_nf; simp [Complex.I_sq]; ring
  have G13 : h=(5+12*Complex.I)/13 := by
    dsimp [h]
    apply (div_eq_div_iff (by
      exact (map_ne_zero_iff _ GaussianInt.toComplex_injective).mpr (by decide)) (by norm_num)).mpr
    norm_num [GaussianInt.toComplex_def]; ring_nf; simp [Complex.I_sq]; ring
  dsimp only; rw [← G5,← G13]
  refine ⟨?_,cleared,levelSize,?_⟩
  · intro z; constructor
    · rintro ⟨hn,a,b,d⟩; obtain ⟨u,j,k,e⟩ := generate hn d; refine ⟨(u,j,k),e,?_⟩
      intro c eq; exact exprInj (eq.symm.trans e)
    · rintro ⟨⟨u,j,k⟩,e,_⟩; rw [e]; exact ⟨normExpr ..,j.natAbs,k.natAbs,(cleared ..).mpr dvd_rfl⟩
  · intro x y eq cop; have a : x<66 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) x]
    have b : y<66 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) y]
    exact (by decide +kernel : ∀ x y : Fin 66, x.val^2+y.val^2=65^2 → x.val.Coprime y.val →
      (min x.val y.val,max x.val y.val)=(16,63) ∨ (min x.val y.val,max x.val y.val)=(33,56))
      ⟨x,a⟩ ⟨y,b⟩ eq cop

end
end MetaMathlibExt
