/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic

namespace MetaMathlibExt
namespace AugmentedOrders
public local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev O := ℤ_[5]
private abbrev V := Fin 4 → O
private def vec {R : Type*} [CommRing R] (j : Bool) (a b c d : R) : Fin 4 → R :=
  ![a,a+5*b,a+5*c,if j then a+5*b+5*c+25*d else a]
/-- The triple order (with the first coordinate repeated) and the four-coordinate square order. -/
public noncomputable def order (j : Bool) : Subalgebra ℤ_[5] (Fin 4 → ℤ_[5]) where
  carrier := {z | ∃ a b c d,z=vec j a b c d}
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨u,v,w,t,rfl⟩; refine ⟨a+u,b+v,c+w,d+t,?_⟩
    funext i; fin_cases i <;> cases j <;> dsimp [vec] <;> ring
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨u,v,w,t,rfl⟩
    refine ⟨a*u,a*v+u*b+5*b*v,a*w+u*c+5*c*w,
      a*t+u*d+b*w+c*v+5*((b+c)*t+d*(v+w))+25*d*t,?_⟩
    funext i; fin_cases i <;> cases j <;> dsimp [vec] <;> ring
  algebraMap_mem' a := ⟨a,0,0,0,by funext i; fin_cases i <;> cases j <;> dsimp [vec] <;> ring⟩
private noncomputable def at' (j : Bool) (i : Fin 4) : order j →ₐ[O] O :=
  (Pi.evalAlgHom O (fun _ : Fin 4 => O) i).comp (order j).val
/-- Augmentation by the first coordinate. -/
public noncomputable def augmentation (j : Bool) : order j →ₐ[ℤ_[5]] ℤ_[5] := at' j 0
private noncomputable abbrev I (j : Bool) := RingHom.ker (augmentation j).toRingHom
/-- The linear combination a+bX+cY+dXY in the chosen algebra. -/
public noncomputable def dot (j : Bool) (a b c d : ℤ_[5]) : order j := ⟨vec j a b c d,a,b,c,d,rfl⟩
private lemma rep (j) (x : order j) : ∃ a b c d,x=dot j a b c d := by
  obtain ⟨a,b,c,d,h⟩ := x.prop; exact ⟨a,b,c,d, Subtype.ext h⟩
private lemma aug (j) (a b c d : O) : augmentation j (dot j a b c d)=a := rfl
private lemma coordMem (j) (z : V) : z∈order j ↔
    5∣z 1-z 0 ∧ 5∣z 2-z 0 ∧ (if j then 25∣z 0+z 3-z 1-z 2 else z 3=z 0) := by
  constructor
  · rintro ⟨a,b,c,d,rfl⟩; refine ⟨⟨b,by dsimp [vec]; ring⟩,⟨c,by dsimp [vec]; ring⟩,?_⟩
    cases j
    · rfl
    · exact ⟨d,by dsimp [vec]; ring⟩
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩,hd⟩; cases j
    · refine ⟨z 0,b,c,0,?_⟩; funext i; fin_cases i
      · rfl
      · change z 1=z 0+5*b; linear_combination hb
      · change z 2=z 0+5*c; linear_combination hc
      · exact hd
    · obtain ⟨d,hd⟩ := hd; refine ⟨z 0,b,c,d,?_⟩; funext i; fin_cases i
      · rfl
      · change z 1=z 0+5*b; linear_combination hb
      · change z 2=z 0+5*c; linear_combination hc
      · change z 3=z 0+5*b+5*c+25*d; linear_combination hb+hc+hd
/-- The first generator, with X²=5X. -/
public noncomputable def X (j) := dot j 0 1 0 0
/-- The second generator, with Y²=5Y. -/
public noncomputable def Y (j) := dot j 0 0 1 0
private lemma xI (j) : X j∈I j := rfl
private lemma yI (j) : Y j∈I j := rfl
private lemma basis (j) (a b c d : O) : dot j a b c d=
    algebraMap O _ a+b • X j+c • Y j+d • (X j*Y j) := by
  apply Subtype.ext; funext i; fin_cases i <;> cases j <;> dsimp [dot,X,Y,vec] <;> ring
private lemma sq (j) : X j*X j=(5:O) • X j ∧ Y j*Y j=(5:O) • Y j := by
  constructor <;> apply Subtype.ext <;> funext i <;> fin_cases i <;> cases j <;>
    dsimp [X,Y,dot,vec] <;> ring
private lemma side (j) (i : Fin 4) (hi : i = 1 ∨ i = 2) : I j^2 ≤
    (Ideal.span ({(25:O)} : Set O)).comap (at' j i).toRingHom := by
  have div (x : order j) (hx : x∈I j) : (5:O)∣at' j i x := by
    obtain ⟨a,b,c,d,rfl⟩ := rep j x; change a=0 at hx; subst a; rcases hi with rfl|rfl
    · exact ⟨b,by change 0+5*b=5*b; ring⟩
    · exact ⟨c,by change 0+5*c=5*c; ring⟩
  rw [pow_two,Ideal.mul_le]; intro x hx y hy
  obtain ⟨b,hb⟩ := div x hx; obtain ⟨c,hc⟩ := div y hy
  change at' j i (x*y)∈Ideal.span {(25:O)}
  rw [map_mul,hb,hc,Ideal.mem_span_singleton]; exact ⟨b*c,by ring⟩
private lemma squareTest (j) (b c d : O) : dot j 0 b c d∈I j^2 ↔ 5∣b ∧ 5∣c := by
  constructor
  · intro h
    have get (u : O) (hh : (25:O)∣0+5*u) : (5:O)∣u := by
      obtain ⟨v,hv⟩ := hh; refine ⟨v,?_⟩; apply mul_left_cancel₀ (by norm_num : (5:O)≠0)
      linear_combination hv
    exact ⟨get b (Ideal.mem_span_singleton.mp (side j 1 (Or.inl rfl) h)),
      get c (Ideal.mem_span_singleton.mp (side j 2 (Or.inr rfl) h))⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩; rw [basis,map_zero,zero_add]
    have e (z : order j) (h : z∈I j) (w : O) (hs : z*z=(5:O) • z) : (5*w) • z∈I j^2 := by
      rw [mul_comm,mul_smul,←hs,pow_two]
      exact ((I j*I j).restrictScalars O).smul_mem w (Ideal.mul_mem_mul h h)
    exact (I j^2).add_mem ((I j^2).add_mem (e _ (xI j) _ (sq j).1) (e _ (yI j) _ (sq j).2))
      (((I j^2).restrictScalars O).smul_mem d (pow_two (I j) ▸ Ideal.mul_mem_mul (xI j) (yI j)))

private noncomputable def coef (j) : O × O →ₗ[O] I j where
  toFun u := ⟨dot j 0 u.1 u.2 0,rfl⟩
  map_add' x y := by apply Subtype.ext; apply Subtype.ext; funext i; fin_cases i <;> cases j <;>
                       dsimp [dot,vec] <;> ring
  map_smul' k x := by apply Subtype.ext; apply Subtype.ext; funext i; fin_cases i <;> cases j <;>
                        dsimp [dot,vec] <;> ring
private noncomputable abbrev ct (j) := ((I j).toCotangent.restrictScalars O).comp (coef j)
private lemma ontoCt (j) : Function.Surjective (ct j) := by
  intro x; obtain ⟨w,rfl⟩ := (I j).toCotangent_surjective x
  obtain ⟨a,b,c,d,h⟩ := rep j w.val; have hz := w.prop; rw [h] at hz; change a=0 at hz; subst a
  refine ⟨(b,c),?_⟩; change (I j).toCotangent _=(I j).toCotangent w
  rw [Ideal.toCotangent_eq]; change dot j 0 b c 0-w.val∈I j^2; rw [h]
  have eq : dot j 0 b c 0-dot j 0 b c d=dot j 0 0 0 (-d) := by
    apply Subtype.ext; funext i; fin_cases i <;> cases j <;> dsimp [dot,vec] <;> ring
  rw [eq]; exact (squareTest ..).mpr ⟨dvd_zero _,dvd_zero _⟩
/-- Residue scalar action by reduction modulo five. -/
public noncomputable instance residueAction : Algebra ℤ_[5] (ZMod 5) :=
  (PadicInt.toZMod (p:=5)).toAlgebra
private noncomputable def rr : O × O →ₗ[O] ZMod 5 × ZMod 5 where
  toFun x := (PadicInt.toZMod x.1,PadicInt.toZMod x.2)
  map_add' _ _ := Prod.ext (map_add ..) (map_add ..)
  map_smul' _ _ := Prod.ext (map_mul ..) (map_mul ..)
private lemma redZero (u : O) : PadicInt.toZMod u=0 ↔ 5∣u := by
  change u∈RingHom.ker (PadicInt.toZMod (p:=5)) ↔ _
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]; norm_num
private noncomputable def cot (j) : (I j).Cotangent ≃ₗ[O] ZMod 5 × ZMod 5 := by
  have eq : LinearMap.ker (ct j)=LinearMap.ker rr := by
    ext u; change (I j).toCotangent (coef j u)=0 ↔ (PadicInt.toZMod u.1,PadicInt.toZMod u.2)=0
    rw [Ideal.toCotangent_eq_zero,Prod.mk_eq_zero]; exact (squareTest j u.1 u.2 0).trans
      (and_congr (redZero _).symm (redZero _).symm)
  have sur : Function.Surjective rr := fun x => ⟨((x.1.val:O),(x.2.val:O)),by
    apply Prod.ext <;> change PadicInt.toZMod ((_:ℕ):O)=_ <;>
      rw [map_natCast,ZMod.natCast_zmod_val]⟩
  exact ((ct j).quotKerEquivOfSurjective (ontoCt j)).symm.trans
    ((Submodule.quotEquivOfEq _ _ eq).trans (rr.quotKerEquivOfSurjective sur))
private lemma annih (j) : Ideal.map (augmentation j).toRingHom (I j).annihilator=
    Ideal.span ({if j then 25 else (5:O)} : Set O) := by
  have sur : Function.Surjective (augmentation j).toRingHom := fun a => ⟨dot j a 0 0 0,rfl⟩
  ext a; rw [Ideal.mem_map_iff_of_surjective _ sur,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,h,rfl⟩; obtain ⟨a,b,c,d,rfl⟩ := rep j z
    have u := Submodule.mem_annihilator.mp h (X j) (xI j)
    have v := Submodule.mem_annihilator.mp h (Y j) (yI j)
    have ev (i : Fin 4) := congrArg (fun w : order j => w.val i) u
    have h1 : (a+5*b)*5=0 := by convert ev 1 using 1; dsimp [X,dot,vec]; ring
    have h2 : (a+5*c)*5=0 := by
      convert congrArg (fun w : order j => w.val 2) v using 1; dsimp [Y,dot,vec]; ring
    have b' := (mul_eq_zero.mp h1).resolve_right (by norm_num)
    have c' := (mul_eq_zero.mp h2).resolve_right (by norm_num)
    cases j
    · exact ⟨-b,by change a=5*(-b); linear_combination b'⟩
    · have h3 : (a+5*b+5*c+25*d)*5=0 := by convert ev 3 using 1; dsimp [X,dot,vec]; ring
      have d' := (mul_eq_zero.mp h3).resolve_right (by norm_num)
      exact ⟨d,by change a=25*d; linear_combination b'+c'-d'⟩
  · rintro ⟨q,rfl⟩; cases j
    · refine ⟨dot false (5*q) (-q) (-q) 0,?_,rfl⟩; apply Submodule.mem_annihilator.mpr
      intro z hz; obtain ⟨a,b,c,d,rfl⟩ := rep false z; change a=0 at hz; subst a
      apply Subtype.ext; funext i; fin_cases i <;> dsimp [dot,vec] <;> ring
    · refine ⟨dot true (25*q) (-5*q) (-5*q) q,?_,rfl⟩; apply Submodule.mem_annihilator.mpr
      intro z hz; obtain ⟨a,b,c,d,rfl⟩ := rep true z; change a=0 at hz; subst a
      apply Subtype.ext; funext i; fin_cases i <;> dsimp [dot,vec] <;> ring
private noncomputable def parametrise : (Fin 4 → O) ≃ₗ[O] order true := by
  let l : (Fin 4 → O) →ₗ[O] order true := {
    toFun := fun u => dot true (u 0) (u 1) (u 2) (u 3)
    map_add' := fun u v => by apply Subtype.ext; funext i; fin_cases i <;> dsimp [dot,vec] <;> ring
    map_smul' := fun k u => by
      apply Subtype.ext; funext i; fin_cases i <;> dsimp [dot,vec] <;> ring }
  apply LinearEquiv.ofBijective l
  constructor
  · apply (injective_iff_map_eq_zero l).mpr; intro z h
    have s (i : Fin 4) := congrArg (fun w : order true => w.val i) h
    have h0 : z 0=0 := s 0
    have h1 : z 0+5*z 1=0 := s 1; rw [h0,zero_add,mul_eq_zero] at h1
    have h2 : z 0+5*z 2=0 := s 2; rw [h0,zero_add,mul_eq_zero] at h2
    have e1 := h1.resolve_left (by norm_num); have e2 := h2.resolve_left (by norm_num)
    have h3 : z 0+5*z 1+5*z 2+25*z 3=0 := s 3
    rw [h0,e1,e2,mul_zero,add_zero,add_zero,zero_add,mul_eq_zero] at h3
    have e3 := h3.resolve_left (by norm_num); funext i; fin_cases i <;> assumption
  · intro z; obtain ⟨a,b,c,d,rfl⟩ := rep true z; exact ⟨![a,b,c,d],rfl⟩
private lemma topCoeff (a b c d : O) : parametrise.symm (dot true a b c d) 3=d := by
  have eq : dot true a b c d=parametrise ![a,b,c,d] := rfl
  rw [eq,parametrise.symm_apply_apply]; rfl
private noncomputable def functional (u : order true) : Module.Dual O (order true) :=
  ((LinearMap.proj 3).comp parametrise.symm.toLinearMap).comp (Algebra.lmul O (order true) u)
private lemma value (a b c d u v w t : O) : functional (dot true a b c d) (dot true u v w t)=
    a*t+u*d+b*w+c*v+5*((b+c)*t+d*(v+w))+25*d*t := by
  change parametrise.symm (dot true a b c d*dot true u v w t) 3=_
  convert topCoeff (a*u) (a*v+u*b+5*b*v) (a*w+u*c+5*c*w) _ using 2
  apply Subtype.ext; funext i; fin_cases i <;> dsimp [dot,vec] <;> ring


private noncomputable def form : order true →ₗ[O] Module.Dual O (order true) where
  toFun := functional
  map_add' u v := by
    apply LinearMap.ext; intro w; change parametrise.symm ((u+v)*w) 3=_; rw [add_mul,map_add]; rfl
  map_smul' k u := by
    apply LinearMap.ext; intro w; change parametrise.symm ((k • u)*w) 3=_
    rw [smul_mul_assoc,map_smul]; rfl
private noncomputable def gorenstein : order true ≃ₗ[O] Module.Dual O (order true) := by
  apply LinearEquiv.ofBijective form
  constructor
  · apply (injective_iff_map_eq_zero form).mpr; intro z zero
    obtain ⟨a,b,c,d,rfl⟩ := rep true z
    have h (u v w t : O) : a*t+u*d+b*w+c*v+5*((b+c)*t+d*(v+w))+25*d*t=0 :=
      (value a b c d u v w t).symm.trans (congrArg (fun f : Module.Dual O (order true) => f
        (dot true u v w t)) zero)
    have ed := h 1 0 0 0; have ec := h 0 1 0 0; have eb := h 0 0 1 0; have ea := h 0 0 0 1
    simp only [mul_zero,one_mul,mul_one,add_zero,zero_add,zero_mul] at ed ec eb ea
    subst d; simp only [add_zero,mul_zero] at ec eb ea; subst c; subst b
    simp only [add_zero,mul_zero] at ea; subst a
    apply Subtype.ext; funext i; fin_cases i <;> dsimp [dot,vec] <;> ring
  · intro f; let r := f 1; let s := f (X true); let t := f (Y true); let u := f (X true*Y true)
    refine ⟨dot true (u-5*(s+t)+25*r) (t-5*r) (s-5*r) r,?_⟩
    apply LinearMap.ext; intro z; obtain ⟨a,b,c,d,rfl⟩ := rep true z
    change functional _ _=_; rw [value]
    have expan : f (dot true a b c d)=a*r+b*s+c*t+d*u := by
      rw [basis,show algebraMap O (order true) a=a • (1:order true) from
        Algebra.algebraMap_eq_smul_one a]
      simp only [map_add,map_smul,smul_eq_mul]; rfl
    rw [expan]; ring
private lemma assocDual (a b c : order true) : gorenstein (a*b) c=gorenstein b (a*c) := by
  change parametrise.symm ((a*b)*c) 3=parametrise.symm (b*(a*c)) 3; rw [mul_assoc,mul_left_comm]
private lemma dualBasis (i j : Fin 4) :
    let e : Fin 4 → order true := ![1,X true,Y true,X true*Y true]
    let f : Fin 4 → order true := ![dot true 25 (-5) (-5) 1,dot true (-5) 0 1 0,
      dot true (-5) 1 0 0,dot true 1 0 0 0]
    gorenstein (f i) (e j)=if i=j then 1 else 0 := by
  dsimp only; change functional _ _=_
  have id : (1:order true)=dot true 1 0 0 0 := by
    apply Subtype.ext; funext k; fin_cases k <;> dsimp [dot,vec] <;> ring
  have xy : X true*Y true=dot true 0 0 0 1 := by
    apply Subtype.ext; funext k; fin_cases k <;> dsimp [X,Y,dot,vec] <;> ring
  fin_cases i <;> fin_cases j
  · change functional (dot true 25 (-5) (-5) 1) (1:order true)=1
    rw [id,value]; norm_num
  · change functional (dot true 25 (-5) (-5) 1) (X true)=0
    rw [X,value]; norm_num
  · change functional (dot true 25 (-5) (-5) 1) (Y true)=0
    rw [Y,value]; norm_num
  · change functional (dot true 25 (-5) (-5) 1) (X true*Y true)=0
    rw [xy,value]; norm_num
  · change functional (dot true (-5) 0 1 0) (1:order true)=0
    rw [id,value]; norm_num
  · change functional (dot true (-5) 0 1 0) (X true)=1
    rw [X,value]; norm_num
  · change functional (dot true (-5) 0 1 0) (Y true)=0
    rw [Y,value]; norm_num
  · change functional (dot true (-5) 0 1 0) (X true*Y true)=0
    rw [xy,value]; norm_num
  · change functional (dot true (-5) 1 0 0) (1:order true)=0
    rw [id,value]; norm_num
  · change functional (dot true (-5) 1 0 0) (X true)=0
    rw [X,value]; norm_num
  · change functional (dot true (-5) 1 0 0) (Y true)=1
    rw [Y,value]; norm_num
  · change functional (dot true (-5) 1 0 0) (X true*Y true)=0
    rw [xy,value]; norm_num
  · change functional (dot true 1 0 0 0) (1:order true)=0
    rw [id,value]; norm_num
  · change functional (dot true 1 0 0 0) (X true)=0
    rw [X,value]; norm_num
  · change functional (dot true 1 0 0 0) (Y true)=0
    rw [Y,value]; norm_num
  · change functional (dot true 1 0 0 0) (X true*Y true)=1
    rw [xy,value]; norm_num

private lemma coeffInj (j) (a b c d u v w t : O) (h : dot j a b c d = dot j u v w t) :
    a=u ∧ b=v ∧ c=w ∧ (j=true → d=t) := by
  have atI (i : Fin 4) := congrArg (fun x : order j => x.val i) h
  have ha : a=u := atI 0; subst u
  have f (p q : O) (e : a+5*p=a+5*q) : p=q :=
    mul_left_cancel₀ (by norm_num : (5:O)≠0) (add_left_cancel e)
  have hb := f b v (atI 1); have hc := f c w (atI 2); subst v; subst w
  refine ⟨rfl,rfl,rfl,?_⟩; rintro rfl
  have e : a+5*b+5*c+25*d=a+5*b+5*c+25*t := atI 3
  exact mul_left_cancel₀ (by norm_num : (25:O)≠0) (add_left_cancel e)
private lemma fiveMul (j) (a b c d : O) :
    (5:order j)*dot j a b c d=dot j (5*a) (5*b) (5*c) (5*d) := by
  have eq : (5:order j)=algebraMap O (order j) 5 := (map_ofNat ..).symm
  rw [eq,←Algebra.smul_def]; apply Subtype.ext
  funext i; fin_cases i <;> cases j <;> dsimp [dot,vec] <;> ring
private lemma fiveDvd (j) (a b c d : O) : (5:order j)∣dot j a b c d ↔
    5∣a ∧ 5∣b ∧ 5∣c ∧ (j=true → 5∣d) := by
  constructor
  · rintro ⟨z,h⟩; obtain ⟨u,v,w,t,rfl⟩ := rep j z; rw [fiveMul] at h
    obtain ⟨p,q,r,s⟩ := coeffInj _ _ _ _ _ _ _ _ _ h
    exact ⟨⟨u,p⟩,⟨v,q⟩,⟨w,r⟩,fun j => ⟨t,s j⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,hs⟩; cases j
    · exact ⟨dot false u v w 0,by rw [fiveMul]; rfl⟩
    · obtain ⟨t,rfl⟩ := hs rfl; exact ⟨dot true u v w t,(fiveMul ..).symm⟩
private lemma socle (j) (a b c d : O) : ((5:order j)∣X j*dot j a b c d ∧
    (5:order j)∣Y j*dot j a b c d) ↔ 5∣a ∧ (j=true → 5∣b ∧ 5∣c) := by
  have x : X j*dot j a b c d=dot j 0 (a+5*b) 0 (c+5*d) := by
    apply Subtype.ext; funext i; fin_cases i <;> cases j <;> dsimp [dot,X,vec] <;> ring
  have y : Y j*dot j a b c d=dot j 0 0 (a+5*c) (b+5*d) := by
    apply Subtype.ext; funext i; fin_cases i <;> cases j <;> dsimp [dot,Y,vec] <;> ring
  have dz (u v : O) : 5∣u+5*v ↔ 5∣u := dvd_add_left (dvd_mul_right _ _)
  rw [x,y,fiveDvd,fiveDvd]; simp only [dvd_zero,true_and,dz]; tauto

end AugmentedOrders
open AugmentedOrders
attribute [local instance] AugmentedOrders.primeFive

/-- **Two augmented orders with the same cotangent space and different congruence ideals.**
Over O=ℤ₅ let A₃={(a,b,c)∈O³ : a≡b≡c mod 5}, and let A₄ consist of (a,b,c,d)∈O⁴ with
all four coordinates equal modulo 5 and a+d≡b+c mod 25. Augment by projection to a and
write I for its kernel. In both rings I/I²≅𝔽₅². The congruence ideals π(Ann I) are (5)
and (25), respectively, so their quotient lengths are one and two. For A₄ take the basis
1,X,Y,XY with X²=5X and Y²=5Y. The coefficient of XY in uv gives an A₄-linear isomorphism
from A₄ to its O-linear dual. The basis dual to 1,X,Y,XY is XY−5X−5Y+25, Y−5, X−5, 1.
Modulo 5 the common annihilator of X and Y has dimension two in the triple order and one
in the square order. These computations do not use a complete-intersection criterion.

Source: H. Darmon, F. Diamond and R. Taylor, *Fermat’s Last Theorem*,
[§5.1, Examples 2 and 4, pp. 139–140](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=139)
and [Exercise 5.18, p. 148](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=148). -/
public theorem two_augmented_orders_with_the_same_cotangent_space_and_different_congruence_ideals :
    (∀ j (z : Fin 4 → ℤ_[5]), z∈order j ↔ 5∣z 1-z 0 ∧ 5∣z 2-z 0 ∧
      (if j then 25∣z 0+z 3-z 1-z 2 else z 3=z 0)) ∧
    (∀ j, let I := RingHom.ker (augmentation j).toRingHom
      Nonempty (I.Cotangent ≃ₗ[ℤ_[5]] ZMod 5 × ZMod 5) ∧
      Ideal.map (augmentation j).toRingHom I.annihilator=Ideal.span {if j then 25 else 5}) ∧
    (∀ j (a b c d : ℤ_[5]), ((5:order j)∣X j*dot j a b c d ∧ (5:order j)∣Y j*dot j a b c d) ↔
      5∣a ∧ (j=true → 5∣b ∧ 5∣c)) ∧
    ∃ Φ : order true ≃ₗ[ℤ_[5]] Module.Dual ℤ_[5] (order true),
      (∀ a b c, Φ (a*b) c=Φ b (a*c)) ∧ ∀ i j : Fin 4,
        let e : Fin 4 → order true := ![1,X true,Y true,X true*Y true]
        let f : Fin 4 → order true := ![dot true 25 (-5) (-5) 1,dot true (-5) 0 1 0,
          dot true (-5) 1 0 0,dot true 1 0 0 0]
        Φ (f i) (e j)=if i=j then 1 else 0 :=
  ⟨coordMem,fun j => ⟨⟨cot j⟩,annih j⟩,socle,gorenstein,assocDual,dualBasis⟩

end MetaMathlibExt
