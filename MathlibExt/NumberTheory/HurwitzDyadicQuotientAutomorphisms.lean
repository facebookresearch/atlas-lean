/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HurwitzDyadic

/-- Binary coordinates on the four-element residue field. -/
@[ext] public structure K where
  a : ZMod 2
  b : ZMod 2
deriving DecidableEq, Fintype

@[expose] public def addK (x y : K) : K := ⟨x.a+y.a,x.b+y.b⟩
@[expose] public def mulK (x y : K) : K := ⟨x.a*y.a+x.b*y.b,x.a*y.b+x.b*y.a+x.b*y.b⟩
private def w : K := ⟨0,1⟩
@[expose] public def frob (x : K) : K := ⟨x.a+x.b,x.b⟩
public instance addInstK : Add K := ⟨addK⟩
public instance mulInstK : Mul K := ⟨mulK⟩
public instance zeroInstK : Zero K := ⟨⟨0,0⟩⟩
public instance oneInstK : One K := ⟨⟨1,0⟩⟩
public instance negInstK : Neg K := ⟨id⟩
public instance fourRing : CommRing K where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by decide +kernel
  add_comm := by decide +kernel
  zero_add := by decide +kernel
  add_zero := by decide +kernel
  neg_add_cancel := by decide +kernel
  mul_assoc := by decide +kernel
  mul_comm := by decide +kernel
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  zero_mul := by decide +kernel
  mul_zero := by decide +kernel
/-- Twisted dual numbers, with multiplication past the nilpotent generator acting by Frobenius. -/
@[ext] public structure Dual where
  a : K
  b : K
deriving DecidableEq, Fintype

@[expose] public def addD (x y : Dual) : Dual := ⟨x.a+y.a,x.b+y.b⟩
@[expose] public def mulD (x y : Dual) : Dual := ⟨x.a*y.a,x.a*y.b+x.b*frob y.a⟩
public instance addInstD : Add Dual := ⟨addD⟩
public instance mulInstD : Mul Dual := ⟨mulD⟩
public instance zeroInstD : Zero Dual := ⟨⟨0,0⟩⟩
public instance oneInstD : One Dual := ⟨⟨1,0⟩⟩
public instance negInstD : Neg Dual := ⟨id⟩
private lemma fr_add (x y : K) : frob (x+y)=frob x+frob y :=
  (by decide +kernel : ∀ x y, frob (x+y)=frob x+frob y) x y
private lemma fr_mul (x y : K) : frob (x*y)=frob x*frob y :=
  (by decide +kernel : ∀ x y, frob (x*y)=frob x*frob y) x y
private lemma fr_fr (x : K) : frob (frob x)=x := (by decide +kernel : ∀ x, frob (frob x)=x) x
private lemma fr1 : frob 1=1 := by decide +kernel
private lemma fr0 : frob 0=0 := by decide +kernel
private lemma addA (x y : Dual) : (x+y).a=x.a+y.a := rfl
private lemma addB (x y : Dual) : (x+y).b=x.b+y.b := rfl
private lemma mulA (x y : Dual) : (x*y).a=x.a*y.a := rfl
private lemma mulB (x y : Dual) : (x*y).b=x.a*y.b+x.b*frob y.a := rfl
public instance dualRing : Ring Dual where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by ext <;> simp [addA,addB,add_assoc]
  add_comm x y := by ext <;> simp [addA,addB,add_comm]
  zero_add := by decide +kernel
  add_zero := by decide +kernel
  neg_add_cancel := by decide +kernel
  mul_assoc x y z := by apply Dual.ext <;> simp only [mulA,mulB,fr_mul] <;> ring
  left_distrib x y z := by apply Dual.ext <;> simp only [mulA,mulB,addA,addB,fr_add] <;> ring
  right_distrib x y z := by apply Dual.ext <;> simp only [mulA,mulB,addA,addB] <;> ring
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  zero_mul := by decide +kernel
  mul_zero := by decide +kernel

private def root (c : K) : Dual := ⟨w,c⟩
private def eps : Dual := ⟨0,1⟩
private def twist (s : Bool) (x : K) := if s then frob x else x
private def auto (s : Bool) (t d : K) (x : Dual) : Dual :=
  ⟨twist s x.a,t*(if x.a.b=0 then 0 else 1)+d*twist s x.b⟩
private lemma auto_laws (s : Bool) (t d : K) :
    auto s t d 1=1 ∧ auto s t d 0=0 ∧
    (∀ x y, auto s t d (x+y)=auto s t d x+auto s t d y) ∧
    (∀ x y, auto s t d (x*y)=auto s t d x*auto s t d y) := by
  let D (x : K) := if x.b=0 then (0:K) else 1
  have addT : ∀ s x y, twist s (x+y)=twist s x+twist s y := by decide +kernel
  have mulT : ∀ s x y, twist s (x*y)=twist s x*twist s y := by decide +kernel
  have frT : ∀ s x, twist s (frob x)=frob (twist s x) := by decide +kernel
  have addX : ∀ x y, D (x+y)=D x+D y := by decide +kernel
  have mulX : ∀ s x y, D (x*y)=twist s x*D y+D x*frob (twist s y) := by decide +kernel
  refine ⟨(by decide +kernel : ∀ s t d, auto s t d 1=1) s t d,
    (by decide +kernel : ∀ s t d, auto s t d 0=0) s t d,?_,?_⟩
  · intro x y; apply Dual.ext
    · exact addT ..
    · change t*D (x.a+y.a)+d*twist s (x.b+y.b)=t*D x.a+d*twist s x.b+(t*D y.a+d*twist s y.b)
      rw [addX,addT]; ring
  · intro x y; apply Dual.ext
    · exact mulT ..
    · change t*D (x.a*y.a)+d*twist s (x.a*y.b+x.b*frob y.a)=
        twist s x.a*(t*D y.a+d*twist s y.b)+(t*D x.a+d*twist s x.b)*frob (twist s y.a)
      rw [mulX s,addT,mulT,mulT,frT]; ring
private def autoHom (s : Bool) (t d : K) : Dual →+* Dual where
  toFun := auto s t d
  map_one' := (auto_laws ..).1
  map_zero' := (auto_laws ..).2.1
  map_add' := (auto_laws ..).2.2.1
  map_mul' := (auto_laws ..).2.2.2


private def bit (a : ZMod 2) : Dual := if a=0 then 0 else 1
private def expression (x p e : Dual) := bit x.a.a+bit x.a.b*p+bit x.b.a*e+bit x.b.b*(p*e)
private lemma hom_ext {f g : Dual →+* Dual} (hw : f (root 0) = g (root 0))
    (he : f eps = g eps) : f = g := by
  apply RingHom.ext; intro x
  have hx := (by decide +kernel : ∀ x, x=expression x (root 0) eps) x
  have lit (z : ZMod 2) : f (bit z)=g (bit z) := by unfold bit; split <;> simp
  conv_lhs =>
    rw [hx]; unfold expression
    rw [map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul,hw,he,lit,lit,lit,lit]
  conv_rhs =>
    rw [hx]; unfold expression
    rw [map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
private lemma classification (f : Dual ≃+* Dual) : ∃ (s : Bool) (t d : K), d≠0 ∧
    f.toRingHom=autoHom s t d := by
  have hw : f (root 0)*f (root 0)+f (root 0)+1=0 := by
    rw [←map_mul,←map_add,←map_one f,←map_add,
      show root 0*root 0+root 0+1=0 by decide +kernel,map_zero]
  have he : f eps*f eps=0 := by rw [←map_mul,show eps*eps=0 by decide +kernel,map_zero]
  have ne : f eps≠0 := by
    rw [←map_zero f]; exact fun h => (by decide +kernel : eps≠0) (f.injective h)
  have T := (by decide +kernel : ∀ a b : Dual, a*a+a+1=0 → b*b=0 → b≠0 →
      ∃ s t d, d≠0 ∧ a=auto s t d (root 0) ∧ b=auto s t d eps) _ _ hw he ne
  obtain ⟨s,t,d,hd,ht,he⟩ := T; exact ⟨s,t,d,hd,hom_ext ht he⟩
private def act (f : Dual ≃+* Dual) (c : K) := (f (root c)).b
private lemma act_comp (f g : Dual ≃+* Dual) (c : K) : act (f*g) c=act f (act g c) := by
  obtain ⟨s,t,d,_,hf⟩ := classification f; obtain ⟨r,u,v,_,hg⟩ := classification g
  change (f.toRingHom (g.toRingHom (root c))).b=(f.toRingHom (root ((g.toRingHom (root c)).b))).b
  rw [hf,hg]
  change (auto s t d (auto r u v (root c))).b=(auto s t d (root (auto r u v (root c)).b)).b
  cases r <;> rfl

private def action : (Dual ≃+* Dual) →* Equiv.Perm K where
  toFun f := {
    toFun := act f
    invFun := act f⁻¹
    left_inv := fun x => by rw [←act_comp,inv_mul_cancel]; rfl
    right_inv := fun x => by rw [←act_comp,mul_inv_cancel]; rfl}
  map_one' := Equiv.ext fun x => rfl
  map_mul' f g := Equiv.ext (act_comp f g)
private lemma faithful : Function.Injective action := by
  intro f g he; obtain ⟨s,t,d,hd,hf⟩ := classification f; obtain ⟨r,u,v,hv,hg⟩ := classification g
  have h (k : K) : (auto s t d (root k)).b=(auto r u v (root k)).b := by
    have e := congrArg (fun h : Equiv.Perm K => h k) he
    change (f.toRingHom (root k)).b=(g.toRingHom (root k)).b at e; rwa [hf,hg] at e
  have cert (s r : Bool) (t d u v : K) : d≠0 → v≠0 →
    (∀ k, (auto s t d (root k)).b=(auto r u v (root k)).b) → s=r ∧ t=u ∧ d=v := by
    cases s <;> cases r <;> revert t d u v <;> decide +kernel
  have e := cert s r t d u v hd hv h
  obtain ⟨rfl,rfl,rfl⟩ := e; exact RingEquiv.toRingHom_injective (hf.trans hg.symm)
private noncomputable def autoEquiv (s : Bool) (t d : K) (hd : d ≠ 0) : Dual ≃+* Dual :=
  RingEquiv.ofBijective (autoHom s t d) ((Finite.injective_iff_bijective).mp
    ((by decide +kernel : ∀ s t d, d≠0 → Function.Injective (auto s t d)) s t d hd))
private lemma onto : Function.Surjective action := by
  intro π
  let l : Fin 4 → K := ![0,1,w,w+1]
  have inj : Function.Injective (π ∘ l) :=
    π.injective.comp (by decide +kernel : Function.Injective l)
  have cert : ∀ v : Fin 4 → K, Function.Injective v → ∃ s t d, d≠0 ∧
      ∀ i, (auto s t d (root (l i))).b=v i := by decide +kernel
  obtain ⟨s,t,d,hd,H⟩ := cert (π ∘ l) inj
  refine ⟨autoEquiv s t d hd,Equiv.ext fun x => ?_⟩
  obtain ⟨i,rfl⟩ := (by decide +kernel : Function.Surjective l) x
  exact H i
private noncomputable def groupIso := MulEquiv.ofBijective action ⟨faithful,onto⟩


private def inner (u : Dualˣ) : Dual ≃+* Dual where
  toFun x := (u:Dual)*x*↑u⁻¹
  invFun x := (↑u⁻¹:Dual)*x*(u:Dual)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' x y := by simp [mul_add,add_mul]
  map_mul' x y := by simp [mul_assoc]
private def unitsAction : Dualˣ →* Equiv.Perm K where
  toFun u := action (inner u)
  map_one' := by
    change action (inner 1)=1
    rw [show inner 1=1 by apply RingEquiv.ext; intro x; change 1*x*1=x; simp,map_one]
  map_mul' u v := by
    rw [←map_mul]; apply congrArg action; apply RingEquiv.ext; intro x
    change ((u:Dual)*v)*x*(↑v⁻¹*↑u⁻¹)=(u:Dual)*((v:Dual)*x*↑v⁻¹)*↑u⁻¹; simp [mul_assoc]
private lemma faithfulUnits : Function.Injective unitsAction := by
  apply (injective_iff_map_eq_one _).mpr
  intro u h; have eq : inner u=1 := faithful (h.trans (map_one action).symm)
  have commute (x : Dual) : (u:Dual)*x=x*u := by
    have he := congrArg (fun f : Dual ≃+* Dual => f x) eq
    change (u:Dual)*x*↑u⁻¹=x at he
    simpa [mul_assoc] using congrArg (fun y : Dual => y*(u:Dual)) he
  have non : (u:Dual)≠0 :=
    fun hu => (by decide +kernel : (0:Dual)≠1) (by simpa [hu] using u.mul_inv)
  apply Units.ext; exact (by decide +kernel : ∀ y : Dual, y≠0 → (∀ x, y*x=x*y) → y=1) _ non commute
private lemma unitsCard : Nat.card Dualˣ=12 := by
  classical
  let v := {x : Dual // ∃ y : Dual, x*y=1 ∧ y*x=1}
  let e : Dualˣ ≃ v := {
    toFun := fun u => ⟨u,↑u⁻¹,u.mul_inv,u.inv_mul⟩
    invFun := fun x => ⟨x.1,x.2.choose,x.2.choose_spec.1,x.2.choose_spec.2⟩
    left_inv := fun _ => Units.ext rfl,right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e]
  exact (by decide +kernel : Fintype.card {x : Dual // ∃ y : Dual, x*y=1 ∧ y*x=1}=12)
    |> fun h => (Nat.card_eq_fintype_card).trans h
private noncomputable def unitIso : Dualˣ ≃* alternatingGroup K := by
  let e := MonoidHom.ofInjective faithfulUnits
  have card := Nat.card_congr e.toEquiv
  rw [unitsCard] at card
  have h := unitsAction.range.index_mul_card
  rw [←card,Nat.card_perm,Nat.card_eq_fintype_card,show Fintype.card K=4 by decide +kernel] at h
  have eq := Equiv.Perm.eq_alternatingGroup_of_index_eq_two (G:=unitsAction.range)
    (by norm_num at h; omega)
  exact e.trans (MulEquiv.subgroupCongr eq)


private def sec (c : K) : K →+* Dual where
  toFun x := ⟨x,if x.b=0 then 0 else c⟩
  map_zero' := by decide +revert +kernel
  map_one' := by decide +revert +kernel
  map_add' := by decide +revert +kernel
  map_mul' := by decide +revert +kernel
private def copy (c : K) := (sec c).range
private lemma in_copy (x : Dual) (c : K) : x ∈ copy c ↔ x=0 ∨ x=1 ∨ x=root c ∨ x=root c+1 := by
  change (∃ a : K, sec c a=x) ↔ _
  exact (by decide +kernel : ∀ x c, (∃ a, sec c a=x) ↔
    x=0 ∨ x=1 ∨ x=root c ∨ x=root c+1) x c
private lemma copies_inj : Function.Injective copy := by
  intro c d h; have m : root c ∈ copy c := (in_copy ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  rw [h,in_copy] at m
  exact (by decide +kernel : ∀ c d,
    root c=0 ∨ root c=1 ∨ root c=root d ∨ root c=root d+1 → c=d) _ _ m
private lemma coeff_fields (i : K →+* Dual) : ∃! c, i.range=copy c := by
  let x := i w
  have h : x*x+x+1=0 := by
    dsimp [x]
    rw [←map_mul,←map_add,←map_one i,←map_add,show w*w+w+1=0 by decide +kernel,map_zero]
  refine ⟨x.b,?_,fun y hy => ?_⟩
  · ext z; rw [in_copy]; change (∃ a : K, i a=z) ↔ _
    have ex (a : K) : a=0 ∨ a=1 ∨ a=w ∨ a=w+1 :=
      (by decide +kernel : ∀ a : K, a=0 ∨ a=1 ∨ a=w ∨ a=w+1) a
    trans (z=0 ∨ z=1 ∨ z=x ∨ z=x+1)
    · constructor
      · rintro ⟨a,rfl⟩; rcases ex a with rfl|rfl|rfl|rfl
        · exact Or.inl (map_zero _)
        · exact Or.inr (Or.inl (map_one _))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (by rw [map_add,map_one])))
      · rintro (rfl|rfl|rfl|rfl)
        · exact ⟨0,map_zero _⟩
        · exact ⟨1,map_one _⟩
        · exact ⟨w,rfl⟩
        · exact ⟨w+1,by rw [map_add,map_one]⟩
    · exact (by decide +kernel : ∀ x z : Dual, x*x+x+1=0 →
        (z=0 ∨ z=1 ∨ z=x ∨ z=x+1 ↔ z=0 ∨ z=1 ∨ z=root x.b ∨ z=root x.b+1)) _ _ h
  · have m : x ∈ copy y := hy ▸ (show x ∈ i.range from ⟨w,rfl⟩)
    rw [in_copy] at m
    exact (by decide +kernel : ∀ (x : Dual) y, x*x+x+1=0 →
      x=0 ∨ x=1 ∨ x=root y ∨ x=root y+1 → y=x.b) _ _ h m
private lemma moves (f : Dual ≃+* Dual) (c : K) : (copy c).map f.toRingHom=copy (action f c) := by
  obtain ⟨t,eq,_⟩ := coeff_fields (f.toRingHom.comp (sec c))
  have eq' : (copy c).map f.toRingHom=copy t := by
    rw [←eq]; ext z; constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩
  have m : f (root c) ∈ copy t :=
    eq' ▸ (show f (root c) ∈ (copy c).map f.toRingHom from
      ⟨_,(in_copy ..).mpr (Or.inr (Or.inr (Or.inl rfl))),rfl⟩)
  have h : f (root c)*f (root c)+f (root c)+1=0 := by
    rw [←map_mul,←map_add,←map_one f,←map_add,
      (by decide +kernel : ∀ c, root c*root c+root c+1=0) c,map_zero]
  rw [in_copy] at m
  have et := (by decide +kernel : ∀ (x : Dual) y, x*x+x+1=0 →
    x=0 ∨ x=1 ∨ x=root y ∨ x=root y+1 → y=x.b) _ _ h m
  exact eq'.trans (congrArg copy et)

private abbrev H := Quaternion ℚ
private abbrev V := Fin 4 → ℤ
private def put (v : V) : H :=
  ⟨v 0+(v 1:ℚ)/2+v 2,(v 1:ℚ)/2+v 2+v 3,(v 1:ℚ)/2+v 3,(v 1:ℚ)/2⟩
private def times (x y : V) : V := ![
  x 0*y 0-x 1*y 1-2*x 2*y 1-2*x 2*y 2-2*x 2*y 3-2*x 3*y 1-2*x 3*y 3,
  x 0*y 1+x 1*y 0+x 1*y 1+2*x 2*y 1+2*x 2*y 3-2*x 3*y 2,
  x 0*y 2-x 1*y 3+x 2*y 0+x 2*y 1+2*x 2*y 2+x 3*y 1,
  x 0*y 3+x 1*y 2+x 1*y 3-x 2*y 1+x 3*y 0+2*x 3*y 2]
private lemma put_mul (v z : V) : put (times v z)=put v*put z := by
  ext <;> simp [put,times] <;> ring
private lemma put_add (v z : V) : put (v+z)=put v+put z := by ext <;> simp [put] <;> ring
private lemma put_inj : Function.Injective put := by
  intro v z h; have a := congrArg (fun x : H => x.re) h; have b := congrArg (fun x : H => x.imI) h
  have c := congrArg (fun x : H => x.imJ) h; have d := congrArg (fun x : H => x.imK) h; funext i
  fin_cases i <;> apply Int.cast_injective (α:=ℚ) <;> dsimp [put] at a b c d ⊢ <;> linarith
/-- The rational Hurwitz order in the basis one, half of one plus i plus j plus k,
one plus i, and i plus j. -/
public def order : Subring (Quaternion ℚ) where
  carrier := Set.range put
  zero_mem' := ⟨0,by ext <;> norm_num [put]⟩
  add_mem' := by rintro _ _ ⟨v,rfl⟩ ⟨z,rfl⟩; exact ⟨v+z,put_add ..⟩
  neg_mem' := by rintro _ ⟨v,rfl⟩; exact ⟨-v,by ext <;> simp [put] <;> ring⟩
  one_mem' := ⟨![1,0,0,0],by ext <;> norm_num [put]⟩
  mul_mem' := by rintro _ _ ⟨v,rfl⟩ ⟨z,rfl⟩; exact ⟨_,put_mul v z⟩
private def elem (v : V) : order := ⟨put v,⟨v,rfl⟩⟩
private noncomputable def ints (x : order) : V := (show ∃ v,put v=x.val from x.property).choose
private lemma lift_ints (x : order) : elem (ints x)=x :=
  Subtype.ext (Exists.choose_spec (show ∃ v,put v=x.val from x.property))
private lemma ints_elem (v : V) : ints (elem v)=v := put_inj (congrArg Subtype.val (lift_ints _))
private def packD (v : V) : Dual := ⟨⟨v 0,v 1⟩,⟨v 2,v 3⟩⟩
private def bil (x y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := ![
  x 0*y 0-x 1*y 1-2*x 2*y 1-2*x 2*y 2-2*x 2*y 3-2*x 3*y 1-2*x 3*y 3,
  x 0*y 1+x 1*y 0+x 1*y 1+2*x 2*y 1+2*x 2*y 3-2*x 3*y 2,
  x 0*y 2-x 1*y 3+x 2*y 0+x 2*y 1+2*x 2*y 2+x 3*y 1,
  x 0*y 3+x 1*y 2+x 1*y 3-x 2*y 1+x 3*y 0+2*x 3*y 2]
private def glue (v : Fin 4 → ZMod 2) : Dual := ⟨⟨v 0,v 1⟩,⟨v 2,v 3⟩⟩
private lemma dmul (v z : V) : packD (times v z)=packD v*packD z := by
  have cert := (by decide +kernel : ∀ v z, glue (bil v z)=glue v*glue z)
    (fun i => (v i:ZMod 2)) (fun i => (z i:ZMod 2))
  apply Eq.trans _ cert; ext <;> simp [packD,times,glue,bil]
private noncomputable def red : order →+* Dual where
  toFun x := packD (ints x)
  map_one' := by
    rw [show (1:order)=elem ![1,0,0,0] by apply Subtype.ext; ext <;> norm_num [elem,put],
      ints_elem]; decide +kernel
  map_zero' := by
    rw [show (0:order)=elem 0 by apply Subtype.ext; ext <;> norm_num [elem,put],ints_elem]
    decide +kernel
  map_add' := by
    intro x y; obtain ⟨v,rfl⟩ : ∃ v,elem v=x := ⟨_,lift_ints _⟩
    obtain ⟨z,rfl⟩ : ∃ z,elem z=y := ⟨_,lift_ints _⟩
    rw [show elem v+elem z=elem (v+z) from Subtype.ext (put_add ..).symm,
      ints_elem,ints_elem,ints_elem]; ext <;> simp [packD] <;> rfl
  map_mul' := by
    intro x y; obtain ⟨v,rfl⟩ : ∃ v,elem v=x := ⟨_,lift_ints _⟩
    obtain ⟨z,rfl⟩ : ∃ z,elem z=y := ⟨_,lift_ints _⟩
    rw [show elem v*elem z=elem (times v z) from Subtype.ext (put_mul ..).symm,
      ints_elem,ints_elem,ints_elem]; exact dmul ..
private lemma rep_red (v : V) : red (elem v)=packD v := by
  change packD (ints (elem v))=_; rw [ints_elem]
private lemma sur : Function.Surjective red := by
  intro y; let v : V := ![y.a.a.val,y.a.b.val,y.b.a.val,y.b.b.val]
  exact ⟨elem v,by rw [rep_red]; ext <;> simp [v,packD]⟩
private lemma ker (x : order) : red x=0 ↔ ∃ z : order, x=2*z := by
  obtain ⟨v,rfl⟩ : ∃ v,elem v=x := ⟨_,lift_ints _⟩
  constructor
  · rw [rep_red]; intro h
    have z (i : Fin 4) : (v i:ZMod 2)=0 := by
      fin_cases i <;> first
      | exact congrArg (fun y : Dual => y.a.a) h
      | exact congrArg (fun y : Dual => y.a.b) h
      | exact congrArg (fun y : Dual => y.b.a) h
      | exact congrArg (fun y : Dual => y.b.b) h
    let t := fun i => v i/2
    have H : v=t+t := by
      funext i; have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (z i)
      change v i=v i/2+v i/2; omega
    exact ⟨elem t,by rw [two_mul,show elem t+elem t=elem (t+t) from
      Subtype.ext (put_add ..).symm,←H]⟩
  · rintro ⟨z,h⟩; rw [h,map_mul,map_ofNat,show (2:Dual)=0 by decide +kernel,zero_mul]

end HurwitzDyadic

open HurwitzDyadic in
/-- **The automorphisms and units of the Hurwitz order modulo two.**
Let the Hurwitz order consist of the rational Hamilton quaternions with all four coordinates
integral or all four strict half-integers. Modulo twice this order it has sixteen elements.
It is the ring of dual numbers over the field of four elements with a twist: multiplying
a coefficient past the square-zero generator squares the coefficient. Its twelve units act
by even permutations of the four coefficient fields; the full ring automorphism group
acts by all twenty-four permutations. Both actions are faithful.

Source: posed as an exercise in John Voight, *Quaternion Algebras*,
[Exercise 11.10(a–b), pp. 171–172](https://jvoight.github.io/quat-book.pdf#page=191).
The twisted dual-number description and the two faithful actions are derived here. -/
public theorem the_automorphisms_and_units_of_the_hurwitz_order_modulo_two :
    ∃ r : order →+* Dual, Function.Surjective r ∧ (∀ x, r x=0 ↔ ∃ y, x=2*y) ∧
    Nonempty ((order ⧸ RingHom.ker r) ≃+* Dual) ∧ Fintype.card Dual=16 ∧
    (∀ x : K, x≠0 → ∃ y, x*y=1) ∧ Fintype.card K=4 ∧
    Nonempty (Dualˣ ≃* alternatingGroup K) ∧
    ∃ (e : (Dual ≃+* Dual) ≃* Equiv.Perm K) (S : K → Subring Dual),
      Function.Injective S ∧ (∀ i : K →+* Dual, ∃! c, i.range=S c) ∧
      ∀ f c, (S c).map f.toRingHom=S (e f c) :=
  ⟨red,sur,ker,⟨RingHom.quotientKerEquivOfSurjective sur⟩,by decide +kernel,
    by decide +kernel,by decide +kernel,⟨unitIso⟩,groupIso,copy,copies_inj,coeff_fields,moves⟩

end MetaMathlibExt
