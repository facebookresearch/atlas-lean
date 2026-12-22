/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic

open Matrix
open scoped Pointwise

namespace MetaMathlibExt
namespace TernaryScalarOrder

private abbrev Z := ℤ_[3]
private abbrev F := ℚ_[3]
private abbrev k := ZMod 3
private abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
private noncomputable abbrev incl : M Z →+* M F := (PadicInt.Coe.ringHom (p:=3)).mapMatrix
private noncomputable abbrev red : M Z →+* M k := (PadicInt.toZMod (p:=3)).mapMatrix
private def scalar {R : Type*} [CommRing R] (x : M R) : Prop := ∃ t : R, x=t • 1
/-- The integral matrices that reduce to a scalar matrix modulo three. -/
public noncomputable def order : Subalgebra ℤ_[3] (Matrix (Fin 2) (Fin 2) ℤ_[3]) where
  carrier := {x | scalar (red x)}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by rintro a b ⟨s,hs⟩ ⟨t,ht⟩; use s*t; rw [map_mul,hs,ht,smul_mul_smul,mul_one]
  add_mem' := by rintro a b ⟨s,hs⟩ ⟨t,ht⟩; use s+t; rw [map_add,hs,ht,add_smul]
  algebraMap_mem' a := ⟨PadicInt.toZMod a,by
    ext i j; simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply]
    split <;> simp_all⟩
private lemma unitmod (x : Z) : IsUnit x ↔ PadicInt.toZMod x≠0 := by
  have h : PadicInt.toZMod x=0 ↔ ¬IsUnit x := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]; rfl
  tauto
private lemma red_lift (x : k) : PadicInt.toZMod (x.val:Z)=x := by simp
private lemma detunit (x : M Z) : IsUnit x ↔ IsUnit (red x) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det,
    unitmod,←RingHom.map_det,isUnit_iff_ne_zero]
private noncomputable def liftG (g : (M k)ˣ) : (M Z)ˣ :=
  let A : M Z := fun i j => ((g.val i j).val:Z)
  have eq : red A=g.val := by apply Matrix.ext; intro i j; exact red_lift _
  ((detunit A).mpr (eq ▸ g.isUnit)).unit
private lemma lift_val (g : (M k)ˣ) : (liftG g).val=(fun i j => ((g.val i j).val:Z)) :=
  IsUnit.unit_spec _
private lemma redG_sur : Function.Surjective (Units.map red.toMonoidHom) := by
  intro g; refine ⟨liftG g,Units.ext ?_⟩
  change red (_:M Z)=g.val; simp only [liftG]
  apply Matrix.ext; intro i j; exact red_lift _
private def point (j : Fin 4) : Fin 2 → k := ![![1,0],![0,1],![1,1],![1,2]] j
private def line (v : Fin 2 → k) : Fin 4 :=
  if v 1=0 then 0 else if v 0=0 then 1 else if v 0=v 1 then 2 else 3
private def act (a : M k) (j : Fin 4) := line (a *ᵥ point j)
private lemma act_mul (a b : M k) (hb : b.det ≠ 0) (j : Fin 4) :
    act (a * b) j = act a (act b j) := by
  have project : ∀ v : Fin 2 → k, v≠0 → ∃ u : k, u≠0 ∧ v=u • point (line v) := by decide +kernel
  have ne : b *ᵥ point j≠0 := by
    have unit := b.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hb)
    have idm : (↑unit.unit⁻¹:M k)*b=1 := unit.unit.inv_mul
    intro h; have hz := congrArg (fun v => (↑unit.unit⁻¹:M k) *ᵥ v) h
    rw [Matrix.mulVec_mulVec,idm,one_mulVec,mulVec_zero] at hz
    exact (by decide +kernel : ∀ j, point j≠0) j hz
  obtain ⟨u,hu,eq⟩ := project _ ne
  unfold act; rw [←Matrix.mulVec_mulVec]; conv_lhs => rw [eq,Matrix.mulVec_smul]
  exact (by decide +kernel : ∀ u : k, u≠0 → ∀ v : Fin 2 → k, line (u • v)=line v) u hu _
private def perm : (M k)ˣ →* Equiv.Perm (Fin 4) where
  toFun g := {
    toFun := act g.val
    invFun := act (↑g⁻¹:M k)
    left_inv j := by
      rw [←act_mul _ _ (isUnit_iff_ne_zero.mp
        (Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit)),g.inv_mul]
      exact (by decide +kernel : ∀ j, act 1 j=j) j
    right_inv j := by
      rw [←act_mul _ _ (isUnit_iff_ne_zero.mp
        (Matrix.isUnit_iff_isUnit_det _ |>.mp g⁻¹.isUnit)),g.mul_inv]
      exact (by decide +kernel : ∀ j, act 1 j=j) j }
  map_one' := Equiv.ext (by decide +kernel : ∀ j, act 1 j=j)
  map_mul' f g :=
    Equiv.ext (act_mul _ _ (isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit)))
private lemma perm_sur : Function.Surjective perm := by
  intro π
  have cert : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ∃ a : M k, a.det≠0 ∧ ∀ j, act a j=f j := by decide +kernel
  obtain ⟨a,ha,h⟩ := cert π π.injective
  let unit := a.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)
  exact ⟨unit.unit,Equiv.ext fun j => (congrArg (fun x => act x j) unit.unit_spec).trans (h j)⟩
private lemma perm_ker (g : (M k)ˣ) : perm g=1 ↔ scalar g.val := by
  have cert : ∀ a : M k, a.det≠0 → ((∀ j, act a j=j) ↔ ∃ t : k, a=t • 1) := by decide +kernel
  unfold scalar
  rw [←cert _ (isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit))]
  exact ⟨fun h j => DFunLike.congr_fun h j,fun h => Equiv.ext h⟩
private noncomputable def rho := perm.comp (Units.map red.toMonoidHom)


private noncomputable abbrev conj (g : (M F)ˣ) (x : M F) := (g:M F)*x*(↑g⁻¹:M F)
private def inside (x : M F) : Prop := ∃ y ∈ order, incl y=x
private def normalizes (g : (M F)ˣ) : Prop := ∀ x, inside (conj g x) ↔ inside x
private lemma iinj : Function.Injective incl := by
  intro a b h; apply Matrix.ext; intro i j
  exact PadicInt.coe_inj.mp (congrArg (fun m : M F => m i j) h)
private lemma izero (z : Z) : PadicInt.toZMod z=0 ↔ (3:Z)∣z := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  rfl
private lemma rsm (a : Z) (B : M Z) : red (a • B)=PadicInt.toZMod a • red B := by
  apply Matrix.ext; intro i j; exact map_mul (PadicInt.toZMod (p:=3)) a (B i j)
private lemma ism (a : Z) (B : M Z) : incl (a • B)=(a:F) • incl B := by
  apply Matrix.ext; intro i j; rfl
private lemma three (a : M Z) : inside ((3:F) • incl a) := by
  refine ⟨(3:Z) • a,⟨0,?_⟩,?_⟩
  · rw [rsm,map_ofNat,show (3:k)=0 by decide,zero_smul,zero_smul]
  · rw [ism]; rfl
private lemma integral (x : M F) (h : inside ((3 : F) • x)) (s : Z) (hs : x.trace = (s : F)) :
    ∃ B : M Z, incl B=x := by
  obtain ⟨B,⟨t,ht⟩,eq⟩ := h
  have tr : B.trace=3*s := by
    apply PadicInt.coe_inj.mp
    calc (B.trace:F) = (incl B).trace := (AddMonoidHom.map_trace PadicInt.Coe.ringHom B)
         _ = _ := by rw [eq,Matrix.trace_smul,hs]; rfl
  have zero : t=0 := by
    have e := congrArg Matrix.trace ht
    change (B.map PadicInt.toZMod).trace=(t • (1:M k)).trace at e
    rw [←AddMonoidHom.map_trace,tr,map_mul,map_ofNat,show (3:k)=0 by decide,zero_mul] at e
    exact (by decide +kernel : ∀ t : k, (0:k)=Matrix.trace (t • (1:M k)) → t=0) _ e
  rw [zero,zero_smul] at ht
  have div (i j : Fin 2) : (3:Z)∣B i j := (izero _).mp (congrArg (fun a : M k => a i j) ht)
  choose C hC using div
  use C; apply Matrix.ext; intro i j
  have h₁ : ((B i j:Z):F)=(3:F)*x i j := congrArg (fun a : M F => a i j) eq
  rw [hC,PadicInt.coe_mul,show ((3:Z):F)=3 from rfl] at h₁
  exact mul_left_cancel₀ (by norm_num : (3:F)≠0) h₁
private lemma stable {g : (M F)ˣ} (h : normalizes g) (B : M Z) :
    ∃ C : M Z, incl C=conj g (incl B) := by
  apply integral _ _ B.trace
  · rw [conj,Matrix.trace_mul_cycle,g.inv_mul,one_mul]; rfl
  · have H := (h _).mpr (three B)
    simpa only [conj,mul_smul_comm,smul_mul_assoc] using H
private lemma normalForm {g : (M F)ˣ} (h : normalizes g) :
    ∃ (s : Fˣ) (v : (M Z)ˣ), (g:M F)=(s:F) • incl v.val := by
  classical
  obtain ⟨⟨i,j⟩,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun z => ‖g.val z.1 z.2‖) Finset.univ_nonempty
  let t := g.val i j
  have largest (a b) : ‖g.val a b‖≤‖t‖ := hi _ (Finset.mem_univ (a,b))
  have ne : t≠0 := by
    intro he; apply g.ne_zero; apply Matrix.ext; intro a b
    exact norm_le_zero_iff.mp ((largest a b).trans_eq (by rw [he,norm_zero]))
  let v : M Z := fun a b => ⟨g.val a b/t,by
    change ‖g.val a b/t‖≤1; rw [norm_div,div_le_one (norm_pos_iff.mpr ne)]
    exact largest ..⟩
  have eq : (g:M F)=t • incl v := by apply Matrix.ext; intro a b; change _=t*(_/t); field_simp
  let w : M F := t • (↑g⁻¹:M F)
  have p : incl v*w=1 := by dsimp only [w]; rw [mul_smul_comm,←smul_mul_assoc,←eq,g.mul_inv]
  have p' : w*incl v=1 := by dsimp only [w]; rw [smul_mul_assoc,←mul_smul_comm,←eq,g.inv_mul]
  have spec (r c : Fin 2) : ∃ a : Z, (a:F)=w r c := by
    let E : M Z := Matrix.single j r 1
    obtain ⟨C,hC⟩ := stable h E
    use C i c
    have ec : incl E=Matrix.single j r 1 := by ext k l; simp [E,Matrix.single,Matrix.map_apply]
    have e : incl C=incl v*Matrix.single j r 1*w := by
      rw [hC,conj,ec,eq,smul_mul_assoc,smul_mul_assoc,mul_smul_comm]
    have el := congrArg (fun x : M F => x i c) e
    change ((C i c:Z):F)=_ at el; rw [mul_assoc] at el
    have entry : (incl v) i j=1 := div_self ne
    have ev : (incl v*((Matrix.single j r (1:F):M F)*w):M F) i c=(incl v) i j*w r c := by
      rw [Matrix.mul_apply,Finset.sum_eq_single j]
      · rw [Matrix.single_mul_apply_same,one_mul]
      · intro b _ hb; rw [Matrix.single_mul_apply_of_ne (1:F) j r b c hb w,mul_zero]
      · simp
    change ((C i c:Z):F)=(incl v*((Matrix.single j r (1:F):M F)*w):M F) i c at el
    rwa [ev,entry,one_mul] at el
  choose W hW using spec
  let V : M Z := W
  have hwi : incl V=w := Matrix.ext fun i j => hW i j
  refine ⟨Units.mk0 t ne,⟨v,V,?_,?_⟩,eq⟩ <;> apply iinj
  · rw [map_mul,hwi,p,map_one]
  · rw [map_mul,hwi,p',map_one]


private noncomputable abbrev iG : (M Z)ˣ →* (M F)ˣ := Units.map incl.toMonoidHom
private noncomputable abbrev rG : (M Z)ˣ →* (M k)ˣ := Units.map red.toMonoidHom
private lemma conj_closed (u : (M Z)ˣ) {a : M Z} (ha : a ∈ order) :
    (u:M Z)*a*(↑u⁻¹:M Z) ∈ order := by
  obtain ⟨t,ht⟩ := ha; use t
  rw [map_mul,map_mul,ht,mul_smul_comm,mul_one,smul_mul_assoc,←map_mul,u.mul_inv,map_one]
private lemma forward (u : (M Z)ˣ) {a : M F} (ha : inside a) : inside (conj (iG u) a) := by
  obtain ⟨A,hA,rfl⟩ := ha; exact ⟨_,conj_closed u hA,by simp only [map_mul]; rfl⟩
private lemma iff_norm (u : (M Z)ˣ) : normalizes (iG u) := by
  intro a; refine ⟨fun h => ?_,forward u⟩
  have h' := forward u⁻¹ h
  simpa only [map_inv,conj,inv_inv,mul_assoc,Units.mul_inv_cancel_right,
    Units.inv_mul_cancel_left,Units.inv_mul,mul_one] using h'
private noncomputable def scale (t : Fˣ) (g : (M F)ˣ) : (M F)ˣ :=
  ⟨(t:F) • g.val,(↑t⁻¹:F) • (↑g⁻¹:M F),by simp,by simp⟩
private lemma norm_scale (t : Fˣ) (g : (M F)ˣ) : normalizes (scale t g) ↔ normalizes g := by
  unfold normalizes conj; simp [scale,smul_smul]
/-- The principal right fractional lattice generated by a nonsingular matrix. -/
public noncomputable def ideal (g : (Matrix (Fin 2) (Fin 2) ℚ_[3])ˣ) :
    Submodule ℤ_[3] (Matrix (Fin 2) (Fin 2) ℚ_[3]) where
  carrier := {y | ∃ a ∈ order, y=g.val*incl a}
  zero_mem' := ⟨0,order.zero_mem,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro a b ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨_,order.add_mem hs ht,by rw [map_add,mul_add]⟩
  smul_mem' := by
    rintro c y ⟨a,ha,rfl⟩; refine ⟨c • a,order.toSubmodule.smul_mem c ha,?_⟩
    rw [ism,mul_smul_comm]; rfl
private lemma self_mem (g : (M F)ˣ) : g.val ∈ ideal g := ⟨1,order.one_mem,by rw [map_one,mul_one]⟩
private lemma ideals_mul (u v : (M Z)ˣ) : ideal (iG u)*ideal (iG v)=ideal (iG (u*v)) := by
  refine le_antisymm (Submodule.mul_le.mpr ?_) ?_
  · rintro x ⟨a,ha,rfl⟩ y ⟨b,hb,rfl⟩
    refine ⟨((↑v⁻¹:M Z)*a*v.val)*b,order.mul_mem (conj_closed v⁻¹ ha) hb,?_⟩
    change incl u.val*incl a*(incl v.val*incl b)=incl (u.val*v.val)*incl _
    rw [←map_mul,←map_mul,←map_mul,←map_mul]; apply congrArg incl
    simp only [mul_assoc,v.mul_inv_cancel_left]
  · rintro y ⟨a,ha,rfl⟩
    have hy : (iG v).val*incl a ∈ ideal (iG v) := ⟨a,ha,rfl⟩
    simpa only [map_mul,Units.val_mul,mul_assoc] using Submodule.mul_mem_mul (self_mem (iG u)) hy
private lemma member (u v : (M Z)ˣ) : (iG u).val ∈ ideal (iG v) ↔ (v⁻¹*u).val ∈ order := by
  constructor
  · rintro ⟨a,ha,h⟩; change incl u.val=incl v.val*incl a at h
    have he := iinj (h.trans (map_mul incl _ _).symm)
    simpa only [Units.val_mul,he,←mul_assoc,v.inv_mul,one_mul] using! (show a ∈ order from ha)
  · intro h; refine ⟨_,h,?_⟩
    change incl u.val=incl v.val*incl ((↑v⁻¹:M Z)*u.val)
    rw [←map_mul,←mul_assoc,v.mul_inv,one_mul]
private lemma equiv_ker (u v : (M Z)ˣ) : (v⁻¹*u).val ∈ order ↔ rho u=rho v := by
  change scalar (rG (v⁻¹*u)).val ↔ _; rw [←perm_ker]; change rho (v⁻¹*u)=1 ↔ _
  rw [map_mul,map_inv,inv_mul_eq_one,eq_comm]
private lemma same (u v : (M Z)ˣ) : ideal (iG u)=ideal (iG v) ↔ rho u=rho v := by
  constructor
  · intro he; exact (equiv_ker ..).mp ((member ..).mp (he ▸ self_mem (iG u)))
  · intro he
    have sub (a b : (M Z)ˣ) (h : rho a=rho b) : ideal (iG a) ≤ ideal (iG b) := by
      obtain ⟨z,hz,hx⟩ := (member a b).mpr ((equiv_ker a b).mpr h)
      rintro _ ⟨r,hr,rfl⟩; exact ⟨z*r,order.mul_mem hz hr,by rw [hx,mul_assoc,map_mul]⟩
    exact le_antisymm (sub _ _ he) (sub _ _ he.symm)
private lemma scalar_integral (t : Fˣ) (u v : (M Z)ˣ)
    (h : (scale t (iG u)).val ∈ ideal (iG v)) : ∃ a : Z, (a:F)=t := by
  obtain ⟨r,_,hr⟩ := h
  let A := v.val*r*(↑u⁻¹:M Z)
  have eq : incl A=(t:F) • 1 := by
    change (t:F) • incl u.val=incl v.val*incl r at hr
    dsimp only [A]; rw [map_mul,map_mul,←hr,smul_mul_assoc,←map_mul,u.mul_inv,map_one]
  use A 0 0; change incl A 0 0=(t:F); rw [eq]; simp
private lemma same_scale (t : Fˣ) (u v : (M Z)ˣ)
    (he : ideal (scale t (iG u)) = ideal (iG v)) : rho u = rho v := by
  obtain ⟨z,hz⟩ := scalar_integral t u v (he ▸ self_mem _)
  have H : (iG v).val ∈ ideal (scale t (iG u)) := he.symm ▸ self_mem _
  obtain ⟨a,ha,eq⟩ := H
  have h : (scale t⁻¹ (iG v)).val ∈ ideal (iG u) := by
    refine ⟨a,ha,?_⟩; change (↑t⁻¹:F) • (iG v).val=_
    rw [eq]; change (↑t⁻¹:F) • ((t:F) • (iG u).val*incl a)=_; simp [smul_smul]
  obtain ⟨zi,hzi⟩ := scalar_integral t⁻¹ v u h
  have hz' : z*zi=1 := PadicInt.coe_inj.mp (by
    rw [PadicInt.coe_mul,hz,hzi,t.mul_inv,PadicInt.coe_one])
  let zz : Zˣ := ⟨z,zi,hz',(mul_comm zi z).trans hz'⟩
  let c := Units.map (algebraMap Z (M Z)).toMonoidHom zz
  have hc : scale t (iG u)=iG (c*u) := by
    apply Units.ext; change (t:F) • incl u.val=incl ((algebraMap Z (M Z) z)*u.val)
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,ism,hz]
  have h1 : rho c=1 := (perm_ker _).mpr ⟨_,by
    change red (algebraMap Z (M Z) z)=_
    rw [Algebra.algebraMap_eq_smul_one,rsm,map_one]⟩
  rw [hc,same,map_mul,h1,one_mul] at he; exact he


private lemma orderUnit {x : order} (h : red x.val = 1) : IsUnit x := by
  have unit : IsUnit x.val := (detunit _).mpr (h ▸ isUnit_one)
  let v := unit.unit
  have hv : red v.val=1 := h
  have hi : red (↑v⁻¹:M Z)=1 := by
    have eq := congrArg red v.inv_mul; rwa [map_mul,hv,mul_one,map_one] at eq
  refine ⟨⟨x,⟨↑v⁻¹,1,by rw [hi,one_smul]⟩,Subtype.ext v.mul_inv,Subtype.ext v.inv_mul⟩,rfl⟩
private lemma radical (x : order) : x ∈ Ring.jacobson order ↔ red x.val=0 := by
  rw [←Ideal.jacobson_bot,Ideal.mem_jacobson_iff]; constructor
  · intro h; obtain ⟨t,ht⟩ := x.property; by_contra non
    have nt : t≠0 := fun he => non (by rw [ht,he,zero_smul])
    let r := ((-t⁻¹).val:Z); let y := algebraMap Z order r
    obtain ⟨z,hz⟩ := h y; change z*y*x+z-1=0 at hz
    have eq : red z.val*red y.val*red x.val+red z.val-1=0 := by
      have h0 : z.val*y.val*x.val+z.val-1=(0:M Z) := congrArg Subtype.val hz
      simpa only [map_mul,map_add,map_sub,map_one,map_zero] using congrArg red h0
    have hr : red y.val=(-t⁻¹) • 1 := by
      change red (algebraMap Z (M Z) r)=_; rw [Algebra.algebraMap_eq_smul_one,rsm,map_one,red_lift]
    rw [hr,ht] at eq
    simp [nt] at eq
  · intro h y; let w := y*x+1
    have hw : red w.val=1 := by
      change red (y.val*x.val+1)=1
      rw [map_add,map_mul,h,mul_zero,zero_add,map_one]
    let v := (orderUnit hw).unit
    use (↑v⁻¹:order); change _=0
    have eq : (↑v⁻¹:order)*(y*x+1)=1 := v.inv_mul
    rwa [mul_add,mul_one,←mul_assoc,←sub_eq_zero] at eq
private def swap3 : (M k)ˣ := ⟨!![0,1;1,0],!![0,1;1,0],by decide +kernel,by decide +kernel⟩
private def shift3 : (M k)ˣ := ⟨!![1,1;0,1],!![1,-1;0,1],by decide +kernel,by decide +kernel⟩
private lemma lift_reduces (g : (M k)ˣ) : rG (liftG g)=g := by
  apply Units.ext; change red (_:M Z)=g.val; simp only [liftG]
  apply Matrix.ext; intro i j; exact red_lift _
private lemma opposite :
    ∀ s, ideal (scale s (iG (liftG swap3*liftG shift3)))≠
      ideal (iG (liftG shift3*liftG swap3)) := by
  intro s eq; have h := same_scale s _ _ eq
  change perm (rG (liftG swap3*liftG shift3))=perm (rG (liftG shift3*liftG swap3)) at h
  simp only [map_mul rG,lift_reduces] at h
  have bad := DFunLike.congr_fun h 0
  exact (by decide +kernel : act (swap3.val*shift3.val) 0≠
    act (shift3.val*swap3.val) 0) bad

end TernaryScalarOrder

open TernaryScalarOrder in
/-- **A symmetric group of two-sided ideals over the three-adic integers.**
In the order of integral two-by-two matrices scalar modulo three, the Jacobson radical consists
of the matrices divisible by three. The normalizer in the rational three-adic general linear
group consists of nonzero scalar multiples of integral invertible matrices. Up to rational
scalar multiplication, the principal two-sided fractional ideals form the symmetric group on
the four residue lines. Their multiplication is lattice multiplication. In particular, swapping
the two coordinates and adding the second to the first give classes that do not commute.

Source: John Voight, *Quaternion Algebras*, [Exercise 18.6, p. 300](https://jvoight.github.io/quat-book.pdf#page=320)
and Proposition 18.5.3, p. 297.
The full normalizer and its permutation quotient are derived here. -/
public theorem a_symmetric_group_of_two_sided_ideals_over_the_three_adic_integers :
    let ι : Matrix (Fin 2) (Fin 2) ℤ_[3] →+* Matrix (Fin 2) (Fin 2) ℚ_[3] :=
      (PadicInt.Coe.ringHom (p:=3)).mapMatrix
    let lift := Units.map ι.toMonoidHom
    let A := fun x => ∃ y ∈ order, ι y=x
    (∀ x : order, x ∈ Ring.jacobson order ↔ ∀ i j, (3:ℤ_[3]) ∣ x.val i j) ∧
    (∀ g : (Matrix (Fin 2) (Fin 2) ℚ_[3])ˣ,
      (∀ x, A (g.val*x*(↑g⁻¹:Matrix (Fin 2) (Fin 2) ℚ_[3])) ↔ A x) ↔
      ∃ (t : ℚ_[3]ˣ) (u : (Matrix (Fin 2) (Fin 2) ℤ_[3])ˣ), g.val=t.val • ι u.val) ∧
    ∃ π : (Matrix (Fin 2) (Fin 2) ℤ_[3])ˣ →* Equiv.Perm (Fin 4), Function.Surjective π ∧
      (∀ u v, ideal (lift u)*ideal (lift v)=ideal (lift (u*v))) ∧
      (∀ u v, π u=π v ↔ ∃ (s : ℚ_[3]ˣ) (g : (Matrix (Fin 2) (Fin 2) ℚ_[3])ˣ),
        g.val=s.val • ι u.val ∧ ideal g=ideal (lift v)) ∧
      ∃ a b : (Matrix (Fin 2) (Fin 2) ℤ_[3])ˣ, a.val=!![0,1;1,0] ∧ b.val=!![1,1;0,1] ∧
        π (a*b)≠π (b*a) := by
  refine ⟨fun x => (radical x).trans ?_,fun g => ⟨normalForm,?_⟩,
    rho,perm_sur.comp redG_sur,ideals_mul,?_,?_⟩
  · exact ⟨fun h i j => (izero _).mp (congrArg (fun x : M k => x i j) h),
      fun h => Matrix.ext fun i j => (izero _).mpr (h i j)⟩
  · rintro ⟨s,u,eq⟩; have e : g=scale s (iG u) := Units.ext eq
    exact e ▸ (norm_scale ..).mpr (iff_norm u)
  · intro u v; constructor
    · exact fun h => ⟨1,iG u,(one_smul _ _).symm,(same u v).mpr h⟩
    · rintro ⟨s,g,h,he⟩; have e : g=scale s (iG u) := Units.ext h
      exact same_scale s u v (e ▸ he)
  · refine ⟨liftG swap3,liftG shift3,?_,?_,?_⟩
    · rw [lift_val]; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> norm_num [swap3] <;> rfl
    · rw [lift_val]; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> norm_num [shift3] <;> rfl
    · intro h; apply opposite 1
      have sc (g : (M F)ˣ) : scale 1 g=g := Units.ext (one_smul _ _)
      rw [sc]; exact (same _ _).mpr h

end MetaMathlibExt
