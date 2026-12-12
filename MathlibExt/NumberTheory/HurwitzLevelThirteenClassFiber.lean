/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open scoped Pointwise
open Matrix
namespace MetaMathlibExt
namespace ThirteenHurwitz

private abbrev Q := Quaternion ℚ
private abbrev V := Fin 4 → ℤ
local instance primeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev k := ZMod 13
private abbrev M := Matrix (Fin 2) (Fin 2) k
private def put (v : V) : Q := ⟨v 0+(v 3:ℚ)/2,v 1+(v 3:ℚ)/2,v 2+(v 3:ℚ)/2,(v 3:ℚ)/2⟩
private def qlin : V →ₗ[ℤ] Q where
  toFun := put
  map_add' x y := by ext <;> simp [put] <;> ring
  map_smul' t x := by ext <;> simp [put,zsmul_eq_mul] <;> ring
private def times (x y : V) : V := ![
  1*x 0*y 0-1*x 1*y 1-1*x 1*y 2-1*x 1*y 3+1*x 2*y 1-1*x 2*y 2-1*x 3*y 2-1*x 3*y 3,
  1*x 0*y 1+1*x 1*y 0-1*x 1*y 2+1*x 2*y 1+1*x 2*y 3+1*x 3*y 1-1*x 3*y 2,
  1*x 0*y 2-1*x 1*y 2-1*x 1*y 3+1*x 2*y 0+1*x 2*y 1+1*x 2*y 3+1*x 3*y 1,
  1*x 0*y 3+2*x 1*y 2+1*x 1*y 3-2*x 2*y 1-1*x 2*y 3+1*x 3*y 0-1*x 3*y 1+1*x 3*y 2+1*x 3*y 3]
private lemma put_mul (v z : V) : put (times v z)=put v*put z := by
  ext <;> simp [put,times] <;> ring
private lemma put_inj : Function.Injective put := by
  intro v z h; have a := congrArg (fun q : Q => q.re) h; have b := congrArg (fun q : Q => q.imI) h
  have c := congrArg (fun q : Q => q.imJ) h; have d := congrArg (fun q : Q => q.imK) h
  funext i; apply Int.cast_injective (α:=ℚ); fin_cases i <;> dsimp [put] at a b c d ⊢ <;> linarith
/-- The rational Hurwitz order in the basis one, i, j, and half of one plus i plus j plus ij. -/
public def hurwitz : Subring (Quaternion ℚ) where
  carrier := Set.range put
  zero_mem' := ⟨0,qlin.map_zero⟩
  add_mem' := by rintro _ _ ⟨v,rfl⟩ ⟨z,rfl⟩; exact ⟨v+z,qlin.map_add ..⟩
  neg_mem' := by rintro _ ⟨v,rfl⟩; exact ⟨-v,qlin.map_neg ..⟩
  one_mem' := ⟨![1,0,0,0],by ext <;> norm_num [put]⟩
  mul_mem' := by rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩; exact ⟨_,put_mul ..⟩
private def elem (v : V) : hurwitz := ⟨put v,⟨v,rfl⟩⟩
private noncomputable def ints (x : hurwitz) : V := (show ∃ v,put v=x.val from x.property).choose
private lemma ints_spec (x : hurwitz) : elem (ints x)=x :=
  Subtype.ext (Exists.choose_spec (show ∃ v,put v=x.val from x.property))
private lemma elem_spec (v : V) : ints (elem v)=v := put_inj (congrArg Subtype.val (ints_spec _))
private def pack {R : Type*} [CommRing R] (v : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![v 0+5*v 1+3*v 3,-v 2+10*v 3;v 2+11*v 3,v 0-5*v 1+11*v 3]
private def residue (v : V) : M := pack (fun i => (v i:k))
private lemma mulRes (x y : V) : residue (times x y)=residue x*residue y := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [residue,times,pack]
  · linear_combination (-2*(x 1:k)*(y 1:k) -1*(x 1:k)*(y 3:k) +1*(x 2:k)*(y 3:k) -1*(x 3:k)*(y
      1:k) -1*(x 3:k)*(y 2:k) -9*(x 3:k)*(y 3:k))*(by decide : (13:k)=0)
  · linear_combination (2*(x 1:k)*(y 2:k) -3*(x 1:k)*(y 3:k) -2*(x 2:k)*(y 1:k) +3*(x 3:k)*(y
      1:k) +1*(x 3:k)*(y 2:k) -10*(x 3:k)*(y 3:k))*(by decide : (13:k)=0)
  · linear_combination (2*(x 1:k)*(y 2:k) +5*(x 1:k)*(y 3:k) -2*(x 2:k)*(y 1:k) -1*(x 2:k)*(y
      3:k) -5*(x 3:k)*(y 1:k) -11*(x 3:k)*(y 3:k))*(by decide : (13:k)=0)
  · linear_combination (-2*(x 1:k)*(y 1:k) +2*(x 1:k)*(y 2:k) +5*(x 1:k)*(y 3:k) -2*(x 2:k)*(y
      1:k) -2*(x 2:k)*(y 3:k) +3*(x 3:k)*(y 1:k) +2*(x 3:k)*(y 2:k) -17*(x 3:k)*(y 3:k))*(by
      decide : (13:k)=0)
private noncomputable def red : hurwitz →+* M where
  toFun x := residue (ints x)
  map_zero' := by
    rw [show (0:hurwitz)=elem 0 from Subtype.ext qlin.map_zero.symm,elem_spec]; decide +kernel
  map_one'  := by
    have he : (1:hurwitz)=elem ![1,0,0,0] := by
      apply Subtype.ext; ext <;> norm_num [elem,put]
    rw [he,elem_spec]; decide +kernel
  map_add' x y := by
    obtain ⟨a,rfl⟩ : ∃ v,elem v=x := ⟨_,ints_spec _⟩
    obtain ⟨b,rfl⟩ : ∃ v,elem v=y := ⟨_,ints_spec _⟩
    rw [show elem a+elem b=elem (a+b) from
      Subtype.ext (qlin.map_add ..).symm,elem_spec,elem_spec,elem_spec]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [residue,pack] <;> ring
  map_mul' x y := by
    obtain ⟨a,rfl⟩ : ∃ v,elem v=x := ⟨_,ints_spec _⟩
    obtain ⟨b,rfl⟩ : ∃ v,elem v=y := ⟨_,ints_spec _⟩
    rw [show elem a*elem b=elem (times a b) from
      Subtype.ext (put_mul ..).symm,elem_spec,elem_spec,elem_spec]; exact mulRes ..
private def unpack (m : M) : Fin 4 → k := ![
  7*m 0 0+4*m 0 1+4*m 1 0+7*m 1 1,
  4*m 0 0+4*m 0 1+4*m 1 0+9*m 1 1,
  10*m 0 1+11*m 1 0,
  5*m 0 1+5*m 1 0]
private lemma both (v : Fin 4 → k) (m : M) : unpack (pack v)=v ∧ pack (unpack m)=m := by
  constructor
  · funext i; fin_cases i <;> simp [unpack,pack]
    · linear_combination (1*v 0+14*v 3)*(by decide : (13:k)=0)
    · linear_combination (1*v 0-2*v 1+15*v 3)*(by decide : (13:k)=0)
    · linear_combination (17*v 3)*(by decide : (13:k)=0)
    · linear_combination (8*v 3)*(by decide : (13:k)=0)
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [unpack,pack]
    · linear_combination (2*m 0 0+3*m 0 1+3*m 1 0+4*m 1 1)*(by decide : (13:k)=0)
    · linear_combination (3*m 0 1+3*m 1 0)*(by decide : (13:k)=0)
    · linear_combination (5*m 0 1+5*m 1 0)*(by decide : (13:k)=0)
    · linear_combination (-1*m 0 0+3*m 0 1+3*m 1 0-3*m 1 1)*(by decide : (13:k)=0)
private lemma red_elem (v : V) : red (elem v)=residue v := by
  change residue (ints (elem v))=_; rw [elem_spec]
private lemma sur : Function.Surjective red := by
  intro m; use elem (fun i => ((unpack m i).val:ℤ)); rw [red_elem]
  simpa [residue] using (both 0 m).2
private lemma ker (x : hurwitz) : red x=0 ↔ ∃ y : hurwitz, x=(13:ℤ) • y := by
  obtain ⟨v,rfl⟩ : ∃ v,elem v=x := ⟨_,ints_spec _⟩; constructor
  · rw [red_elem]; intro h; have hv := (both (fun i => (v i:k)) 0).1
    change unpack (residue v)=_ at hv; rw [h,show unpack 0=0 by decide +kernel] at hv
    have dv (i : Fin 4) : (13:ℤ)∣v i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun hv.symm i)
    choose w hw using dv; use elem w; apply Subtype.ext
    change qlin v=(13:ℤ) • qlin w; rw [←map_smul]; exact congrArg qlin (funext hw)
  · rintro ⟨y,h⟩; rw [h,map_zsmul]; ext i j; simp [zsmul_eq_mul,show (13:k)=0 by decide]
private abbrev N := Quaternion.normSq (R:=ℚ)
private def roundZ (a : ℚ) := ⌊a+1/2⌋
private lemma bounds (a : ℚ) : -1/2≤a-roundZ a ∧ a-roundZ a<1/2 := by
  have h := Int.floor_le (a+1/2); have h' := Int.lt_floor_add_one (a+1/2)
  unfold roundZ; constructor <;> linarith
private lemma cover (x : Q) : ∃ y ∈ hurwitz, N (x-y)<1 := by
  let a := roundZ x.re; let b := roundZ x.imI; let c := roundZ x.imJ; let d := roundZ x.imK
  let y : Q := ⟨a,b,c,d⟩
  have hy : y ∈ hurwitz := ⟨![a-d,b-d,c-d,2*d],by ext <;> simp [put,y]⟩
  by_cases hit : N (x-y)<1
  · exact ⟨y,hy,hit⟩
  have bd (r : ℚ) : (r-roundZ r)^2≤1/4 := by
    obtain ⟨l,h⟩ := bounds r; nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.le)]
  have full : N (x-y)=(x.re-a)^2+(x.imI-b)^2+(x.imJ-c)^2+(x.imK-d)^2 := by
    rw [Quaternion.normSq_def']; rfl
  rw [full] at hit
  have eq (r : ℚ) (h : (r-roundZ r)^2=1/4) : r-roundZ r= -1/2 := by
    obtain ⟨_,u⟩ := bounds r
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (r-roundZ r)^2=(1/2)^2 by linarith)) with h|h <;> linarith
  have H := bd x.re; have I := bd x.imI; have J := bd x.imJ; have K := bd x.imK
  change ¬ _ < 1 at hit; dsimp only [a,b,c,d] at hit
  have er := eq _ (show (x.re-roundZ x.re)^2=1/4 by linarith)
  have ei := eq _ (show (x.imI-roundZ x.imI)^2=1/4 by linarith)
  have ej := eq _ (show (x.imJ-roundZ x.imJ)^2=1/4 by linarith)
  have ek := eq _ (show (x.imK-roundZ x.imK)^2=1/4 by linarith)
  refine ⟨x,⟨![a-d,b-d,c-d,2*d-1],?_⟩,by simp [N]⟩
  ext <;> simp [put,a,b,c,d] <;> linarith
private lemma normNat (x : hurwitz) : ∃ n : ℕ, N x.val=n := by
  obtain ⟨v,rfl⟩ : ∃ v,elem v=x := ⟨_,ints_spec _⟩
  let n := v 0^2+v 1^2+v 2^2+v 3*(v 0+v 1+v 2)+v 3^2
  have eq : N (elem v).val=n := by simp [N,Quaternion.normSq_def',elem,put,n]; ring
  have h : 0≤n := by exact_mod_cast (show (0:ℚ)≤n by rw [←eq]; exact Quaternion.normSq_nonneg)
  exact ⟨n.toNat,by rw [←Int.cast_natCast (R:=ℚ),Int.toNat_of_nonneg h,eq]⟩


private def H : Submodule ℤ Q := qlin.range
private def upper : Subring M where
  carrier := {m | m 1 0=0}
  zero_mem' := rfl
  one_mem' := by decide
  add_mem' := by
    intro a b ha hb; change a 1 0+b 1 0=0; rw [show a 1 0=0 from ha,show b 1 0=0 from hb,add_zero]
  neg_mem' := by intro a ha; change -a 1 0=0; rw [show a 1 0=0 from ha,neg_zero]
  mul_mem' := by
    intro a b ha hb; change (a*b) 1 0=0
    simp [Matrix.mul_apply,Fin.sum_univ_two,show a 1 0=0 from ha,show b 1 0=0 from hb]
private def liftAdd (x : hurwitz) : Q := x.val
private def liftLin : hurwitz →ₗ[ℤ] Q := hurwitz.subtype.toIntLinearMap
private noncomputable def redLin : hurwitz →ₗ[ℤ] M := red.toAddMonoidHom.toIntLinearMap
/-- The Hurwitz elements whose residue matrix preserves the first coordinate line. -/
public noncomputable def eichler : Submodule ℤ (Quaternion ℚ) :=
  ((upper.comap red).toAddSubgroup.toIntSubmodule).map liftLin
private lemma Rmem (x : Q) : x ∈ eichler ↔ ∃ h : x ∈ hurwitz, red ⟨x,h⟩ 1 0=0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ⟨a.property,ha⟩
  · rintro ⟨h,hd⟩; exact ⟨⟨x,h⟩,hd,rfl⟩
private lemma Rsub : eichler≤H := by rintro x ⟨a,ha,rfl⟩; exact a.property
private lemma Hone : (1:Q) ∈ H := hurwitz.one_mem
private lemma Rone : (1:Q) ∈ eichler := ⟨1,(upper.comap red).one_mem,rfl⟩
private lemma conductor {x : Q} (hx : x ∈ H) : (13:ℤ) • x ∈ eichler := by
  let a : hurwitz := ⟨x,hx⟩
  exact ⟨(13:ℤ) • a,show ((red ((13:ℤ) • a)) 1 0)=0 by rw [(ker _).mpr ⟨a,rfl⟩]; rfl,rfl⟩
private def left (a : Q) : Q →ₗ[ℤ] Q where
  toFun := (a*·)
  map_add' := mul_add _
  map_smul' _ _ := mul_smul_comm ..
/-- Left multiplication of a lattice by an invertible rational quaternion. -/
public noncomputable def translate (u : (Quaternion ℚ)ˣ) (L : Submodule ℤ (Quaternion ℚ)) :
    Submodule ℤ (Quaternion ℚ) := L.map (left u.val)
private lemma translate_iff (u : Qˣ) (L : Submodule ℤ Q) (x : Q) :
    x ∈ translate u L ↔ (↑u⁻¹:Q)*x ∈ L := by
  constructor
  · rintro ⟨x,hx,rfl⟩; simpa [left] using hx
  · intro hx; exact ⟨_,hx,by change (u:Q)*((↑u⁻¹:Q)*x)=x; simp⟩
private lemma tm (u v : Qˣ) (L : Submodule ℤ Q) :
    translate u (translate v L)=translate (u*v) L := by
  ext x; simp only [translate_iff,_root_.mul_inv_rev,Units.val_mul,mul_assoc]
private lemma tprod (u : Qˣ) (L A : Submodule ℤ Q) : translate u L*A=translate u (L*A) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr; rintro _ ⟨a,ha,rfl⟩ b hb
    exact ⟨a*b,Submodule.mul_mem_mul ha hb,(mul_assoc ..).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    let T := (translate u L*A).comap (left u.val)
    have incl : L*A≤T := Submodule.mul_le.mpr (fun a ha b hb => by
      change (u:Q)*(a*b) ∈ translate u L*A; rw [←mul_assoc]
      exact Submodule.mul_mem_mul (show (u:Q)*a ∈ translate u L from ⟨a,ha,rfl⟩) hb)
    exact incl hx
private def stable (L A : Submodule ℤ Q) := ∀ x ∈ L, ∀ y ∈ A, x*y ∈ L
private lemma fullMul : H * H = H :=
  le_antisymm
    (Submodule.mul_le.mpr fun _ ha _ hb => hurwitz.mul_mem ha hb)
    (fun x hx => by simpa using Submodule.mul_mem_mul hx Hone)
/-- Local principality with denominators prime to the specified prime cleared on both sides. -/
public def localAt (p : ℕ) (L : Submodule ℤ (Quaternion ℚ)) : Prop :=
  ∃ g ∈ L, g≠0 ∧ ∃ n : ℕ, ¬p∣n ∧ ∀ x ∈ L, ∃ a ∈ eichler, (n:ℤ) • x=g*a
private lemma locT {p} {L} (h : localAt p L) (u : Qˣ) : localAt p (translate u L) := by
  obtain ⟨g,hg,hz,n,nd,H⟩ := h
  refine ⟨u.val*g,⟨g,hg,rfl⟩,mul_ne_zero u.ne_zero hz,n,nd,?_⟩
  rintro _ ⟨x,hx,rfl⟩; obtain ⟨a,ha,eq⟩ := H x hx
  exact ⟨a,ha,by change (n:ℤ) • (u.val*x)=_; rw [←mul_smul_comm,eq,mul_assoc]⟩
private lemma smallH (A : Submodule ℤ Q) (le : A ≤ H) (non : A ≠ ⊥) (st : stable A H) :
    ∃ u : Qˣ, A=translate u H := by
  classical
  let P (n : ℕ) := ∃ x ∈ A, x≠0 ∧ N x=n
  have ex : ∃ n, P n := by
    obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot non
    obtain ⟨n,h⟩ := normNat ⟨x,le hx⟩; exact ⟨n,x,hx,nz,h⟩
  obtain ⟨a,ha,nz,hmin⟩ := Nat.find_spec ex
  let u := Units.mk0 a nz
  refine ⟨u,le_antisymm ?_ ?_⟩
  · intro x hx; obtain ⟨b,hb,bd⟩ := cover ((↑u⁻¹:Q)*x); use b,hb
    change a*b=x; by_contra ne
    let y := x-a*b; have hy : y ∈ A := A.sub_mem hx (st _ ha _ hb)
    obtain ⟨n,hn⟩ := normNat ⟨y,le hy⟩
    have lo : Nat.find ex≤n := Nat.find_min' ex ⟨y,hy,sub_ne_zero.mpr (Ne.symm ne),hn⟩
    have idm : y=u.val*((↑u⁻¹:Q)*x-b) := by simp [y,u,mul_sub,nz]
    have H : N a≤N y := by rw [hn,hmin]; exact_mod_cast lo
    rw [idm,map_mul] at H
    exact (not_lt.mpr H) ((mul_lt_mul_of_pos_left bd
      (lt_of_le_of_ne Quaternion.normSq_nonneg
        (Ne.symm (Quaternion.normSq_ne_zero.mpr nz)))).trans_eq
      (mul_one _))
  · rintro _ ⟨x,hx,rfl⟩; exact st _ ha _ hx
private lemma principalHull {L : Submodule ℤ Q} (loc : localAt 13 L) :
    ∃ u : Qˣ, L * H = translate u H := by
  obtain ⟨g,hg,nz,d,nd,clear⟩ := loc
  have dn : d≠0 := by rintro rfl; exact nd (dvd_zero _)
  let u := Units.mk0 ((d:ℚ)⁻¹ • g) (smul_ne_zero (inv_ne_zero (by exact_mod_cast dn)) nz)
  let K := translate u⁻¹ L
  have le : K≤H := by
    rintro _ ⟨x,hx,rfl⟩; obtain ⟨a,ha,eq⟩ := clear x hx
    have e : u.val*a=x := by
      change ((d:ℚ)⁻¹ • g)*a=x
      rw [smul_mul_assoc,←eq,←Int.cast_smul_eq_zsmul ℚ,smul_smul]; push_cast; field_simp; simp
    change (↑u⁻¹:Q)*x ∈ H; rw [←e]; simpa using Rsub ha
  have Hle : K*H≤H := Submodule.mul_le.mpr (fun _ hx _ hy => hurwitz.mul_mem (le hx) hy)
  have non : K*H≠⊥ := by
    have m : (↑u⁻¹:Q)*g ∈ K*H  := by
      simpa using Submodule.mul_mem_mul
        (show (↑u⁻¹:Q)*g ∈ K from ⟨g,hg,rfl⟩) Hone
    intro e; rw [e] at m; exact mul_ne_zero u⁻¹.ne_zero nz m
  have st : stable (K*H) H := Submodule.mul_le.mp (by rw [mul_assoc,fullMul])
  obtain ⟨v,eq⟩ := smallH _ Hle non st; refine ⟨u*v,?_⟩
  have e := congrArg (translate u) eq
  rw [←tm u v H]; rw [←e]; unfold K; rw [tprod,tm,mul_inv_cancel]; ext x; simp [translate_iff]


private lemma starH {x : Q} (hx : x ∈ H) : star x ∈ H := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨![v 0+v 3,-v 1,-v 2,-v 3],by ext <;> simp [qlin,put] <;> ring⟩
private lemma inside {L : Submodule ℤ Q} (h : L * H = H) : L≤H := fun y hy =>
  h ▸ (by simpa only [mul_one] using Submodule.mul_mem_mul hy Hone)
private lemma holds {L : Submodule ℤ Q} (h : L * H = H) (s : stable L eichler) (a : hurwitz) :
    (13:ℤ) • (a:Q) ∈ L := by
  let T := L.comap ((13:ℤ) • LinearMap.id)
  have le : L*H≤T := Submodule.mul_le.mpr (fun x hx y hy => by
    change (13:ℤ) • (x*y) ∈ L; rw [←mul_smul_comm]; exact s _ hx _ (conductor hy))
  exact le (h.symm ▸ a.property)
private lemma transportStable {L : Submodule ℤ Q} (s : stable L eichler) (u : Qˣ) :
    stable (translate u L) eichler := by
  rintro _ ⟨x,hx,rfl⟩ y hy; exact ⟨x*y,s _ hx _ hy,(mul_assoc ..).symm⟩
private def matLeft (a : M) : M →ₗ[ℤ] M where
  toFun := (a*·)
  map_add' := mul_add _
  map_smul' _ _ := mul_smul_comm ..
private def matLine (a : Mˣ) : Submodule ℤ M :=
  upper.toAddSubgroup.toIntSubmodule.map (matLeft a.val)
private lemma natS (d : ℕ) (m : M) : (d:ℤ) • m=(d:k) • m := by
  apply Matrix.ext; intro i j; change (d:ℤ) • m i j=(d:k)*m i j; simp [zsmul_eq_mul]
private noncomputable def liftIdeal (a : Mˣ) : Submodule ℤ Q :=
  ((matLine a).comap redLin).map liftLin
private lemma lift_mem (a : Mˣ) (x : hurwitz) : (x:Q) ∈ liftIdeal a ↔
    (↑a⁻¹:M)*red x ∈ upper := by
  constructor
  · rintro ⟨z,⟨b,hb,eq⟩,hz⟩; have hh : z=x := Subtype.ext hz
    subst z; change a.val*b=red x at eq; rw [←eq]; simpa using hb
  · intro h; exact ⟨x,⟨_,h,by change a.val*((↑a⁻¹:M)*red x)=red x; simp⟩,rfl⟩
private lemma lift_sub (a : Mˣ) : liftIdeal a≤H := by rintro _ ⟨x,_,rfl⟩; exact x.property
private lemma liftedStable (a : Mˣ) : stable (liftIdeal a) eichler := by
  intro x hx y hy; let X : hurwitz := ⟨x,lift_sub a hx⟩; let Y : hurwitz := ⟨y,Rsub hy⟩
  have h := (lift_mem a X).mp hx
  have h' : red Y ∈ upper := (Rmem y).mp hy |>.choose_spec
  apply (lift_mem a (X*Y)).mpr; rw [map_mul,←mul_assoc]; exact upper.mul_mem h h'
private lemma normalized {L : Submodule ℤ Q} (h : L * H = H) (st : stable L eichler)
    (loc : localAt 13 L) :
    ∃ a : Mˣ,L=liftIdeal a := by
  obtain ⟨g,hg,ng,d,nd,clear⟩ := loc
  let G : hurwitz := ⟨g,inside h hg⟩; let C := (H.map (left g)).comap ((d:ℤ) • LinearMap.id)
  have le : L*H≤C := by
    apply Submodule.mul_le.mpr; intro x hx y hy; obtain ⟨b,hb,eq⟩ := clear x hx
    exact ⟨b*y,hurwitz.mul_mem (Rsub hb) hy,by
      change g*(b*y)=(d:ℤ) • (x*y); rw [←mul_assoc,←eq,smul_mul_assoc]⟩
  obtain ⟨b,hb,eb⟩ := le (h.symm ▸ Hone)
  let B : hurwitz := ⟨b,hb⟩; change g*b=(d:ℤ) • (1:Q) at eb
  have support : G*B=(d:ℤ) • (1:hurwitz) := Subtype.ext eb
  have hn : (d:k)≠0 := (ZMod.natCast_eq_zero_iff ..).not.mpr nd
  have unit : IsUnit (red G) := by
    have E : red G*red B=(d:k) • 1 := by rw [←map_mul,support,map_zsmul,map_one,natS]
    apply (Matrix.isUnit_iff_isUnit_det _).mpr; apply isUnit_iff_ne_zero.mpr; intro hz
    have H := congrArg Matrix.det E
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_smul,Matrix.det_one,mul_one] at H
    exact (pow_ne_zero _ hn) H.symm
  let u := unit.unit; have eu : u.val=red G := unit.unit_spec
  use u; ext z; constructor
  · intro hz; let Z : hurwitz := ⟨z,inside h hz⟩
    obtain ⟨a,ha,eq⟩ := clear z hz; let A : hurwitz := ⟨a,Rsub ha⟩
    have eq' : (d:ℤ) • Z=G*A := Subtype.ext eq
    have er := congrArg red eq'; rw [map_zsmul,map_mul,←eu] at er
    have em : (d:k) • ((↑u⁻¹:M)*red Z)=red A := by
      rw [←mul_smul_comm,←natS,er]; simp
    apply (lift_mem u Z).mpr; change _=0
    have h0 : red A 1 0=0 := ((Rmem a).mp ha).choose_spec
    have H := congrArg (fun m : M => m 1 0) em; change (d:k)*_=red A 1 0 at H
    exact (mul_eq_zero.mp (H.trans h0)).resolve_left hn
  · intro hz; let Z : hurwitz := ⟨z,lift_sub u hz⟩
    have H := (lift_mem u Z).mp hz; obtain ⟨A,hA⟩ := sur ((↑u⁻¹:M)*red Z)
    have ha : A.val ∈ eichler := ⟨A,show red A ∈ upper by rwa [hA],rfl⟩
    have e : red (Z-G*A)=0 := by rw [map_sub,map_mul,hA,←eu]; simp
    obtain ⟨D,hD⟩ := (ker _).mp e
    have eq : z-g*A.val=(13:ℤ) • D.val := congrArg Subtype.val hD
    exact (sub_add_cancel z (g*A.val)) ▸ L.add_mem (eq.symm ▸ holds h st D) (st _ hg _ ha)
private lemma holo (a : Mˣ) : liftIdeal a*H=H := by
  have incl : liftIdeal a*H≤H :=
    Submodule.mul_le.mpr (fun _ hy _ hz => hurwitz.mul_mem (lift_sub a hy) hz)
  obtain ⟨g,eg⟩ := sur a.val; obtain ⟨v,ev⟩ := sur (↑a⁻¹:M)
  have m : g.val ∈ liftIdeal a := (lift_mem a g).mpr (by rw [eg,a.inv_mul]; exact upper.one_mem)
  have z : red (1-g*v)=0 := by rw [map_sub,map_one,map_mul,eg,ev,a.mul_inv,sub_self]
  have one : (1:Q) ∈ liftIdeal a*H := by
    have mem : ((1-g*v:hurwitz):Q) ∈ liftIdeal a :=
      (lift_mem a _).mpr (by rw [z,mul_zero]; exact upper.zero_mem)
    have add := (liftIdeal a*H).add_mem (Submodule.mul_mem_mul mem Hone)
      (Submodule.mul_mem_mul m v.property)
    change (1-g.val*v.val)*1+g.val*v.val ∈ liftIdeal a*H at add
    simpa only [mul_one,sub_add_cancel] using add
  apply le_antisymm incl; intro x hx
  have st : stable (liftIdeal a*H) H := Submodule.mul_le.mp (by rw [mul_assoc,fullMul])
  simpa only [one_mul] using st _ one _ hx
private lemma locLift (a : Mˣ) (p : ℕ) (hp : p.Prime) : localAt p (liftIdeal a) := by
  have ck (z : hurwitz) : (13:ℤ) • z.val ∈ liftIdeal a := (lift_mem a ((13:ℤ) • z)).mpr
    (by rw [(ker _).mpr ⟨z,rfl⟩,mul_zero]; exact upper.zero_mem)
  by_cases eq : p=13
  · subst p; obtain ⟨g,eg⟩ := sur a.val
    have nz : g.val≠0 := by
      intro hz; have : g=0 := Subtype.ext hz; rw [this,map_zero] at eg; exact a.ne_zero eg.symm
    let gs : hurwitz := ⟨star g.val,starH g.property⟩
    obtain ⟨n,hn⟩ := normNat g; have h : gs*g=(n:ℤ) • (1:hurwitz) := by
      apply Subtype.ext; change star g.val*g.val=(n:ℤ) • (1:Q)
      rw [Quaternion.star_mul_self,hn]; ext <;> simp [zsmul_eq_mul]
    have h' : red gs*a.val=(n:k) • (1:M) := by rw [←eg,←map_mul,h,map_zsmul,map_one,natS]
    have nd : ¬13∣n := by
      intro dvd; have zero : (n:k)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd
      rw [zero,zero_smul] at h'
      have hz := congrArg (· *(↑a⁻¹:M)) h'; rw [mul_assoc,a.mul_inv,mul_one,zero_mul] at hz
      obtain ⟨y,hy⟩ := (ker gs).mp hz; let ys : hurwitz := ⟨star y.val,starH y.property⟩
      have eq : g=(13:ℤ) • ys := by
        apply Subtype.ext; change g.val=(13:ℤ) • star y.val
        have hh : star g.val=(13:ℤ) • y.val := congrArg Subtype.val hy
        simpa only [star_star,star_zsmul] using congrArg star hh
      exact a.ne_zero (eg.symm.trans ((ker g).mpr ⟨ys,eq⟩))
    refine ⟨g.val,(lift_mem a g).mpr (by rw [eg,a.inv_mul]; exact upper.one_mem),nz,n,nd,?_⟩
    intro x hx; let X : hurwitz := ⟨x,lift_sub a hx⟩
    have scalar : red gs=(n:k) • (↑a⁻¹:M) := by
      have eq := congrArg (· *(↑a⁻¹:M)) h'
      simpa only [mul_assoc,a.mul_inv,mul_one,smul_mul_assoc,one_mul] using eq
    have hm : red (gs*X) ∈ upper := by
      rw [map_mul,scalar,smul_mul_assoc]; change (n:k)*_=0
      rw [show ((↑a⁻¹:M)*red X) 1 0=0 from (lift_mem a X).mp hx,mul_zero]
    refine ⟨(gs*X).val,⟨gs*X,hm,rfl⟩,?_⟩
    change (n:ℤ) • x=g.val*(star g.val*x)
    rw [←mul_assoc,Quaternion.self_mul_star,hn]; ext <;> simp [zsmul_eq_mul]
  · have nd : ¬p∣13 := fun h => eq ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    refine ⟨(13:ℤ) • (1:Q),ck 1,by
      intro h
      have z := congrArg (fun x : Q => x.re) h
      change (13:ℤ) • (1:ℚ)=0 at z
      norm_num at z,13^2,fun h => nd (hp.dvd_of_dvd_pow h),?_⟩
    intro x hx; refine ⟨(13:ℤ) • x,conductor (lift_sub a hx),?_⟩
    rw [smul_mul_assoc,one_mul,←mul_smul]; norm_num


private abbrev S := Option k
private def frame : S → Mˣ
  | none => 1
  | some r => ⟨!![r,-1;1,0],!![0,1;-1,r],by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
private lemma invUpper (a : Mˣ) (h : a.val ∈ upper) : (↑a⁻¹:M) ∈ upper := by
  change a.val 1 0=0 at h; change (↑a⁻¹:M) 1 0=0
  have e₀ := congrArg (fun m : M => m 1 0) a.mul_inv
  have e₁ := congrArg (fun m : M => m 1 1) a.mul_inv
  simp [Matrix.mul_apply,Fin.sum_univ_two,h] at e₀ e₁
  simpa only [Matrix.coe_units_inv] using e₀.resolve_left (fun z => by simp [z] at e₁)
private lemma matEq (a b : Mˣ) : liftIdeal a=liftIdeal b ↔ (↑b⁻¹:M)*a.val ∈ upper := by
  constructor
  · intro h; obtain ⟨x,eq⟩ := sur a.val
    have m : x.val ∈ liftIdeal a := (lift_mem a x).mpr (by rw [eq,a.inv_mul]; exact upper.one_mem)
    rw [h] at m; simpa only [eq] using (lift_mem b x).mp m
  · intro h; have hi : (↑a⁻¹:M)*b.val ∈ upper := invUpper (b⁻¹*a) h
    have incl (u v : Mˣ) (ok : (↑v⁻¹:M)*u.val ∈ upper) : liftIdeal u≤liftIdeal v := by
      intro x hx; let X : hurwitz := ⟨x,lift_sub u hx⟩; apply (lift_mem v X).mpr
      simpa only [mul_assoc,Units.mul_inv_cancel_left] using upper.mul_mem ok ((lift_mem u X).mp hx)
    exact le_antisymm (incl _ _ h) (incl _ _ hi)
private lemma asLine (a : Mˣ) : ∃ s : S,liftIdeal a=liftIdeal (frame s) := by
  by_cases hz : a.val 1 0=0
  · exact ⟨none,(matEq ..).mpr (by change ((1:M)*a.val) 1 0=0; rwa [one_mul])⟩
  · refine ⟨some (a.val 0 0/a.val 1 0),(matEq ..).mpr ?_⟩
    change (!![0,1;-1,a.val 0 0/a.val 1 0]*a.val) 1 0=0
    simp [Matrix.mul_apply,Fin.sum_univ_two,hz]
private def qUnit (v : hurwitzˣ) : Qˣ := Units.map hurwitz.subtype.toMonoidHom v
private noncomputable def mUnit (v : hurwitzˣ) : Mˣ := Units.map red.toMonoidHom v
private lemma preserves (g : Qˣ) (h : translate g H = H) : ∃ v : hurwitzˣ,qUnit v=g := by
  have hg : (g:Q) ∈ H := h ▸ (show (g:Q) ∈ translate g H from ⟨1,Hone,mul_one _⟩)
  have hi : (↑g⁻¹:Q) ∈ H := by simpa only [mul_one] using (translate_iff g H 1).mp (h.symm ▸ Hone)
  use ⟨⟨g.val,hg⟩,⟨(↑g⁻¹:Q),hi⟩,Subtype.ext g.mul_inv,Subtype.ext g.inv_mul⟩
  rfl
private lemma mv (v : hurwitzˣ) (a : Mˣ) :
    translate (qUnit v) (liftIdeal a)=liftIdeal (mUnit v*a) := by
  have test (x : hurwitz) : (v.val*x).val ∈ liftIdeal (mUnit v*a) ↔ x.val ∈ liftIdeal a := by
    rw [lift_mem,lift_mem,map_mul]
    change ((↑(mUnit v*a)⁻¹:M)*((mUnit v).val*red x) ∈ upper) ↔ _
    simp only [_root_.mul_inv_rev,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩; exact (test ⟨y,lift_sub a hy⟩).mpr hy
  · intro y hy; let Y : hurwitz := ⟨y,lift_sub _ hy⟩
    let X := (↑v⁻¹:hurwitz)*Y; have eq : v.val*X=Y := by simp [X]
    exact ⟨X.val,(test X).mp (eq.symm ▸ hy),congrArg Subtype.val eq⟩
private def transRel (L K : Submodule ℤ Q) := ∃ u : Qˣ,translate u L=K
private lemma liftRel (a b : Mˣ) : transRel (liftIdeal a) (liftIdeal b) ↔
    ∃ v : hurwitzˣ,(↑b⁻¹:M)*(mUnit v).val*a.val ∈ upper := by
  constructor
  · rintro ⟨u,he⟩; have h' := congrArg (· *H) he; rw [tprod,holo,holo] at h'
    obtain ⟨v,rfl⟩ := preserves _ h'; rw [mv] at he
    exact ⟨v,by simpa only [Units.val_mul,mul_assoc] using (matEq ..).mp he⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,(mv v a).trans ((matEq ..).mpr (by simpa only [Units.val_mul,mul_assoc] using hv))⟩
private lemma fullNorm (u : hurwitzˣ) : N u.val.val=1 := by
  obtain ⟨n,hn⟩ := normNat u.val; obtain ⟨m,hm⟩ := normNat (↑u⁻¹:hurwitz)
  have eq := congrArg N (congrArg Subtype.val u.mul_inv)
  change N (u.val.val*(↑u⁻¹:hurwitz).val)=N 1 at eq
  rw [map_mul,map_one,hn,hm] at eq; have z : n*m=1 := by exact_mod_cast eq
  rw [hn,Nat.eq_one_of_dvd_one ⟨m,z.symm⟩,Nat.cast_one]
private def table : Fin 24 → V := ![
  ![-1,-1,-1,1],
  ![-1,-1,-1,2],
  ![-1,-1,0,1],
  ![-1,0,-1,1],
  ![-1,0,0,0],
  ![-1,0,0,1],
  ![0,-1,-1,1],
  ![0,-1,0,0],
  ![0,-1,0,1],
  ![0,0,-1,0],
  ![0,0,-1,1],
  ![0,0,0,-1],
  ![0,0,0,1],
  ![0,0,1,-1],
  ![0,0,1,0],
  ![0,1,0,-1],
  ![0,1,0,0],
  ![0,1,1,-1],
  ![1,0,0,-1],
  ![1,0,0,0],
  ![1,0,1,-1],
  ![1,1,0,-1],
  ![1,1,1,-2],
  ![1,1,1,-1]]
private lemma wu (i : Fin 24) : N (put (table i))=1 := by revert i; decide +kernel
private noncomputable def unit (i : Fin 24) : hurwitzˣ :=
  let x := elem (table i)
  let y : hurwitz := ⟨star x.val,starH x.property⟩
  ⟨x,y,Subtype.ext (by
    change x.val*star x.val=1; rw [Quaternion.self_mul_star,show N x.val=1 from wu i]; rfl),
    Subtype.ext (by
      change star x.val*x.val=1; rw [Quaternion.star_mul_self,show N x.val=1 from wu i]; rfl)⟩
private def valbox (b : Fin 4 → Fin 5) : V := fun i => (b i:ℤ)-2
private lemma unitsOnto (u : hurwitzˣ) : ∃ i : Fin 24,unit i=u := by
  let v := ints u.val; have he : elem v=u.val := ints_spec _
  have hn : N (put v)=1 := by change N (elem v).val=1; rw [he,fullNorm]
  have en : (2*v 0+v 3)^2+(2*v 1+v 3)^2+(2*v 2+v 3)^2+v 3^2=4 := by
    exact_mod_cast (show (2*(v 0:ℚ)+v 3)^2+(2*(v 1:ℚ)+v 3)^2+(2*(v 2:ℚ)+v 3)^2+(v 3:ℚ)^2=4 by
      rw [Quaternion.normSq_def'] at hn; dsimp [put] at hn; linarith only [hn])
  have bd (i : Fin 4) : -2≤v i ∧ v i≤2 := by
    have box (a : ℤ) (h : a^2≤4) : -2≤a ∧ a≤2 := by constructor <;> nlinarith
    have D := box (v 3) (by
      nlinarith [sq_nonneg (2*v 0+v 3),sq_nonneg (2*v 1+v 3),sq_nonneg (2*v 2+v 3)])
    have A := box (2*v 0+v 3) (by
      nlinarith [sq_nonneg (2*v 1+v 3),sq_nonneg (2*v 2+v 3),sq_nonneg (v 3)])
    have B := box (2*v 1+v 3) (by
      nlinarith [sq_nonneg (2*v 0+v 3),sq_nonneg (2*v 2+v 3),sq_nonneg (v 3)])
    have C := box (2*v 2+v 3) (by
      nlinarith [sq_nonneg (2*v 0+v 3),sq_nonneg (2*v 1+v 3),sq_nonneg (v 3)])
    fin_cases i
    · change -2≤v 0 ∧ v 0≤2; omega
    · change -2≤v 1 ∧ v 1≤2; omega
    · change -2≤v 2 ∧ v 2≤2; omega
    · exact D
  let b : Fin 4 → Fin 5 := fun i => ⟨(v i+2).toNat,by have := bd i; omega⟩
  have ev : valbox b=v := by funext i; have := bd i; dsimp [valbox,b]; omega
  have cert : ∀ b : Fin 4 → Fin 5, N (put (valbox b))=1 → ∃ i, table i=valbox b := by decide +kernel
  obtain ⟨i,hi⟩ := cert b (ev.symm ▸ hn); use i; apply Units.ext
  change elem (table i)=u.val; rwa [hi,ev]


private def move (i : Fin 24) (s t : S) : Bool :=
  decide (((↑(frame t)⁻¹:M)*residue (table i)*(frame s).val) 1 0=0)
private lemma unitRed (i : Fin 24) : (mUnit (unit i)).val=residue (table i) := red_elem _
private lemma same (s t : S) : transRel (liftIdeal (frame s)) (liftIdeal (frame t)) ↔
    ∃ i,move i s t=true := by
  rw [liftRel]; constructor
  · rintro ⟨v,h⟩; obtain ⟨i,rfl⟩ := unitsOnto v; use i; apply decide_eq_true
    change ((↑(frame t)⁻¹:M)*(mUnit (unit i)).val*(frame s).val) 1 0=0 at h; rwa [unitRed] at h
  · rintro ⟨i,h⟩; use unit i; change ((↑(frame t)⁻¹:M)*(mUnit (unit i)).val*(frame s).val) 1 0=0
    rw [unitRed]; exact of_decide_eq_true h
/-- The lattice over a residue line of slope first coordinate divided by second coordinate. -/
public noncomputable def lineIdeal (s : Option (ZMod 13)) : Submodule ℤ (Quaternion ℚ) :=
  liftIdeal (frame s)
private def repSlope (r : Fin 3) : S := some (![0,2,3] r)
/-- Three reconstructed Eichler lattices given by slopes zero, two, and three. -/
public noncomputable def representative (r : Fin 3) : Submodule ℤ (Quaternion ℚ) :=
  liftIdeal (frame (repSlope r))
private lemma unitInj : Function.Injective (fun i => qUnit (unit i)) := by
  intro i j eq; have h := congrArg (fun u : Qˣ => u.val) eq
  change put (table i)=put (table j) at h
  exact (by decide +kernel : Function.Injective table) (put_inj h)
private lemma fixed (i : Fin 24) (s t : S) :
    translate (qUnit (unit i)) (liftIdeal (frame s))=liftIdeal (frame t) ↔ move i s t=true := by
  rw [mv,matEq]; change (((↑(frame t)⁻¹:M)*((mUnit (unit i)).val*(frame s).val)) 1 0=0) ↔ _
  rw [unitRed,←mul_assoc]; exact (decide_eq_true_iff).symm
private lemma natStab (s : S) :
    Nat.card {u : Qˣ // translate u (liftIdeal (frame s))=liftIdeal (frame s)}=
      (Finset.univ.filter fun i : Fin 24 => move i s s).card := by
  let f (i : {i : Fin 24 // move i s s=true}) :
      {u : Qˣ // translate u (liftIdeal (frame s))=liftIdeal (frame s)} :=
    ⟨qUnit (unit i.val),(fixed ..).mpr i.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq; exact Subtype.ext (unitInj (congrArg Subtype.val eq))
    · rintro ⟨u,h⟩; have hH := congrArg (· *H) h; rw [tprod,holo] at hH
      obtain ⟨v,rfl⟩ := preserves _ hH; obtain ⟨i,rfl⟩ := unitsOnto v
      exact ⟨⟨i,(fixed ..).mp h⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma relComp {A B C : Submodule ℤ Q} (h : transRel A B)
    (h' : transRel B C) : transRel A C := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := h'; exact ⟨v*u,(tm ..).symm⟩
private lemma relSym {A B : Submodule ℤ Q} (h : transRel A B) : transRel B A := by
  obtain ⟨u,rfl⟩ := h; use u⁻¹; rw [tm,inv_mul_cancel]; ext x; simp [translate_iff]
private lemma orbitCert : (∀ s : S, ∃ r, ∃ i, move i s (repSlope r)=true) ∧
    (∀ a b : Fin 3,(∃ i,move i (repSlope a) (repSlope b)=true) → a=b) ∧
    (∀ r : Fin 3,
      (Finset.univ.filter (fun s : S => ∃ i,move i s (repSlope r)=true)).card=![6,4,4] r) ∧
    (∀ r : Fin 3,
      (Finset.univ.filter (fun i => move i (repSlope r) (repSlope r))).card=![4,6,6] r) := by
  decide +kernel
private lemma classify {L : Submodule ℤ Q} (st : stable L eichler)
    (loc : ∀ p, p.Prime → localAt p L) :
    ∃! r, transRel L (representative r) := by
  obtain ⟨u,eu⟩ := principalHull (loc 13 (by decide))
  let K := translate u⁻¹ L
  have eh : K*H=H := by unfold K; rw [tprod,eu,tm,inv_mul_cancel]; ext x; simp [translate_iff]
  obtain ⟨a,ea⟩ := normalized eh (transportStable st u⁻¹) (locT (loc 13 (by decide)) u⁻¹)
  obtain ⟨s,es⟩ := asLine a; obtain ⟨r,i,hi⟩ := orbitCert.1 s
  have h := relComp (show transRel L (liftIdeal (frame s)) from ⟨u⁻¹,ea.trans es⟩)
    ((same ..).mpr ⟨i,hi⟩)
  refine ⟨r,h,?_⟩; intro r' hr; exact orbitCert.2.1 _ _ ((same ..).mp (relComp (relSym hr) h))

end ThirteenHurwitz

open ThirteenHurwitz in
/-- **Three Eichler ideal classes at level thirteen in the Hurwitz algebra.**
In the rational Hamilton algebra take the Hurwitz order. Modulo thirteen send i to the diagonal
matrix with entries 5 and −5, and j to $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$. In the suborder
preserving the first coordinate line, every locally principal fractional right ideal is equivalent
to exactly one of three lattices. To obtain them, take the Hurwitz elements whose residue matrix
sends the first coordinate line into the line of slope zero, two, or three, with slope x/y.
The Hurwitz units have orbits of sizes six, four and four on the fourteen lines. The corresponding
left orders have four, six and six units, so the mass with units modulo the central signs is 7/6.

Source: John Voight, *Quaternion Algebras*, [§26.6.1–4, pp. 432–433](https://jvoight.github.io/quat-book.pdf#page=452).
The general description of the fiber under extension of ideals is specialized here to level
thirteen; the orbit sizes and unit counts are computed in this specialization. -/
public theorem three_eichler_ideal_classes_at_level_thirteen_in_the_hurwitz_algebra :
    let V := Quaternion ℚ
    let S := Option (ZMod 13)
    let L (s : S) := lineIdeal s
    let equivalent (A B : Submodule ℤ V) := ∃ u : Vˣ,translate u A=B
    let count (r : Fin 3) := Nat.card {u : Vˣ // translate u (representative r)=representative r}
    (∀ r, (∀ x ∈ representative r, ∀ y ∈ eichler,x*y ∈ representative r) ∧
      ∀ p, Nat.Prime p → localAt p (representative r)) ∧
    (∀ A : Submodule ℤ V, (∀ x ∈ A, ∀ y ∈ eichler,x*y ∈ A) →
      (∀ p, Nat.Prime p → localAt p A) → ∃! r, equivalent A (representative r)) ∧
    Function.Injective L ∧
    (∀ s t : S, equivalent (L s) (L t) ↔ ∃ v : hurwitzˣ,
      translate (Units.map hurwitz.subtype.toMonoidHom v) (L s)=L t) ∧
    (∀ r, Nat.card {s : S // equivalent (L s) (representative r)}=![6,4,4] r) ∧
    (∀ r, count r=![4,6,6] r) ∧ (∑ r,2/(count r:ℚ))=7/6 := by
  have C (r : Fin 3) : Nat.card {u : (Quaternion ℚ)ˣ //
      translate u (representative r)=representative r}=![4,6,6] r :=
    (natStab (repSlope r)).trans (orbitCert.2.2.2 r)
  refine ⟨fun r => ⟨liftedStable _,locLift _⟩,fun _ h h' => classify h h',?_,?_,?_,C,?_⟩
  · intro s t h
    have e := (matEq (frame s) (frame t)).mp h
    exact (by decide +kernel : ∀ s t : Option (ZMod 13),
      ((↑(frame t)⁻¹:M)*(frame s).val) 1 0=0 → s=t) _ _ e
  · intro s t; constructor
    · intro h; obtain ⟨i,hi⟩ := (same ..).mp h; exact ⟨unit i,(fixed ..).mpr hi⟩
    · rintro ⟨u,hu⟩; exact ⟨_,hu⟩
  · intro r; let P (s : Option (ZMod 13)) := ∃ i,move i s (repSlope r)=true
    change Nat.card {s : S // transRel (liftIdeal (frame s)) (liftIdeal (frame (repSlope r)))}=_
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun s => same s (repSlope r)))]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; exact orbitCert.2.2.1 r
  · simp only [C,Fin.sum_univ_three]; norm_num

end MetaMathlibExt
