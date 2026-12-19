/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GreenbergQuartic
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
noncomputable section
public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨1,0,0,(-115),392⟩
public abbrev E (R : Type*) [CommRing R] := (W R).toAffine
private def pt {R : Type*} [Field R] [(E R).IsElliptic] (x y : R)
    (h : y ^ 2 + x * y = x ^ 3 + (-115) * x + 392) : (E R).Point := Point.some x y
      (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by
  change y^2+1*x*y+0*y=x^3+0*x^2+(-115)*x+392; linear_combination h)))
public def xy {R : Type*} [Field R] : (E R).Point → Option (R×R)
  | .zero => none
  | .some x y _ => some (x,y)
public def count (p : ℕ) [NeZero p] := 1 + (Finset.univ.filter fun v:ZMod p×ZMod p =>
    v.2^2+v.1*v.2=v.1^3+(-115)*v.1+392).card
open scoped QuadraticAlgebra
public abbrev H := QuadraticAlgebra ℚ 2 0
public local instance realPair : Fact (∀ t:ℚ,t^2≠2+0*t) := ⟨fun t e => (by decide +kernel :
    ¬IsSquare (2:ℚ)) ⟨t,by simpa [sq] using e.symm⟩⟩
public def s : H := ⟨0,1⟩
public abbrev K := QuadraticAlgebra H (2+s) 0
public local instance realFour : Fact (∀ t:H,t^2≠2+s+0*t) := ⟨by
  rintro ⟨a,b⟩ e; rw [zero_mul,add_zero,sq] at e
  have h := congrArg QuadraticAlgebra.re e; have j:=congrArg QuadraticAlgebra.im e
  norm_num [s,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at h j
  apply (by decide +kernel : ¬IsSquare (2:ℚ)); refine ⟨a^2-2*b^2,?_⟩
  linear_combination -(a^2+2*b^2+2)*h+2*(2*a*b+1)*j⟩
public def v : K := ⟨0,1⟩
public def act (z : K) : K := ⟨⟨z.re.re,-z.re.im⟩,⟨-z.im.re-2*z.im.im,z.im.re+z.im.im⟩⟩
private lemma plusK (a b c d e f g h : ℚ) :
    (⟨⟨a,b⟩,⟨c,d⟩⟩:K)+(⟨⟨e,f⟩,⟨g,h⟩⟩:K)=⟨⟨a+e,b+f⟩,⟨c+g,d+h⟩⟩ := rfl
private lemma timesK (a b c d e f g h : ℚ) :
    (⟨⟨a,b⟩,⟨c,d⟩⟩:K)*(⟨⟨e,f⟩,⟨g,h⟩⟩:K)=
    ⟨⟨a*e+2*b*f+(2*c+2*d)*g+2*(c+2*d)*h,a*f+b*e+(2*c+2*d)*h+(c+2*d)*g⟩,
     ⟨a*g+2*b*h+c*e+2*d*f,a*h+b*g+c*f+d*e⟩⟩ := by
  change (QuadraticAlgebra.mk _ _ : K)=_
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
  all_goals dsimp [s,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add]
  all_goals norm_num [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]; ring
private lemma mulAct (x y : K) : act (x*y)=act x*act y := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩; rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
  rw [timesK]; unfold act; dsimp only; rw [timesK]; ext <;> dsimp only <;> ring
private lemma fourth (z : K) : act (act (act (act z)))=z := by
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩; ext <;> dsimp [act] <;> ring
public def sigma : K ≃+* K where
  toFun:=act; invFun:=fun z => act (act (act z))
  left_inv:=fourth; right_inv:=fourth; map_mul':=mulAct
  map_add':=by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩; rw [plusK]; unfold act; dsimp only; rw [plusK]
    ext <;> dsimp only <;> ring
private local instance smooth : (E K).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def ss : K := ⟨s,0⟩
public def xQ := 40+36*ss
public def P := pt (0:K) (14*ss) (by decide +kernel)
public def Q := pt xQ (((492+312*ss)*v-xQ)/2) (by decide +kernel)
public def conjugate (P : (E K).Point) := (xy P).map (fun z => (sigma z.1,sigma z.2))
private def cyc {G : Type*} [AddCommGroup G] {n : ℕ} (P : G) (h : n • P = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G P,by simpa using h⟩
private lemma cycv {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n] (P : G) (h : n • P = 0)
    (x : ZMod n) : cyc P h x=x.val • P := by
  have e : ((x.val:ℤ):ZMod n)=x := by simp
  calc
    _ = cyc P h ((x.val:ℤ):ZMod n) := congrArg _ e.symm
    _ = (x.val:ℤ) • P := ZMod.lift_coe ..
    _ = _ := natCast_zsmul ..
namespace At31
public local instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
private local instance smooth31 : (E (ZMod 31)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public abbrev F := ZMod 31
public abbrev R := ZMod 20
public def roots : Fin 4→F := ![5,17,26,14]
public def xyP (j : Fin 4) : F×F := (0,14*((roots j)^2-2))
public def xyQ (j : Fin 4) : F×F := let r:=roots j; let z:=r^2-2; let x:=40+36*z
(x,((492+312*z)*r-x)/2)
private abbrev on (w : F × F) := w.2 ^ 2 + w.1 * w.2 = w.1 ^ 3 + (-115) * w.1 + 392
public def P (j : Fin 4) := pt (xyP j).1 (xyP j).2 ((by decide +kernel : ∀ j,on (xyP j)) j)
public def Q (j : Fin 4) := pt (xyQ j).1 (xyQ j).2 ((by decide +kernel : ∀ j,on (xyQ j)) j)
private def T := pt (4:F) 29 (by decide +kernel)
private def bP : R →+ (E F).Point := cyc (P 0) (by decide +kernel)
private def bT : ZMod 2 →+ (E F).Point := cyc T (by decide +kernel)
private def basis := bP.coprod bT
private lemma bv (w : R × ZMod 2) : basis w = w.1.val • P 0 + w.2.val • T := by
  rw [basis,AddMonoidHom.coprod_apply]; exact congrArg₂ (·+·) (cycv ..) (cycv ..)
private lemma inj : Function.Injective basis := by
  intro x y e; apply sub_eq_zero.mp; have z : basis (x-y)=0 := by rw [map_sub,e,sub_self]
  rw [bv] at z
  exact (by decide +kernel : ∀ a:R,∀ b:ZMod 2, a.val • P 0+b.val • T=0 → (a,b)=0) _ _ z
private def lp : Fin 4→R×ZMod 2 := ![(1,0),(-1,0),(1,0),(-1,0)]
private def lq : Fin 4→R×ZMod 2 := ![(1,0),(4,0),(19,0),(16,0)]
private lemma logs (i : Fin 4) : P i=basis (lp i) ∧ Q i=basis (lq i) := by
  rw [bv,bv]; revert i; decide +kernel
public abbrev V := R×R×R
private def hom (j : Fin 4) := (cyc (P j) ((by decide +kernel : ∀ j,20 • P j=0) j)).coprod
    ((cyc (Q j) ((by decide +kernel : ∀ j,20 • Q j=0) j)).coprod (cyc (Q (j+1))
      ((by decide +kernel : ∀ j,20 • Q j=0) (j+1))))
public def joint : V →+ (Fin 4→(E F).Point) := AddMonoidHom.pi hom
private lemma jv (w : V) (j : Fin 4) : joint w j=w.1.val • P j+w.2.1.val • Q j+w.2.2.val • Q
    (j+1) := by
  change hom j w=_; dsimp only [hom,AddMonoidHom.coprod_apply]; rw [cycv,cycv,cycv,add_assoc]
private abbrev numeric (w : V) := ∀ j : Fin 4,w.1.val • lp j+w.2.1.val • lq j+w.2.2.val • lq (j+1)=0
private lemma zero (w : V) : joint w=0 ↔ numeric w := by
  rw [funext_iff]; apply forall_congr'; intro j
  rw [Pi.zero_apply,jv,(logs j).1,(logs j).2,(logs (j+1)).2,←map_nsmul,←map_nsmul,←map_nsmul,
    ←map_add,←map_add,map_eq_zero_iff _ inj]
private lemma ordP (j : Fin 4) : addOrderOf (P j)=20 := by
  apply (addOrderOf_eq_iff (by decide : 0<20)).mpr
  refine ⟨(by decide +kernel : ∀ j,20 • P j=0) j,?_⟩
  intro k hk h0
  exact (by decide +kernel : ∀ (j : Fin 4) (i : Fin 20),0 < i.val → i.val • P j≠0) j ⟨k,hk⟩ h0
private lemma ordQ (j : Fin 4) : addOrderOf (Q j)=(![20,5,20,5]:Fin 4→ℕ) j := by
  apply (addOrderOf_eq_iff ((by decide +kernel : ∀ i:Fin 4,0<(![20,5,20,5]:Fin 4→ℕ) i) j)).mpr
  refine ⟨(by decide +kernel : ∀ i:Fin 4,(![20,5,20,5]:Fin 4→ℕ) i • Q i=0) j,?_⟩
  intro k hk h0; obtain h:= (by decide +kernel : ∀ i:Fin 4,(![20,5,20,5]:Fin 4→ℕ) i≤20) j
  exact (by decide +kernel : ∀ (j : Fin 4) (i : Fin 20), i.val<(![20,5,20,5]:Fin 4→ℕ) j →
    0 < i.val → i.val • Q j≠0) j ⟨k,by omega⟩ hk h0
private lemma ker (w : V) : joint w=0 ↔ w=0 ∨ w=(10,10,10) := by
  rw [zero]; rcases w with ⟨a,b,c⟩; revert c b a; decide +kernel
end At31
namespace At47
public local instance prime47 : Fact (Nat.Prime 47) := ⟨by decide⟩
private local instance smooth47 : (E (ZMod 47)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public abbrev F := ZMod 47
public abbrev R := ZMod 14
public def roots : Fin 4→F := ![3,18,44,29]
public def xyP (j : Fin 4) : F×F := (0,14*((roots j)^2-2))
public def xyQ (j : Fin 4) : F×F := let r:=roots j; let z:=r^2-2; let x:=40+36*z
(x,((492+312*z)*r-x)/2)
private abbrev on (w : F × F) := w.2 ^ 2 + w.1 * w.2 = w.1 ^ 3 + (-115) * w.1 + 392
public def P (j : Fin 4) := pt (xyP j).1 (xyP j).2 ((by decide +kernel : ∀ j,on (xyP j)) j)
public def Q (j : Fin 4) := pt (xyQ j).1 (xyQ j).2 ((by decide +kernel : ∀ j,on (xyQ j)) j)
private def T := pt (4:F) 45 (by decide +kernel)
private def bP : R →+ (E F).Point := cyc (P 0) (by decide +kernel)
private def bT : ZMod 2 →+ (E F).Point := cyc T (by decide +kernel)
private def basis := bP.coprod bT
private lemma bv (w : R × ZMod 2) : basis w = w.1.val • P 0 + w.2.val • T := by
  rw [basis,AddMonoidHom.coprod_apply]; exact congrArg₂ (·+·) (cycv ..) (cycv ..)
private lemma inj : Function.Injective basis := by
  intro x y e; apply sub_eq_zero.mp; have z : basis (x-y)=0 := by rw [map_sub,e,sub_self]
  rw [bv] at z
  exact (by decide +kernel : ∀ a:R,∀ b:ZMod 2, a.val • P 0+b.val • T=0 → (a,b)=0) _ _ z
private def lp : Fin 4→R×ZMod 2 := ![(1,0),(-1,0),(1,0),(-1,0)]
private def lq : Fin 4→R×ZMod 2 := ![(5,1),(7,0),(9,1),(7,0)]
private lemma logs (i : Fin 4) : P i=basis (lp i) ∧ Q i=basis (lq i) := by
  rw [bv,bv]; revert i; decide +kernel
public abbrev V := R×R×R
private def hom (j : Fin 4) := (cyc (P j) ((by decide +kernel : ∀ j,14 • P j=0) j)).coprod
    ((cyc (Q j) ((by decide +kernel : ∀ j,14 • Q j=0) j)).coprod (cyc (Q (j+1))
      ((by decide +kernel : ∀ j,14 • Q j=0) (j+1))))
public def joint : V →+ (Fin 4→(E F).Point) := AddMonoidHom.pi hom
private lemma jv (w : V) (j : Fin 4) : joint w j=w.1.val • P j+w.2.1.val • Q j+w.2.2.val • Q
    (j+1) := by
  change hom j w=_; dsimp only [hom,AddMonoidHom.coprod_apply]; rw [cycv,cycv,cycv,add_assoc]
private abbrev numeric (w : V) := ∀ j : Fin 4,w.1.val • lp j+w.2.1.val • lq j+w.2.2.val • lq (j+1)=0
private lemma zero (w : V) : joint w=0 ↔ numeric w := by
  rw [funext_iff]; apply forall_congr'; intro j
  rw [Pi.zero_apply,jv,(logs j).1,(logs j).2,(logs (j+1)).2,←map_nsmul,←map_nsmul,←map_nsmul,
    ←map_add,←map_add,map_eq_zero_iff _ inj]
private lemma ordP (j : Fin 4) : addOrderOf (P j)=14 := by
  apply (addOrderOf_eq_iff (by decide : 0<14)).mpr
  refine ⟨(by decide +kernel : ∀ j,14 • P j=0) j,?_⟩
  intro k hk h0
  exact (by decide +kernel : ∀ (j : Fin 4) (i : Fin 14),0 < i.val → i.val • P j≠0) j ⟨k,hk⟩ h0
private lemma ordQ (j : Fin 4) : addOrderOf (Q j)=(![14,2,14,2]:Fin 4→ℕ) j := by
  apply (addOrderOf_eq_iff ((by decide +kernel : ∀ i:Fin 4,0<(![14,2,14,2]:Fin 4→ℕ) i) j)).mpr
  refine ⟨(by decide +kernel : ∀ i:Fin 4,(![14,2,14,2]:Fin 4→ℕ) i • Q i=0) j,?_⟩
  intro k hk h0; obtain h:= (by decide +kernel : ∀ i:Fin 4,(![14,2,14,2]:Fin 4→ℕ) i≤14) j
  exact (by decide +kernel : ∀ (j : Fin 4) (i : Fin 14), i.val<(![14,2,14,2]:Fin 4→ℕ) j →
    0 < i.val → i.val • Q j≠0) j ⟨k,by omega⟩ hk h0
private lemma ker (w : V) : joint w=0 ↔ w=0 := by
  rw [zero]; rcases w with ⟨a,b,c⟩; revert c b a; decide +kernel
end At47
end
end GreenbergQuartic
open GreenbergQuartic
attribute [local instance] GreenbergQuartic.realPair GreenbergQuartic.realFour
  GreenbergQuartic.At31.prime31 GreenbergQuartic.At47.prime47

/-- **A quartic trace-zero point and its conjugates at conductor 195.**
On y²+xy=x³−115x+392 take s²=2 and v²=2+s in the real quartic field of conductor 16.
The automorphism σ(v)=v³−3v sends s to −s. The points P=(0,14s) and
Q=(x,((492+312s)v−x)/2), x=40+36s, satisfy σP=−P and σ²Q=−Q. In particular the trace
of Q to ℚ(s) vanishes.

At 31 the four values v=5,17,26,14 give orders 20 for P and 20,5,20,5 for Q. For P,Q,σQ
the kernel of the four simultaneous reductions on (ℤ/20)³ consists of zero and
(10,10,10), so its image has order 4000. At 47 the values 3,18,44,29 give orders 14 for
P and 14,2,14,2 for Q, and the corresponding map on (ℤ/14)³ is injective, with image of
order 2744. The reduced curves have 40 and 56 points.

Source: Ralph Greenberg, *Introduction to Iwasawa Theory for Elliptic Curves*,
[Chapter 1, example (2), p. 10](https://sites.math.washington.edu/~greenber/Park.ps#page=14). -/
public theorem a_quartic_trace_zero_point_and_its_conjugates_at_conductor_195 :
    Module.finrank ℚ K=4 ∧ ss^2=2 ∧ v^2=2+ss ∧ sigma v=v^3-3*v ∧ sigma ss= -ss ∧
    conjugate P=xy (-P) ∧ (conjugate Q).map (fun z => (sigma z.1,sigma z.2))=xy (-Q) ∧
    count 31=40 ∧
    (∀ j : Fin 4,At31.roots (j+1)=(At31.roots j)^3-3*At31.roots j ∧ addOrderOf (At31.P j)=20 ∧
      addOrderOf (At31.Q j)=(![20,5,20,5]:Fin 4→ℕ) j) ∧
    (∀ w : At31.V,At31.joint w=0 ↔ w=0 ∨ w=(10,10,10)) ∧
    count 47=56 ∧
    (∀ j : Fin 4,At47.roots (j+1)=(At47.roots j)^3-3*At47.roots j ∧ addOrderOf (At47.P j)=14 ∧
      addOrderOf (At47.Q j)=(![14,2,14,2]:Fin 4→ℕ) j) ∧
    (∀ w : At47.V,At47.joint w=0 ↔ w=0) := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,fun j => ⟨(by decide +kernel : ∀
      j:Fin 4,At31.roots (j+1)=(At31.roots j)^3-3*At31.roots j) j,At31.ordP j,At31.ordQ j⟩,
        At31.ker,by decide +kernel,fun j => ⟨(by decide +kernel : ∀ j:Fin 4,At47.roots
        (j+1)=(At47.roots j)^3-3*At47.roots j) j,At47.ordP j,At47.ordQ j⟩,At47.ker⟩
  rw [←Module.finrank_mul_finrank ℚ H K,QuadraticAlgebra.finrank_eq_two,
    QuadraticAlgebra.finrank_eq_two]
end MetaMathlibExt
