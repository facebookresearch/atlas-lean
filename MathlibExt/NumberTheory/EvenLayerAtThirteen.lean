/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MissingSign
open Polynomial Function
private abbrev J := Bool × Bool
private abbrev Leaf := J × Bool
private abbrev Upper := Bool × (Bool → Bool)
private abbrev Moves := Upper × (J → Bool)
private def up (g : Upper) (j : J) : J := (j.1 ^^ g.1,j.2 ^^ g.2 j.1)
private def action (a : Moves) (t : Leaf) : Leaf := (up a.1 t.1,t.2 ^^ a.2 t.1)
private def times (a b : Moves) : Moves :=
  ((b.1.1 ^^ a.1.1,fun j => b.1.2 j ^^ a.1.2 (j ^^ b.1.1)),fun j => b.2 j ^^ a.2 (up b.1 j))
private def idMove : Moves := ((false,fun _ => false),fun _ => false)
private def inverse (a : Moves) : Moves :=
  ((a.1.1,fun j => a.1.2 (j ^^ a.1.1)),fun j => a.2 (j.1 ^^ a.1.1,j.2 ^^ a.1.2 (j.1 ^^ a.1.1)))
private def inside (a : Moves) := (a.2 (false,false) ^^ a.2 (false,true) ^^ a.2 (true,false) ^^
    a.2 (true,true)) == (a.1.2 false ^^ a.1.2 true)
private def cross (a : Moves) := a.1 = idMove.1 ∧ (∀ j : Bool, a.2 (j, false) ≠ a.2 (j, true))
private instance decCross (a : Moves) : Decidable (cross a) := by unfold cross; infer_instance
private def kernel (v : J → Bool) : Moves := (idMove.1,v)
private def crossFlip (i j : Bool) : Moves := kernel fun x => x.2 == (if x.1 then j else i)
private lemma comp (a b : Moves) (x : Leaf) : action (times a b) x=action a (action b x) := by
  rcases x with ⟨⟨p,q⟩,z⟩; simp [action,up,times]
private lemma inj : Injective action := by
  intro a b e
  exact (by decide +kernel : ∀ a b : Moves,(∀ x : Leaf,action a x=action b x) → a=b) a b
    (congrFun e)
private lemma flipNormal (a : Moves) (i j : Bool) :
    times (times a (crossFlip i j)) (inverse a)=crossFlip
      ((if a.1.1 then j else i) ^^ a.1.2 a.1.1) ((if a.1.1 then i else j) ^^ a.1.2 (!a.1.1)) := by
  exact (by decide +kernel : ∀ (a : Moves) (i j : Bool),
    times (times a (crossFlip i j)) (inverse a)=crossFlip
      ((if a.1.1 then j else i) ^^ a.1.2 a.1.1)
      ((if a.1.1 then i else j) ^^ a.1.2 (!a.1.1))) a i j
private lemma span (S : Set Moves) (id : idMove ∈ S) (mul : ∀ a ∈ S, ∀ b ∈ S, times a b ∈ S)
    (inv : ∀ a ∈ S, inverse a ∈ S) (par : ∀ t : Upper, ∃ a ∈ S, a.1 = t) (wit : ∃ a ∈ S, cross a)
      (sub : ∀ a∈S,inside a=true) :
    ∀ g : Moves,inside g=true → g∈S := by
  obtain ⟨w,hw,hc⟩ := wit
  have c0 : ∃ i j,w=crossFlip i j := (by decide +kernel : ∀ w : Moves,cross w → ∃ i j,
    w=crossFlip i j) w hc
  obtain ⟨i,j,rfl⟩ := c0
  have crossAll (x y : Bool) : crossFlip x y∈S := by
    let t : Upper := (false,fun s => if s then j ^^ y else i ^^ x)
    obtain ⟨a,ha,h⟩ := par t; have v := mul _ (mul _ ha _ hw) _ (inv _ ha)
    rw [flipNormal,h] at v; simpa [t,Bool.xor_assoc] using v
  let take (b : Bool) (v : Moves) := if b then v else idMove
  have allK (s : J→Bool) (e : inside (kernel s)=true) : kernel s∈S := by
    have exh : ∃ a b c : Bool,kernel s=times (take a (crossFlip false false)) (times (take b
      (crossFlip false true)) (take c (crossFlip true false))) :=
      (by decide +kernel : ∀ s : J→Bool,inside (kernel s)=true → ∃ a b c : Bool,
        kernel s=times (take a (crossFlip false false)) (times (take b (crossFlip false
          true)) (take c (crossFlip true false)))) s e
    obtain ⟨a,b,c,z⟩ := exh; have inc (b x y : Bool) : take b (crossFlip x y)∈S := by
      cases b
      · exact id
      · exact crossAll x y
    rw [z]; exact mul _ (inc ..) _ (mul _ (inc ..) _ (inc ..))
  intro g h; obtain ⟨a,ha,e⟩ := par g.1
  by_cases aok : inside a=true
  · have t : ∃ v : J→Bool,inside (kernel v)=true ∧ times a (kernel v)=g := by
      refine ⟨fun j => a.2 j ^^ g.2 j,?_,?_⟩
      · unfold inside kernel idMove at *; simp_all; grind
      · exact (by decide +kernel : ∀ a g : Moves,a.1=g.1 → times a (kernel (fun j => a.2 j ^^
        g.2 j))=g) a g e
    obtain ⟨v,hv,rfl⟩ := t; exact mul _ ha _ (allK _ hv)
  · exact (aok (sub _ ha)).elim

/-- The quadratic map x ↦ x² + 3 and its iterated zero-fiber polynomial. -/
public noncomputable def P {R : Type*} [CommRing R] : ℕ → R[X]
  | 0 => X
  | n+1 => (P n)^2+3
private def f {R : Type*} [CommRing R] (x : R) := x^2+3
/-- A fixed algebraic closure of the rational field. -/
public abbrev E := AlgebraicClosure ℚ
/-- The algebraic integers in the chosen closure. -/
public noncomputable abbrev O := integralClosure ℤ E
private noncomputable def sqrtO (a : O) : O := by
  let z := (IsAlgClosed.exists_pow_nat_eq (a:E) (by decide : 0<2)).choose
  have e : z^2=(a:E) := (IsAlgClosed.exists_pow_nat_eq (a:E) (by decide : 0<2)).choose_spec
  exact ⟨z,IsIntegral.of_pow (by decide : 0<2) (e.symm ▸ a.prop)⟩
private lemma sqO (a : O) : sqrtO a^2=a := Subtype.ext (IsAlgClosed.exists_pow_nat_eq (a:E)
    (by decide : 0<2)).choose_spec
private def sgn {K : Type*} [Neg K] (i : Bool) (x : K) := if i then -x else x
private noncomputable def s := sqrtO (-3)
private noncomputable def u (i : Bool) := sqrtO (sgn i s-3)
private noncomputable def r (j : J) := sgn j.2 (u j.1)
private noncomputable def t (j : J) := sqrtO (r j-3)
private noncomputable def l (z : Leaf) := sgn z.2 (t z.1)
/-- The induced automorphism on integral elements. -/
public noncomputable def mapO (σ : E ≃ₐ[ℚ] E) : O →+* O :=
  (σ.toRingHom.comp (integralClosure ℤ E).val.toRingHom).codRestrict _ (fun a => by
    change IsIntegral ℤ (σ (a:E)); exact a.prop.map (σ.toAlgHom.restrictScalars ℤ))
/-- The usual Frobenius lift on algebraic integers at a rational prime. -/
public def FrobeniusLifts := ∀ (p : ℕ) [Fact p.Prime],
  ∃ (red : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure (ZMod p))
    (σ : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)),∀ x,
      red (mapO σ x)=(red x)^p
private lemma sqSign {K : Type*} [CommRing K] (b : Bool) (x : K) : (sgn b x)^2=x^2 := by
  cases b <;> simp [sgn]
private lemma roots1 (x : O) : f x=0 ↔ ∃ b,x=sgn b s := by
  have h := sqO (-3); change s^2= -3 at h
  change x^2+3=0 ↔ _; rw [add_eq_zero_iff_eq_neg,←h,sq_eq_sq_iff_eq_or_eq_neg]
  simp [Bool.exists_bool,sgn]
private lemma roots2 (x : O) : f (f x)=0 ↔ ∃ j : J,x=r j := by
  rw [roots1]; constructor
  · rintro ⟨i,hi⟩; have e : x^2=(u i)^2 := by
      rw [u,sqO]; change x^2+3=_ at hi; linear_combination hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact ⟨(i,false),e⟩
    · exact ⟨(i,true),e⟩
  · rintro ⟨⟨i,b⟩,rfl⟩; exact ⟨i,by change (sgn b (u i))^2+3=_; rw [sqSign,u,sqO]; ring⟩
private lemma roots3 (x : O) : f (f (f x))=0 ↔ ∃ i : Leaf,x=l i := by
  rw [roots2]; constructor
  · rintro ⟨j,h⟩; have e : x^2=(t j)^2 := by rw [t,sqO]; change x^2+3=_ at h; linear_combination h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact ⟨(j,false),e⟩
    · exact ⟨(j,true),e⟩
  · rintro ⟨⟨i,b⟩,rfl⟩; exact ⟨i,by change (sgn b (t i))^2+3=_; rw [sqSign,t,sqO]; ring⟩
private lemma pointsDistinct : Injective r ∧ Injective l := by
  have ns : s≠0 := by intro h; have e : s^2= -3 := sqO _; rw [h] at e; norm_num at e
  have sn {x : O} (nx : x≠0) : Injective (fun b => sgn b x) := by
    have ne : x≠ -x := by
      intro h; apply nx
      apply (mul_eq_zero.mp (show (2:O)*x=0 by linear_combination h)).resolve_left; norm_num
    intro a b e; cases a <;> cases b <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim
  have sIn := sn ns
  have u0 (a : Bool) : u a≠0 := by
    intro e; have h : (u a)^2=sgn a s-3 := sqO _; rw [e,zero_pow (by decide : 2≠0)] at h
    have eq := sub_eq_zero.mp h.symm; have z := sqSign a s; rw [eq,show s^2= -3 from sqO _] at z
    norm_num at z
  have parent (j : J) : f (r j)=sgn j.1 s := by simp [f,r,sqSign,u,sqO]
  have ri : Injective r := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq; have e := congrArg f eq; rw [parent,parent] at e; obtain rfl := sIn e
    obtain rfl := sn (u0 _) eq; rfl
  refine ⟨ri,?_⟩; have t0 (j : J) : t j≠0 := by
    intro e; have h : (t j)^2=r j-3 := sqO _; rw [e,zero_pow (by decide : 2≠0)] at h
    have eq := sub_eq_zero.mp h.symm; have v := (roots2 _).mpr ⟨j,eq.symm⟩; norm_num [f] at v
  rintro ⟨i,b⟩ ⟨j,c⟩ eq; have h := congrArg f eq; change f (sgn b (t i))=f (sgn c (t j)) at h
  simp only [f,sqSign,t,sqO,sub_add_cancel] at h; obtain rfl := ri h; obtain rfl := sn (t0 _) eq
  rfl
private noncomputable def upper (σ : E ≃ₐ[ℚ] E) : Upper := by
  classical
  let g := mapO σ; let b := decide (g s≠s)
  exact (b,fun j => decide (g (u j)≠u (j ^^ b)))
private noncomputable def code (σ : E ≃ₐ[ℚ] E) : Moves := by
  classical
  exact (upper σ,fun j => decide (mapO σ (t j)≠t (up (upper σ) j)))
private lemma oneSign {K F : Type*} [CommRing K] [CommRing F] [IsDomain F] [DecidableEq F]
    (g : K →+* F) (x : K) (y : F) (h : (g x) ^ 2 = y ^ 2) (b : Bool) :
    g (sgn b x)=sgn (b ^^ decide (g x≠y)) y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · cases b <;> simp [sgn,e]
  · by_cases eq : g x=y
    · cases b <;> simp [sgn,eq]
    · cases b <;> simp [sgn,e,show -y≠y from fun h => eq (e.trans h)]
private lemma repUpper (σ : E ≃ₐ[ℚ] E) (j : J) : mapO σ (r j)=r (up (upper σ) j) := by
  classical
  let g := mapO σ; let b := decide (g s≠s)
  have ss : s^2= -3 := sqO _; have e : (g s)^2=s^2 := by rw [←map_pow,ss,map_neg,map_ofNat]
  have us (k : Bool) : (g (u k))^2=(u (k ^^ b))^2 := by
    simp only [u,←map_pow,sqO,map_sub,map_ofNat]; rw [oneSign g s s e k]
  exact oneSign g (u j.1) (u (j.1 ^^ b)) (us _) j.2
private lemma repLeaf (σ : E ≃ₐ[ℚ] E) (j : Leaf) : mapO σ (l j)=l (action (code σ) j) := by
  classical
  apply oneSign (mapO σ) (t j.1) (t (up (upper σ) j.1)) _ j.2
  rw [←map_pow,t,t,sqO,sqO,map_sub,map_ofNat,repUpper]

private noncomputable def image : Set Moves := Set.range code
private lemma imgId : idMove∈image := by
  refine ⟨1,inj (funext fun x => pointsDistinct.2 ?_)⟩
  rw [←repLeaf]; change l x=l (action idMove x); congr 1; rcases x with ⟨⟨b,c⟩,d⟩
  simp [action,idMove,up]
private lemma codeMul (g h : E ≃ₐ[ℚ] E) : code (g*h)=times (code g) (code h) := by
  apply inj; funext z; apply pointsDistinct.2; rw [←repLeaf,comp,←repLeaf,←repLeaf]; rfl
private lemma codeInv (g : E ≃ₐ[ℚ] E) : code g⁻¹=inverse (code g) := by
  have e : code (1:E ≃ₐ[ℚ] E)=idMove := inj (funext fun x => pointsDistinct.2
    (by rw [←repLeaf]; change l x=l (action idMove x); congr 1; rcases x with ⟨⟨b,c⟩,
      d⟩; simp [action,idMove,up]))
  exact (by decide +kernel : ∀ a b : Moves,times a b=idMove → b=inverse a) _ _
    (by rw [←codeMul,mul_inv_cancel,e])
private lemma imgMul (a : Moves) (ha : a ∈ image) (b : Moves)
    (hb : b ∈ image) : times a b ∈ image := by
  obtain ⟨σ,rfl⟩ := ha; obtain ⟨τ,rfl⟩ := hb; exact ⟨σ*τ,codeMul σ τ⟩
private lemma imgInv (a : Moves) (ha : a ∈ image) : inverse a ∈ image := by
  obtain ⟨g,rfl⟩ := ha; exact ⟨g⁻¹,codeInv g⟩
private lemma signsProduct (σ : E ≃ₐ[ℚ] E) : inside (code σ)=true := by
  classical
  let a := u false; let b := u true; let Q := t (false,false)*t (false,true)*t (true,false)*t
    (true,true)
  have ss : s^2= -3 := sqO _; have aa : a^2=s-3 := sqO _; have bb : b^2= -s-3 := sqO _
  have aabb : (a*b)^2=12 := by rw [mul_pow,aa,bb]; linear_combination -ss
  have p : Q^2=147 := by
    dsimp only [Q]; simp only [mul_pow,t,sqO]; change (a-3)*(-a-3)*(b-3)*(-b-3)=147
    linear_combination (b^2-9)*aa+(s-12)*bb-ss
  have eq : (2*Q)^2=(7*(a*b))^2 := by rw [mul_pow,mul_pow (7:O),p,aabb]; norm_num
  obtain ⟨v,rel⟩ : ∃ v : Bool,2*Q=sgn v (7*(a*b)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let c := code σ
  have ract (j : J) : mapO σ (u j.1)=sgn (c.1.2 j.1) (u (j.1 ^^ c.1.1)) := by
    have e := repUpper σ (j.1,false); change _=sgn ((upper σ).2 j.1) (u (j.1 ^^ (upper σ).1))
    simpa [r,up,sgn] using e
  have tact (j : J) : mapO σ (t j)=sgn (c.2 j) (t (up c.1 j)) := by
    have e := repLeaf σ (j,false); simpa [l,action,sgn,c] using e
  have signProd (s t : Bool) (x y : O) : sgn s x*sgn t y=sgn (s ^^ t) (x*y) := by
    cases s <;> cases t <;> simp [sgn]
  have gQ : mapO σ Q=sgn (c.2 (false,false) ^^ c.2 (false,true) ^^ c.2 (true,false) ^^ c.2
    (true,true)) Q := by
    dsimp only [Q]; rw [map_mul,map_mul,map_mul,tact,tact,tact,tact,signProd,signProd,signProd]
    congr 1; generalize c.1=g; rcases g with ⟨x,h⟩
    cases x <;> cases e : h false <;> cases l : h true <;> simp only [up,Bool.xor_false,
      Bool.xor_true,e,l,Bool.not_true,Bool.not_false] <;> ring
  have gAB : mapO σ (a*b)=sgn (c.1.2 false ^^ c.1.2 true) (a*b) := by
    rw [map_mul,ract (false,false),ract (true,false),signProd]; congr 1
    cases e : c.1.1 <;> simp [a,b,mul_comm]
  have key := congrArg (mapO σ) rel
  by_contra bad; change inside c≠true at bad
  unfold inside at bad; rw [map_mul,map_ofNat,gQ] at key
  generalize (c.2 (false,false) ^^ c.2 (false,true) ^^ c.2 (true,false) ^^ c.2 (true,
    true))=i at bad key
  generalize (c.1.2 false ^^ c.1.2 true)=j at bad gAB
  have nz : a*b≠0 := by intro z; rw [z,zero_pow (by decide : 2≠0)] at aabb; norm_num at aabb
  cases v <;> cases i <;> cases j <;> try exact bad rfl
  all_goals simp only [sgn,Bool.false_eq_true,ite_false,ite_true,map_neg,map_mul,
    map_ofNat,gAB] at rel key
  all_goals
    apply nz; apply (mul_eq_zero.mp (show (14:O)*(a*b)=0 by
      first
      | linear_combination rel-key
      | linear_combination key-rel
      | linear_combination rel+key
      | linear_combination -rel-key)).resolve_left
    norm_num

private local instance p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance p13 : Fact (Nat.Prime 13) := ⟨by decide⟩
private lemma mapSign {K H : Type*} [CommRing K] [CommRing H] (g : K →+* H) (b : Bool)
    (x : K) : g (sgn b x)=sgn b (g x) := by cases b <;> simp [sgn]
private lemma flipFlag {K : Type*} [Field K] (x : K) (nx : x ≠ 0) (b : Bool) (k : K)
    (h : x * k = sgn b x) : k = sgn b 1 := by
  cases b <;> apply mul_left_cancel₀ nx <;> simpa [sgn] using h
private lemma transferS {p : ℕ} [Fact p.Prime] {red : O →+* AlgebraicClosure (ZMod p)} {σ : E
    ≃ₐ[ℚ] E}
    (frob : ∀ x, red (mapO σ x) = (red x) ^ p) : red s ^ p = sgn (code σ).1.1 (red s) := by
  classical
  have eq : (mapO σ s)^2=s^2 := by rw [←map_pow,show s^2= -3 from sqO _,map_neg,map_ofNat]
  have e : mapO σ s=sgn (code σ).1.1 s := by
    change _=sgn (decide (mapO σ s≠s)) s
    simpa only [sgn,Bool.false_eq_true,ite_false,Bool.false_xor] using oneSign (mapO σ) s s eq false
  rw [←frob,e,mapSign]
private lemma transferR {p : ℕ} [Fact p.Prime] {red : O →+* AlgebraicClosure (ZMod p)} {σ : E
    ≃ₐ[ℚ] E}
    (frob : ∀ x, red (mapO σ x) = (red x) ^ p) (j : J) : red (r j) ^ p = red (r (up
      (code σ).1 j)) := by
      rw [←frob,repUpper]; rfl
private lemma transferT {p : ℕ} [Fact p.Prime] {red : O →+* AlgebraicClosure (ZMod p)} {σ : E
    ≃ₐ[ℚ] E}
    (frob : ∀ x, red (mapO σ x) = (red x) ^ p) (j : J) : red (t j) ^ p = sgn ((code σ).2 j) (red (t
      (up (code σ).1 j))) := by
  have v := repLeaf σ (j,false)
  change mapO σ (t j)=sgn (false ^^ (code σ).2 j) (t (up (code σ).1 j)) at v
  have e : mapO σ (t j)=sgn ((code σ).2 j) (t (up (code σ).1 j)) := by
    simpa only [Bool.false_xor] using v
  rw [←frob,e,mapSign]
private lemma finiteLift {p : ℕ} [Fact p.Prime] (x : AlgebraicClosure (ZMod p)) (c d : ZMod p)
    (e : x ^ 2 = algebraMap (ZMod p) _ c)
      (v : d ^ 2 = c) : ∃ j : ZMod p, algebraMap _ _ j = x ∧ j ^ 2 = c := by
  let a := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)); have z : x^2=(a d)^2 := by
    rw [←map_pow,v]; exact e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp z with h|h
  · exact ⟨d,h.symm,v⟩
  · exact ⟨-d,by rw [map_neg,h],by simpa using v⟩
private lemma seven (fr : FrobeniusLifts) : ∃ g∈image,g.1.1=false ∧ g.1.2 false≠g.1.2 true := by
  obtain ⟨red,σ,h⟩ := fr 7; let g := code σ
  let C := algebraMap (ZMod 7) (AlgebraicClosure (ZMod 7))
  obtain ⟨s0,es,hs⟩ := finiteLift (red s) (-3) 2 (by
    rw [←map_pow,s,sqO,map_neg,map_ofNat]; simp [map_ofNat]) (by decide)
  have rs := transferS h; rw [←es,←map_pow,ZMod.pow_card] at rs
  have b0 : g.1.1=false := by
    cases e : g.1.1
    · rfl
    · change _=sgn g.1.1 _ at rs; rw [e] at rs
      have z : s0= -s0 := C.injective ((map_neg C s0) ▸ rs)
      exact ((by decide +kernel : ∀ v : ZMod 7,v^2= -3 → v≠ -v) s0 hs z).elim
  have val (b : Bool) : (sgn b s0-3)^3=sgn (g.1.2 b) (1:ZMod 7) := by
    let x := red (u b); have sq : x^2=C (sgn b s0-3) := by
      change (red (u b))^2=_
      rw [←map_pow,u,sqO,map_sub,mapSign,←es,map_sub,mapSign,map_ofNat,map_ofNat]
    have nx : x≠0 := by
      intro z; have d : sgn b s0-3=0 := C.injective (by
        rw [←sq,z,map_zero,zero_pow (by decide : 2≠0)])
      exact ((by decide +kernel : ∀ v : ZMod 7,v^2= -3 → ∀ b : Bool,
          sgn b v-3≠0) _ hs _ d)
    have e := transferR h (b,false); change x^7=red (sgn (false ^^ g.1.2 b) (u (b ^^ g.1.1))) at e
    rw [b0,Bool.xor_false,Bool.false_xor,mapSign] at e
    have v := flipFlag x nx (g.1.2 b) (C ((sgn b s0-3)^3)) (by
      rw [map_pow,←sq,←pow_mul,←pow_succ']; exact e)
    apply C.injective; rw [v,mapSign,map_one]
  refine ⟨g,⟨σ,rfl⟩,b0,?_⟩
  exact (by decide +kernel : ∀ (s : ZMod 7) (b : Bool→Bool),s^2= -3 → (∀ i,(sgn i s-3)^3=sgn
    (b i) 1) → b false≠b true) _ _ hs val
private lemma thirteen (fr : FrobeniusLifts) : ∃ g∈image,cross g := by
  obtain ⟨red,σ,h⟩ := fr 13; let g := code σ
  let C := algebraMap (ZMod 13) (AlgebraicClosure (ZMod 13))
  obtain ⟨s0,es,hs⟩ := finiteLift (red s) (-3) 6 (by
    rw [←map_pow,s,sqO,map_neg,map_ofNat]; simp [map_ofNat]) (by decide)
  have sq (b : Bool) : red (u b)^2=C (sgn b s0-3) := by
    rw [←map_pow,u,sqO,map_sub,mapSign,←es,map_sub,mapSign,map_ofNat,map_ofNat]
  have roots (b : Bool) : ∃ v : ZMod 13,C v=red (u b) ∧ v^2=sgn b s0-3 := by
    obtain ⟨v,hv⟩ := (by decide +kernel : ∀ s : ZMod 13,s^2= -3 → ∀ b : Bool,∃ v : ZMod 13,
      v^2=sgn b s-3) _ hs b
    exact finiteLift _ _ v (sq b) hv
  choose v ev hv using roots
  let R (j : J) := sgn j.2 (v j.1)
  have rr (j : J) : C (R j)=red (r j) := by unfold R r; rw [mapSign,mapSign,ev]
  have I : Injective R := by
    intro i j
    exact (by decide +kernel : ∀ (s : ZMod 13) (v : Bool→ZMod 13),s^2= -3 → (∀ b,
      v b^2=sgn b s-3) → ∀ i j : J,sgn i.2 (v i.1)=sgn j.2 (v j.1) → i=j) _ _ hs hv _ _
  have p (j : J) : up g.1 j=j := by
    apply I; apply C.injective; have e := transferR h j; rw [←rr,←rr,←map_pow,ZMod.pow_card] at e
    exact e.symm
  have eq : g.1=idMove.1 := (by decide +kernel : ∀ t : Upper,(∀ j : J,up t j=j) → t=idMove.1) _ p
  have flip (j : J) : (R j-3)^6=sgn (g.2 j) (1:ZMod 13) := by
    let x := red (t j); have v2 : x^2=C (R j-3) := by
      change (red (t j))^2=_; rw [←map_pow,t,sqO,map_sub,←rr,map_sub,map_ofNat,map_ofNat]
    have nx : x≠0 := by
      intro z; have bad : R j-3=0 := C.injective (by
        rw [←v2,z,map_zero,zero_pow (by decide : 2≠0)])
      exact (by decide +kernel : ∀ (s : ZMod 13) (v : Bool→ZMod 13),
          s^2= -3 → (∀ b,v b^2=sgn b s-3) → ∀ j : J,sgn j.2 (v j.1)-3≠0) _ _ hs hv j bad
    have e := transferT h j; change x^13=sgn (g.2 j) (red (t (up g.1 j))) at e; rw [p] at e
    have r0 := flipFlag x nx (g.2 j) (C ((R j-3)^6)) (by
      rw [map_pow,←v2,←pow_mul,←pow_succ']; exact e)
    apply C.injective; rw [r0,mapSign,map_one]
  exact ⟨g,⟨σ,rfl⟩,eq,(by decide +kernel : ∀ (s : ZMod 13) (v : Bool→ZMod 13) (b : J→Bool),
    s^2= -3 → (∀ i,v i^2=sgn i s-3) → (∀ j,(sgn j.2 (v j.1)-3)^6=sgn (b j) 1) → ∀ i,b (i,
      false)≠b (i,true)) _ _ _ hs hv flip⟩

private noncomputable def T {R : Type*} [CommRing R] (c : R) : ℕ → R[X]
  | 0 => X
  | n+1 => (T c n)^2+C c
private lemma degMon {R : Type*} [CommRing R] [IsDomain R] (c : R) (n : ℕ) :
    (T c n).Monic ∧ (T c n).natDegree=2^n := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have d : 0<((T c n)^2).natDegree := by rw [natDegree_pow,ih.2]; positivity
    rw [T]; exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree <| by simpa using d),by
      rw [natDegree_add_C,natDegree_pow,ih.2,pow_succ,Nat.mul_comm]⟩
private lemma eisen {c : ℤ} (hc : Prime c) (k : Fin 3)
    (low : ∀ i : Fin (2^(k.val+1)),c ∣ (T c (k.val+1)).coeff i)
    (val : ¬c^2 ∣ (T c (k.val+1)).coeff 0) : Irreducible (T (c:ℚ) (k.val+1)) := by
  let F := T c (k.val+1); have mon : F.Monic := (degMon ..).1
  have dg : F.natDegree=2^(k.val+1) := (degMon ..).2
  have eis : F.IsEisensteinAt (Ideal.span {c}) := by
    refine ⟨?_,fun {n} hn => Ideal.mem_span_singleton.mpr (low ⟨n,dg ▸ hn⟩),?_⟩
    · rw [mon.leadingCoeff,Ideal.mem_span_singleton]; exact hc.not_dvd_one
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]; exact val
  have ir := eis.irreducible ((Ideal.span_singleton_prime hc.ne_zero).mpr hc)
    mon.isPrimitive (dg ▸ by positivity)
  have shift (n : ℕ) : (T c n).map (Int.castRingHom ℚ)=T (c:ℚ) n := by
    induction n with
    | zero => simp [T]
    | succ n ih => simp [T,ih]
  rw [←shift]; exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp ir
private lemma irrThree (k : Fin 3) : Irreducible (T (3:ℚ) (k.val+1)) := by
  change Irreducible (T ((3:ℤ):ℚ) (k.val+1)); apply eisen (c:=3) (by norm_num) k
  · have modp (n : ℕ) : (T (3:ℤ) n).map (Int.castRingHom (ZMod 3))=X^(2^n) := by
      induction n with
      | zero => simp [T]
      | succ n ih =>
        rw [T,Polynomial.map_add,Polynomial.map_pow,ih,map_C,pow_succ (2:ℕ) n, pow_mul]
        simp [show (3:ZMod 3)=0 by decide]
    intro i; apply (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mp
    have e := congrArg (fun q : (ZMod 3)[X] => q.coeff i) (modp (k.val+1))
    simpa [coeff_map,coeff_X_pow,i.isLt.ne] using e
  · fin_cases k <;> norm_num [T,coeff_zero_eq_eval_zero]


private def op (a b : Upper) : Upper := (b.1 ^^ a.1,fun j => b.2 j ^^ a.2 (j ^^ b.1))
private def rev (a : Upper) : Upper := (a.1,fun j => a.2 (j ^^ a.1))
private def pick (b : Bool) (g : Upper) := if b then g else idMove.1
private def choices (w z v : Upper) := (Finset.univ : Finset (Bool × Bool × Bool)).filter fun x =>
  op (pick x.1 w) (op (pick x.2.1 (op (op z w) (rev z))) (pick x.2.2 z))=v
private lemma certificate : ∀ w z v : Upper,w.1=false → w.2 false≠w.2 true → z.1=true →
    (choices w z v).Nonempty := by decide +kernel
private lemma closedUpper (S : Set Moves) (id : idMove ∈ S) (mul : ∀ a ∈ S, ∀ b ∈ S, times a b ∈ S)
    (inv : ∀ a ∈ S, inverse a ∈ S) (w z : Moves) (hw : w ∈ S) (hz : z ∈ S)
    (sw : w.1.1 = false) (flip : w.1.2 false ≠ w.1.2 true) (sz : z.1.1 = true) :
    ∀ v : Upper,∃ a∈S,a.1=v := by
  let h := times (times z w) (inverse z); have hh : h∈S := mul _ (mul _ hz _ hw) _ (inv _ hz)
  let t (b : Bool) (a : Moves) := if b then a else idMove
  have inc (b : Bool) (a : Moves) (ha : a∈S) : t b a∈S := by
    cases b
    · exact id
    · exact ha
  intro v
  obtain ⟨⟨i,j,k⟩,mem⟩ := certificate w.1 z.1 v sw flip sz
  have e := (Finset.mem_filter.mp mem).2
  refine ⟨_,mul _ (inc i _ hw) _ (mul _ (inc j _ hh) _ (inc k _ hz)),?_⟩
  cases i <;> cases j <;> cases k <;> exact e
private lemma evalP {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    ((P n:ℚ[X]).aeval x)=f^[n] x := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P,map_add,map_pow,map_ofNat,ih,iterate_succ_apply']; rfl
private lemma idP {R : Type*} [CommRing R] (n : ℕ) : (P n:R[X])=T (3:R) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [P,T,ih,map_ofNat]
private lemma degP (n : ℕ) : (P n:ℚ[X]).natDegree=2^n := by rw [idP]; exact (degMon ..).2
private lemma irrP (k : Fin 3) : Irreducible (P (k.val+1):ℚ[X]) := by rw [idP]; exact irrThree k
public local instance splittingClosure (n : ℕ) : Fact (((P n:ℚ[X]).map
    (algebraMap ℚ E)).Splits) := ⟨IsAlgClosed.splits _⟩
private noncomputable def bijRoots {X : Type*} [Fintype X] (k : Fin 3) (pt : X → O)
    (ir : Injective pt)
    (n : Fintype.card X = 2 ^ (k.val + 1)) (all : ∀ x, f^[k.val + 1] (pt x) = 0) : X ≃ (P
      (k.val+1):ℚ[X]).rootSet E := by
  let u (i : X) : (P (k.val+1):ℚ[X]).rootSet E := ⟨pt i,mem_rootSet.mpr ⟨(irrP k).ne_zero,by
    rw [evalP]; have co (j : ℕ) (z : O) : f^[j] (z:E)=(f^[j] z:O) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih]; rfl
    rw [co,all]; rfl⟩⟩
  exact Equiv.ofBijective u ((Nat.bijective_iff_injective_and_card _).mpr ⟨fun x y e => ir
    (Subtype.ext (show (pt x:E)=(pt y:E) from congrArg (fun z : (P (k.val+1):ℚ[X]).rootSet
      E => (z:E)) e)),by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree
      (irrP k).separable (IsAlgClosed.splits _),degP,n]⟩)
private noncomputable def φ₂ : J ≃ (P 2:ℚ[X]).rootSet E := bijRoots 1 r pointsDistinct.1
    (by decide) (fun j => (roots2 _).mpr ⟨j,rfl⟩)
private noncomputable def φ₃ : Leaf ≃ (P 3:ℚ[X]).rootSet E := bijRoots 2 l pointsDistinct.2
    (by decide) (fun j => (roots3 _).mpr ⟨j,rfl⟩)
private lemma upperOnto (fr : FrobeniusLifts) : ∀ v : Upper,∃ g∈image,g.1=v := by
  obtain ⟨w,hw,h1,h2⟩ := seven fr; let Q : ℚ[X] := P 2
  let act : MulAction.IsPretransitive (P 2:ℚ[X]).Gal ((P 2:ℚ[X]).rootSet E) :=
    Gal.galAction_isPretransitive (E:=E) (p:=P 2) (irrP 1)
  obtain ⟨τ,e⟩ := MulAction.exists_smul_eq (M:=(P 2:ℚ[X]).Gal) (φ₂ (false,false)) (φ₂ (true,false))
  obtain ⟨σ,rfl⟩ := Gal.restrict_surjective Q E τ
  have u := congrArg Subtype.val e; rw [Gal.restrict_smul] at u
  have j := pointsDistinct.1 ((repUpper σ (false,false)).symm.trans (Subtype.ext u))
  have swap : (code σ).1.1=true := by
    have q := congrArg Prod.fst j; change (upper σ).1=true; simpa [up] using q
  exact closedUpper image imgId imgMul imgInv w (code σ) hw ⟨σ,rfl⟩ h1 h2 swap
private lemma exactImg (fr : FrobeniusLifts) (g : Moves) : g∈image ↔ inside g=true := by
  have sub (v : Moves) (h : v∈image) : inside v=true := by obtain ⟨z,rfl⟩ := h; exact signsProduct z
  exact ⟨sub g,span image imgId imgMul imgInv (upperOnto fr) (thirteen fr) sub g⟩
private noncomputable def lift (n : ℕ) (g : (P n : ℚ[X]).Gal) : E ≃ₐ[ℚ] E :=
    ((Gal.restrict_surjective (P n) E) g).choose
private lemma liftEq (n : ℕ) (g : (P n : ℚ[X]).Gal) : Gal.restrict (P n) E (lift n g) = g :=
    ((Gal.restrict_surjective (P n) E) g).choose_spec
private lemma liftRep3 (g : (P 3 : ℚ[X]).Gal) (j : Leaf) : g • φ₃ j = φ₃ (action (code
    (lift 3 g)) j) := by
  apply Subtype.ext; conv_lhs => rw [←liftEq 3 g,Gal.restrict_smul]
  exact congrArg Subtype.val (repLeaf _ _)
private lemma liftRep2 (g : (P 2 : ℚ[X]).Gal) (j : J) : g • φ₂ j = φ₂ (up (upper
    (lift 2 g)) j) := by
  apply Subtype.ext; conv_lhs => rw [←liftEq 2 g,Gal.restrict_smul]
  exact congrArg Subtype.val (repUpper _ _)
private lemma coRestr (n : ℕ) (g : E ≃ₐ[ℚ] E) (x : (P n : ℚ[X]).rootSet E) :
    lift n (Gal.restrict (P n) E g) x.val=g x.val := by
  rw [←Gal.restrict_smul (lift n (Gal.restrict (P n) E g)) x,liftEq,Gal.restrict_smul]
private noncomputable def gal3 (fr : FrobeniusLifts) : (P 3:ℚ[X]).Gal ≃ {a : Moves // inside
    a=true} := by
  let M (g : (P 3:ℚ[X]).Gal) : {a : Moves // inside a=true} := ⟨code (lift 3 g),signsProduct _⟩
  apply Equiv.ofBijective M; constructor
  · intro g h eq; apply Gal.galActionHom_injective (P 3) E; apply Equiv.ext; intro x
    obtain ⟨j,rfl⟩ := φ₃.surjective x; change g • φ₃ j=h • φ₃ j
    rw [liftRep3,liftRep3,show code (lift 3 g)=code (lift 3 h) from congrArg Subtype.val eq]
  · intro a; obtain ⟨σ,e⟩ := (exactImg fr _).mpr a.prop
    refine ⟨Gal.restrict (P 3) E σ,Subtype.ext (?_ : code _=_)⟩
    rw [←e]; apply inj; funext j; apply pointsDistinct.2; apply Subtype.ext
    exact (congrArg Subtype.val (repLeaf _ j)).symm.trans ((coRestr 3 σ (φ₃ j)).trans
      (congrArg Subtype.val (repLeaf _ j)))
private noncomputable def gal2 (fr : FrobeniusLifts) : (P 2:ℚ[X]).Gal ≃ Upper := by
  apply Equiv.ofBijective (fun g => upper (lift 2 g)); constructor
  · intro g h eq; apply Gal.galActionHom_injective (P 2) E; apply Equiv.ext; intro x
    obtain ⟨j,rfl⟩ := φ₂.surjective x; change g • φ₂ j=h • φ₂ j; rw [liftRep2,liftRep2]
    exact congrArg (fun a => φ₂ (up a j)) eq
  · intro a; obtain ⟨_,⟨σ,rfl⟩,e⟩ := upperOnto fr a; refine ⟨Gal.restrict (P 2) E σ,?_⟩
    rw [←e]; apply (by decide +kernel : ∀ a b : Upper,(∀ j : J,up a j=up b j) → a=b) _ _
    intro j; apply pointsDistinct.1; apply Subtype.ext
    exact (congrArg Subtype.val (repUpper _ j)).symm.trans ((coRestr 2 σ (φ₂ j)).trans
      (congrArg Subtype.val (repUpper _ j)))

/-- The splitting field at level n inside the chosen algebraic closure. -/
public noncomputable def level (n : ℕ) := IntermediateField.adjoin ℚ ((P n:ℚ[X]).rootSet E)
private local instance splLevel (n : ℕ) : IsSplittingField ℚ (level n) (P n:ℚ[X]) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
private lemma sizeField (n : ℕ) (sep : (P n : ℚ[X]).Separable) : Module.finrank ℚ
    (level n)=Nat.card (P n:ℚ[X]).Gal :=
  (IsSplittingField.algEquiv (level n) (P n:ℚ[X])).toLinearEquiv.finrank_eq.trans
    (Gal.card_of_separable sep).symm
private lemma extend23 : level 2≤level 3 := by
  apply IntermediateField.adjoin_le_iff.mpr; intro x hx
  obtain ⟨j,e⟩ := φ₂.surjective ⟨x,hx⟩; have h : (r j:E)=x := congrArg Subtype.val e
  have a : (t j:E)∈level 3 := IntermediateField.subset_adjoin _ _ (φ₃ (j,false)).prop
  have e0 : f (t j)=r j := by simp [f,t,sqO]
  have e : (t j:E)^2+3=x := (congrArg Subtype.val e0).trans h
  exact e ▸ (level 3).add_mem (pow_mem a (2:ℕ)) (by exact_mod_cast (level 3).natCast_mem 3)
private lemma firstDegree : Module.finrank ℚ (level 1)=2 := by
  classical
  let Q := (P 1:ℚ[X])
  have dg : Q.natDegree=2 := degP 1; have ir : Irreducible Q := irrP 0
  have dv := Gal.prime_degree_dvd_card (p:=Q) ir (dg.symm ▸ (by decide : Nat.Prime 2))
  rw [dg] at dv
  have sz := card_rootSet_eq_natDegree ir.separable (IsAlgClosed.splits (Q.map (algebraMap ℚ E)))
  rw [dg] at sz
  have cap := Nat.card_le_card_of_injective _ (Gal.galActionHom_injective Q E)
  rw [Nat.card_eq_fintype_card (α:=Equiv.Perm (Q.rootSet E)),Fintype.card_perm,sz] at cap
  change Nat.card Q.Gal≤2 at cap
  have pos : 0<Nat.card Q.Gal := Nat.card_pos; rw [sizeField 1 ir.separable]
  change Nat.card Q.Gal=2; omega
private def count (a : Moves) : ℕ := (Finset.univ.filter (fun j : Leaf => action a j=j)).card
/-- The fixed-root counts at the third level, indexed by zero through eight. -/
@[expose] public def coeff (j : Fin 9) := (![45,0,8,0,10,0,0,0,1] : Fin 9 → ℕ) j
private lemma hist (j : Fin 9) : (Finset.univ.filter (fun a : {v : Moves // inside v=true} =>
    count a=j.val)).card=coeff j :=
  (by decide +kernel : ∀ j : Fin 9,(Finset.univ.filter (fun a : {v : Moves // inside
    v=true} => count a=j.val)).card=coeff j) j
private lemma countGal (fr : FrobeniusLifts) (j : Fin 9) :
    Nat.card {g : (P 3:ℚ[X]).Gal // Nat.card {x : (P 3:ℚ[X]).rootSet E // g •
      x=x}=j.val}=coeff j := by
  classical
  have c (g : (P 3:ℚ[X]).Gal) : Nat.card {x : (P 3:ℚ[X]).rootSet E // g • x=x}=count
    (gal3 fr g) := by
    let e : {i : Leaf // action (code (lift 3 g)) i=i} ≃ {x : (P 3:ℚ[X]).rootSet E // g •
      x=x} := Equiv.subtypeEquiv φ₃ (fun i => by rw [liftRep3,φ₃.injective.eq_iff])
    rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]; rfl
  let e := Equiv.subtypeEquiv (gal3 fr) (p:=fun g => Nat.card {x : (P 3:ℚ[X]).rootSet E // g
    • x=x}=j.val) (q:=fun a : {v : Moves // inside v=true} => count a.val=j.val)
      (fun g => by rw [c])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]; exact hist j
/-- The action on the eight leaves is exactly the group obeying the single sign relation. -/
public def ThirdAction := ∃ (e : (P 3:ℚ[X]).Gal ≃ {v : Moves // inside v=true})
    (q : Leaf ≃ (P 3:ℚ[X]).rootSet E),∀ g j,g • q j=q (action (e g) j)
private lemma thirdAction (fr : FrobeniusLifts) : ThirdAction := ⟨gal3 fr,φ₃,liftRep3⟩
private lemma ranks (fr : FrobeniusLifts) : Module.finrank ℚ (level 2)=8 ∧ Module.finrank ℚ
    (level 3)=64 := by
  rw [sizeField 2 (irrP 1).separable,sizeField 3 (irrP 2).separable,Nat.card_congr (gal2 fr),
    Nat.card_congr (gal3 fr),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide +kernel
private lemma relative (fr : FrobeniusLifts) :
    letI := (IntermediateField.inclusion extend23).toRingHom.toAlgebra
    Module.finrank (level 2) (level 3)=8 := by
  let inc := IntermediateField.inclusion extend23; let _ := inc.toRingHom.toAlgebra
  let tower : IsScalarTower ℚ (level 2) (level 3) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e := Module.finrank_mul_finrank ℚ (level 2) (level 3); rw [(ranks fr).1,(ranks fr).2] at e
  omega
end MissingSign
open MissingSign Polynomial
attribute [local instance] splittingClosure

/-- **The missing sign at the third preimage level of the map x²+3.**
Let f(X)=X²+3. Its next two iterates X⁴+6X²+12 and X⁸+12X⁶+60X⁴+144X²+147 are,
like f, Eisenstein at 3. For s²=−3, let α²=−3+s and β²=−3−s. The quartic roots
are α,−α,β,−β and (αβ)²=12. Above each quartic root r the third level adjoins ±√(r−3).
The four radicands have product 147; the product of the four chosen square roots is
±7αβ/2. Hence the product of the four new signs equals the sign on αβ.
Assume the usual Frobenius lift: at a prime p there is a reduction of algebraic integers
to an algebraic closure of 𝔽p and an absolute Galois element inducing the p-th power map.
At 7 the two square roots of −3 are ±2 and just one pair of their children is exchanged.
Transitivity then gives the full quartic group of order eight. Over 𝔽₁₃ the four parents
are 2,4,9,11, and their radicands are 12,1,6,8 respectively. Only the last two are
nonsquares. The two exchanged pairs lie on opposite branches. Their conjugates generate
all even child exchanges, so the sign relation is the only one. The three splitting-field
degrees over ℚ are 2,8,64; the last degree over the second field is 8, not 16.
The third group has 45+8T²+10T⁴+T⁸ as its fixed-root counting polynomial; in particular
no element fixes six leaves. These counts concern the finite group, not a density of primes.

Source: Rafe Jones, *Galois representations from pre-image trees: an arboreal survey*,
[§2.1, p. 6](https://arxiv.org/pdf/1402.6018#page=6), gives the index two, and
[§2.2, pp. 8–9](https://arxiv.org/pdf/1402.6018#page=9) explains the radical relations.
Here the finite reductions establish the index without assuming it. -/
public theorem the_missing_sign_at_the_third_preimage_level_of_the_map_x_squared_plus_three :
    (∀ k : Fin 3,Irreducible (P (k.val+1):ℚ[X])) ∧ Module.finrank ℚ (level 1)=2 ∧
    (FrobeniusLifts → Module.finrank ℚ (level 2)=8 ∧ Module.finrank ℚ (level 3)=64 ∧
      (∃ incl : level 2≤level 3,letI := (IntermediateField.inclusion incl).toRingHom.toAlgebra
        Module.finrank (level 2) (level 3)=8) ∧ ThirdAction ∧
      ∀ j : Fin 9,Nat.card {g : (P 3:ℚ[X]).Gal // Nat.card {x : (P 3:ℚ[X]).rootSet E // g •
        x=x}=j.val}=coeff j) :=
  ⟨irrP,firstDegree,fun fr => ⟨(ranks fr).1,(ranks fr).2,⟨extend23,relative fr⟩,
    thirdAction fr,countGal fr⟩⟩
end MetaMathlibExt
