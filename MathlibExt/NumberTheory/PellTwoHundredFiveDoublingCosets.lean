/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PellDescent

private abbrev R := QuadraticAlgebra ℤ 51 1
/-- The norm-one group in the integral basis one and half of one plus the square root of 205. -/
public abbrev C := unitary (QuadraticAlgebra ℤ 51 1)
/-- Integral trace and the coefficient of the square root after doubling. -/
@[expose] public def xy (u : C) : ℤ × ℤ := (2*u.val.re+u.val.im,u.val.im)
private abbrev X (u : C) := (xy u).1
private abbrev Y (u : C) := (xy u).2
private lemma pell (u : C) : X u^2-205*Y u^2=4 := by
  have h := QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr u.property
  rw [QuadraticAlgebra.norm_def] at h; dsimp [X,Y,xy]; linear_combination 4*h
private lemma xyInj : Function.Injective xy := by
  intro u v h; have a := congrArg Prod.fst h; have b := congrArg Prod.snd h
  apply Subtype.ext; apply QuadraticAlgebra.ext <;> dsimp [xy] at a b ⊢ <;> omega
private lemma points (x y : ℤ) (h : x ^ 2 - 205 * y ^ 2 = 4) : ∃ u : C, xy u = (x,y) := by
  have eq := congrArg (Int.castRingHom (ZMod 2)) h
  have hz : ((x-y:ℤ):ZMod 2)=0 := by
    rw [Int.cast_sub]
    exact (by decide +kernel : ∀ a b : ZMod 2,a^2-205*b^2=4 → a-b=0)
      _ _ (by simpa using eq)
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
  let w : R := ⟨a,y⟩
  have hw : w ∈ unitary R := by
    apply QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp
    suffices a*a+a*y-51*y*y=1 by simpa [w,QuadraticAlgebra.norm_def] using this
    have e : x=2*a+y := by omega
    rw [e] at h; nlinarith only [h]
  use ⟨w,hw⟩; apply Prod.ext <;> dsimp [w,xy]; omega
private lemma law (u v : C) : 2*X (u*v)=X u*X v+205*Y u*Y v ∧ 2*Y (u*v)=X u*Y v+X v*Y u := by
  constructor <;> simp [X,Y,xy] <;> ring
/-- The point with coordinates (43,3). -/
@[expose] public def fundamental : C :=
  ⟨⟨20,3⟩,QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp (by decide +kernel)⟩
/-- The point with coordinates (−2,0). -/
@[expose] public def torsion : C :=
  ⟨-1,QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp (by decide +kernel)⟩
private lemma signLaw (u : C) : xy (torsion*u)=(-(X u),-(Y u)) := by
  obtain ⟨a,b⟩ := law torsion u; change 2*_=(-2)*_+205*0*_ at a; change 2*_=(-2)*_+_*0 at b
  exact Prod.ext (by linarith only [a]) (by linarith only [b])
private lemma tor2 : torsion*torsion=1 := by apply xyInj; decide +kernel
private noncomputable def root := Real.sqrt 205
private lemma rt : root^2=205 := Real.sq_sqrt (by norm_num)
private lemma rp : 0<root := Real.sqrt_pos.mpr (by norm_num)
private noncomputable def emb (u : C) : ℝ := ((X u:ℝ)+root*(Y u:ℝ))/2
private lemma prodEmb (u v : C) : emb (u*v)=emb u*emb v := by
  obtain ⟨A,B⟩ := law u v
  have a := congrArg (fun n : ℤ => (n:ℝ)) A; have b := congrArg (fun n : ℤ => (n:ℝ)) B
  push_cast at a b; unfold emb
  linear_combination a/4+root*b/4-((Y u:ℝ)*(Y v:ℝ)/4)*rt
private lemma embOne : emb 1=1 := by rw [emb,show X 1=2 from rfl,show Y 1=0 from rfl]; norm_num
private lemma nonzero (u : C) : emb u≠0 := by
  intro h; have g := prodEmb u u⁻¹
  rw [mul_inv_cancel,embOne,h,zero_mul] at g; norm_num at g
private noncomputable def realUnit : C →* ℝˣ where
  toFun u := Units.mk0 (emb u) (nonzero u)
  map_one' := Units.ext embOne
  map_mul' u v := Units.ext (prodEmb u v)
private lemma power (n : ℤ) : emb (fundamental^n)=emb fundamental^n := by
  have e := congrArg Units.val (realUnit.map_zpow fundamental n); simpa [realUnit] using e
private lemma large : 1<emb fundamental := by change 1<((43:ℝ)+root*3)/2; linarith [rp]
private lemma signEmb (u : C) : emb (torsion*u)= -emb u := by
  simp only [emb,X,Y,signLaw,Int.cast_neg]; ring
private lemma basic {u : C} (h : 1 ≤ emb u) (k : emb u < emb fundamental) : u = 1 := by
  let a := (X u:ℝ); let b := (Y u:ℝ)
  have eq : a^2-205*b^2=4 := by dsimp only [a,b]; exact_mod_cast pell u
  have prod : (a+root*b)*(a-root*b)=4 := by linear_combination eq-b^2*rt
  change 1≤(a+root*b)/2 at h; change (a+root*b)/2<(43+root*3)/2 at k
  have plus : 2≤a+root*b := by linarith
  have pos : 0<a-root*b := by
    by_contra! z; nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤a+root*b) z]
  have upper : a-root*b≤2 := by nlinarith [mul_nonneg (show 0≤a+root*b-2 by linarith) pos.le]
  have bp : 0≤b := by by_contra! hn; nlinarith [mul_neg_of_pos_of_neg rp hn]
  have ap : 0<a := by linarith
  have y3 : 3∣Y u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    have h' := congrArg (Int.castRingHom (ZMod 3)) (pell u)
    exact (by decide +kernel : ∀ x y : ZMod 3,x^2-205*y^2=4 → y=0) _ _ (by simpa using h')
  have y0 : Y u=0 := by
    by_contra z
    have ynn : 0≤Y u := by dsimp only [b] at bp; exact_mod_cast bp
    have y : 3≤Y u := by omega
    have by3 : 3≤b := by dsimp only [b]; exact_mod_cast y
    have ax : 43≤a := by
      by_contra! low
      nlinarith [mul_nonneg (sub_nonneg.mpr by3) (show 0≤b+3 by linarith),
        mul_pos (sub_pos.mpr low) (show 0<a+43 by linarith)]
    nlinarith [mul_nonneg rp.le (sub_nonneg.mpr by3)]
  have x0 : X u=2 := by
    have E := pell u; rw [y0] at E
    have xp : 0<X u := by dsimp only [a] at ap; exact_mod_cast ap
    nlinarith
  apply xyInj; exact Prod.ext x0 y0
private def signed (e : Bool) (n : ℤ) := (if e then torsion else 1)*fundamental^n
private lemma exhaust (u : C) : ∃ e n,signed e n=u := by
  have pos (v : C) (h : 0<emb v) : ∃ n : ℤ,v=fundamental^n := by
    obtain ⟨n,a,b⟩ := exists_mem_Ico_zpow h large
    have hpow : 0<emb fundamental^n := zpow_pos (zero_lt_one.trans large) _
    let w := v*fundamental^(-n)
    have ev : emb w=emb v/(emb fundamental^n) := by
      dsimp only [w]; rw [prodEmb,power,zpow_neg,div_eq_mul_inv]
    have eq : w=1 := basic (by rw [ev]; exact (one_le_div hpow).mpr a) (by
      rw [ev]; apply (div_lt_iff₀ hpow).mpr
      simpa [zpow_add_one₀ (nonzero fundamental),mul_comm] using b)
    exact ⟨n,by have e := congrArg (· *fundamental^n) eq; simpa [w,mul_assoc] using e⟩
  rcases lt_or_gt_of_ne (nonzero u) with hn|hp
  · obtain ⟨n,eq⟩ := pos (torsion*u) (by rw [signEmb]; linarith)
    exact ⟨true,n,by change torsion*fundamental^n=u; rw [←eq,←mul_assoc,tor2,one_mul]⟩
  · obtain ⟨n,eq⟩ := pos u hp; exact ⟨false,n,by simpa [signed] using eq.symm⟩
private lemma normalInj : Function.Injective (fun a : Bool × ℤ => signed a.1 a.2) := by
  rintro ⟨e,n⟩ ⟨f,m⟩ eq; have h := congrArg emb eq
  have hp (i : ℤ) : 0<emb fundamental^i := zpow_pos (zero_lt_one.trans large) _
  have inj := (zpow_right_strictMono₀ large).injective
  cases e <;> cases f <;>
    simp only [signed,Bool.false_eq_true,ite_true,ite_false,one_mul,signEmb,power] at h
  · exact Prod.ext rfl (inj h)
  · linarith [hp n,hp m]
  · linarith [hp n,hp m]
  · exact Prod.ext rfl (inj (neg_inj.mp h))

private def raw (u : C) : ℚ := if X u= -2 then -205 else (X u:ℚ)+2
private def code (e i : Bool) : ℚ := if e then (if i then -41 else -205) else if i then 5 else 1
private def rel (a b : ℚ) : Prop := ∃ r : ℚ,r≠0 ∧ a=b*r^2
private lemma refl (x : ℚ) : rel x x := ⟨1,one_ne_zero,by ring⟩
private lemma trans {a b c : ℚ} (h : rel a b) (h' : rel b c) : rel a c := by
  obtain ⟨x,hx,rfl⟩ := h; obtain ⟨y,hy,rfl⟩ := h'; exact ⟨x*y,mul_ne_zero hx hy,by ring⟩
private lemma symm {a b : ℚ} (h : rel a b) : rel b a := by
  obtain ⟨r,hr,rfl⟩ := h; exact ⟨r⁻¹,inv_ne_zero hr,by field_simp⟩
private lemma square {a b : ℚ} (h : rel a b) (hb : b ≠ 0) : IsSquare (a / b) := by
  obtain ⟨r,_,rfl⟩ := h; exact ⟨r,by field_simp⟩
private lemma codeNZ (e i : Bool) : code e i≠0 := by cases e <;> cases i <;> decide +kernel
private lemma distinct (e f i j : Bool) (h : rel (code e i) (code f j)) : e=f ∧ i=j :=
  (by decide +kernel : ∀ e f i j, IsSquare (code e i/code f j) → e=f ∧ i=j)
    _ _ _ _ (square h (codeNZ f j))
private lemma evenTrace (v : C) : X (v*v)=X v^2-2 ∧ Y (v*v)=X v*Y v := by
  obtain ⟨a,b⟩ := law v v; exact ⟨by nlinarith only [a,pell v],by linarith only [b]⟩
private lemma evenCode (e : Bool) (v : C) :
    rel (raw ((if e then torsion else 1)*(v*v))) (code e false) := by
  obtain ⟨hx,hy⟩ := evenTrace v; have P := pell v
  have nz : X v≠0 := by intro h; rw [h] at P; nlinarith [sq_nonneg (Y v)]
  cases e
  · simp only [Bool.false_eq_true,ite_false,one_mul]
    have ne : X (v*v)≠ -2 := by rw [hx]; intro h; nlinarith [sq_pos_of_ne_zero nz]
    refine ⟨X v,by exact_mod_cast nz,?_⟩
    rw [raw,ite_eq_right ne,hx]; simp [code]
  · change rel (raw (torsion*(v*v))) (-205)
    have h := congrArg Prod.fst (signLaw (v*v))
    change X (torsion*(v*v))= -X (v*v) at h
    by_cases z : Y v=0
    · rw [z] at P; rw [raw,ite_eq_left (by rw [h,hx]; nlinarith only [P])]; exact refl _
    · have ne : X (torsion*(v*v))≠ -2 := by rw [h,hx]; intro eq; nlinarith [sq_pos_of_ne_zero z]
      refine ⟨Y v,by exact_mod_cast z,?_⟩
      rw [raw,ite_eq_right ne,h,hx]; push_cast
      have HQ : (X v:ℚ)^2-205*(Y v:ℚ)^2=4 := by exact_mod_cast P
      linarith only [HQ]
private lemma oddCode (e : Bool) (v : C) :
    rel (raw ((if e then torsion else 1)*(fundamental*(v*v)))) (code e true) := by
  let U := fundamental*(v*v); let a := 3*X v+41*Y v; let b := X v+15*Y v
  obtain ⟨h,_⟩ := law fundamental (v*v); rw [(evenTrace v).1,(evenTrace v).2] at h
  change 2*X U=43*(X v^2-2)+205*3*(X v*Y v) at h
  have plus : 4*(X U+2)=5*a^2 := by dsimp [a]; linear_combination 2*h+41*pell v
  have minus : 4*(X U-2)=41*b^2 := by dsimp [b]; linear_combination 2*h+45*pell v
  have bn : b≠0 := by intro z; have eq : X v= -15*Y v := by dsimp [b] at z; linarith
                      have H := pell v; rw [eq] at H; ring_nf at H; omega
  have an : a≠0 := by intro z; rw [z] at plus; nlinarith [sq_nonneg b]
  cases e
  · change rel (raw (1*U)) 5
    rw [one_mul,raw,ite_eq_right (by intro eq; rw [eq] at plus; nlinarith [sq_pos_of_ne_zero an])]
    refine ⟨(a:ℚ)/2,div_ne_zero (by exact_mod_cast an) (by norm_num),?_⟩
    have H : (4:ℚ)*(X U+2)=5*(a:ℚ)^2 := by exact_mod_cast plus
    linarith only [H]
  · change rel (raw (torsion*U)) (-41)
    have hz : X (torsion*U)= -X U := congrArg Prod.fst (signLaw U)
    rw [raw,ite_eq_right (by rw [hz]; intro e; nlinarith [sq_pos_of_ne_zero bn]),hz]
    refine ⟨(b:ℚ)/2,div_ne_zero (by exact_mod_cast bn) (by norm_num),?_⟩
    have H : (4:ℚ)*(X U-2)=41*(b:ℚ)^2 := by exact_mod_cast minus
    push_cast; linarith only [H]
private def oddbit (n : ℤ) : Bool := decide (n%2=1)
private lemma parity (e : Bool) (n : ℤ) : rel (raw (signed e n)) (code e (oddbit n)) := by
  let k := n/2
  by_cases hn : n%2=1
  · have h : n=1+(k+k) := by dsimp [k]; omega
    unfold signed; simp only [oddbit,hn,decide_true]
    rw [h,zpow_add,zpow_one,zpow_add]; exact oddCode ..
  · have h : n=k+k := by dsimp [k]; omega
    unfold signed; simp only [oddbit,decide_eq_false hn]; rw [h,zpow_add]; exact evenCode ..
private lemma parityEq (e f : Bool) (n m : ℤ) :
    rel (raw (signed e n)) (raw (signed f m)) ↔ e=f ∧ n%2=m%2 := by
  constructor
  · intro h; obtain ⟨s,bit⟩ := distinct _ _ _ _ (trans (symm (parity e n)) (trans h (parity f m)))
    refine ⟨s,?_⟩; unfold oddbit at bit
    by_cases h : n%2=1 <;> by_cases h' : m%2=1 <;> simp_all; omega
  · rintro ⟨rfl,hm⟩; exact trans (parity _ _) (by simpa [oddbit,hm] using symm (parity e m))
private lemma timesSigned (e f : Bool) (n m : ℤ) :
    signed e n*signed f m=signed (e.xor f) (n+m) := by
  cases e <;> cases f <;> simp [signed,zpow_add] <;> try ac_rfl
  rw [show (torsion*fundamental^n)*(torsion*fundamental^m)=
    (torsion*torsion)*(fundamental^n*fundamental^m) by ac_rfl,tor2,one_mul]
private lemma doubles (x y : C) : (∃ v : C,x=y*v^2) ↔ rel (raw x) (raw y) := by
  obtain ⟨e,n,E⟩ := exhaust x; subst x
  obtain ⟨f,m,F⟩ := exhaust y; subst y
  rw [parityEq]; constructor
  · rintro ⟨v,h⟩; obtain ⟨b,k,B⟩ := exhaust v; subst v
    rw [sq,timesSigned,timesSigned] at h
    have E := normalInj (a₁:=(e,n)) (a₂:=(f.xor (b.xor b),m+(k+k))) h
    have F := congrArg Prod.fst E; have G := congrArg Prod.snd E
    exact ⟨by simpa using F,by change n=m+(k+k) at G; omega⟩
  · rintro ⟨rfl,k⟩; use signed false ((n-m)/2); rw [sq,timesSigned,timesSigned]
    congr 1 <;> first | simp | omega
private lemma descend {a b r s : ℤ} (prod : a * b = 205) (h : a * r ^ 2 - b * s ^ 2 = 4)
    (an : 0 < a) (bn : 0 < b) :
    ∃ u : C, rel (raw u) a := by
  let x := a*r^2-2; let y := r*s
  have p : x^2-205*y^2=4 := by dsimp [x,y]; rw [←prod]; linear_combination (a*r^2)*h
  obtain ⟨u,eq⟩ := points x y p
  have ex : X u=x := congrArg Prod.fst eq
  have nr : r≠0 := by intro e; rw [e] at h; nlinarith [mul_nonneg bn.le (sq_nonneg s)]
  have ne : x≠ -2 := by dsimp [x]; have := mul_pos an (sq_pos_of_ne_zero nr); omega
  use u; rw [raw,ex,ite_eq_right ne]; refine ⟨r,by exact_mod_cast nr,?_⟩
  dsimp [x]; push_cast; ring

private lemma multRel {a b c d : ℚ} (h : rel a c) (k : rel b d) : rel (a*b) (c*d) := by
  obtain ⟨u,hu,rfl⟩ := h; obtain ⟨v,hv,rfl⟩ := k; exact ⟨u*v,mul_ne_zero hu hv,by ring⟩
private lemma productRaw (x y : C) : rel (raw (x*y)) (raw x*raw y) := by
  obtain ⟨e,n,E⟩ := exhaust x; subst x; obtain ⟨f,m,F⟩ := exhaust y; subst y
  rw [timesSigned]; apply trans (parity ..)
  apply trans _ (symm (multRel (parity e n) (parity f m)))
  have bit : oddbit (n+m)=(oddbit n).xor (oddbit m) := by
    unfold oddbit; by_cases a : n%2=1 <;> by_cases b : m%2=1 <;> simp [a,b] <;> omega
  rw [bit]; apply symm
  obtain ⟨k,hn,eq⟩ := (by decide +kernel : ∀ e f i j : Bool,∃ k : Fin 206,k.val≠0 ∧
    code e i*code f j=code (e.xor f) (i.xor j)*(k:ℚ)^2) e f (oddbit n) (oddbit m)
  exact ⟨k,by exact_mod_cast hn,eq⟩
private lemma rationalRows (a b : ℤ)
    (h : (a, b) ∈ ({(1, 205), (5, 41), (41, 5), (205, 1)} : Finset (ℤ × ℤ))) :
    ∃ r s : ℚ,(a:ℚ)*r^2-(b:ℚ)*s^2=4 := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [⟨2,0,by norm_num⟩,⟨3,1,by norm_num⟩,⟨1/3,1/3,by norm_num⟩,⟨2/3,28/3,by norm_num⟩]
private lemma intRows (a b : ℤ)
    (h : (a, b) ∈ ({(1, 205), (5, 41), (41, 5), (205, 1)} : Finset (ℤ × ℤ))) :
    (∃ r s : ℤ,a*r^2-b*s^2=4) ↔ a=1 ∨ a=5 := by
  have prohibit (a b : ℤ) (h : a*b=205) (ha : a=41 ∨ a=205) (hb : 0<b) :
      ¬∃ r s : ℤ,a*r^2-b*s^2=4 := by
    rintro ⟨r,s,e⟩; obtain ⟨u,hr⟩ := descend h e (by omega) hb
    obtain ⟨f,n,eq⟩ := exhaust u; rw [←eq] at hr
    have bad := square (trans (symm hr) (parity f n)) (codeNZ f (oddbit n))
    have H := (by decide +kernel : ∀ e i : Bool,¬IsSquare (41/code e i) ∧
      ¬IsSquare (205/code e i)) f (oddbit n)
    rcases ha with rfl|rfl; exacts [H.1 bad,H.2 bad]
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨fun _ => Or.inl rfl,fun _ => ⟨2,0,by decide⟩⟩
  · exact ⟨fun _ => Or.inr rfl,fun _ => ⟨3,1,by decide⟩⟩
  · simp [prohibit 41 5 (by decide) (Or.inl rfl) (by decide)]
  · exact ⟨fun h => False.elim (prohibit 205 1 (by decide) (Or.inr rfl) (by decide) h),
      fun h => by omega⟩

end PellDescent

open PellDescent in
/-- **The four doubling cosets on the Pell conic of discriminant 205.**
On all integer points of x²−205y²=4, the product of (x,y) and (u,v) has coordinates
((xu+205yv)/2,(xv+yu)/2). Each point is a unique signed power of (43,3), with sign given by the
identity (2,0) or the point (−2,0). Send a point to the rational square class of x+2, except
that (−2,0) goes to −205. This gives an isomorphism from the quotient by doubles onto the four
classes represented by 1, 5, −205 and −41. For a=1,5,41,205 and b=205/a, the descendant
ar²−bs²=4 has rational points in all four cases but integer points only for a=1 and a=5.

Source: Franz Lemmermeyer, *Higher Descent on Pell Conics III. The First 2-Descent*, [pp. 2, 6–8](https://arxiv.org/pdf/math/0311310#page=6).
The specific generator and the two integral exclusions follow here from the group law. -/
public theorem the_four_doubling_cosets_on_the_pell_conic_of_discriminant_205 :
    let alpha (u : C) : ℚ := if (xy u).1= -2 then -205 else ((xy u).1:ℚ)+2
    let eqv (a b : ℚ) := ∃ r : ℚ,r≠0 ∧ a=b*r^2
    let form (e : Bool) (n : ℤ) := (if e then torsion else 1)*fundamental^n
    let label (e i : Bool) : ℚ := if e then (if i then -41 else -205) else if i then 5 else 1
    Function.Injective xy ∧ (∀ x y : ℤ,(∃ u,xy u=(x,y)) ↔ x^2-205*y^2=4) ∧
    (∀ u v, 2*(xy (u*v)).1=(xy u).1*(xy v).1+205*(xy u).2*(xy v).2 ∧
      2*(xy (u*v)).2=(xy u).1*(xy v).2+(xy v).1*(xy u).2) ∧
    xy (1:C)=(2,0) ∧ xy torsion=(-2,0) ∧ xy fundamental=(43,3) ∧
    (∀ u : C,∃! a : Bool × ℤ,form a.1 a.2=u) ∧
    (∀ u v,eqv (alpha (u*v)) (alpha u*alpha v)) ∧
    (∀ u v,(∃ w : C,u=v*w^2) ↔ eqv (alpha u) (alpha v)) ∧
    (∀ e n,eqv (alpha (form e n)) (label e (decide (n%2=1)))) ∧
    (∀ e f i j,eqv (label e i) (label f j) → e=f ∧ i=j) ∧
    (∀ a b : ℤ,(a, b) ∈ ({(1, 205), (5, 41), (41, 5), (205, 1)} : Finset (ℤ × ℤ)) →
      (∃ r s : ℚ,(a:ℚ)*r^2-(b:ℚ)*s^2=4) ∧ ((∃ r s : ℤ,a*r^2-b*s^2=4) ↔ a=1 ∨ a=5)) := by
  refine ⟨xyInj,?_,law,rfl,rfl,rfl,?_,productRaw,doubles,parity,distinct,
    fun a b h => ⟨rationalRows a b h,intRows a b h⟩⟩
  · intro x y; refine ⟨?_,points x y⟩; rintro ⟨u,h⟩; have H := pell u; simpa only [X,Y,h] using H
  · intro u; obtain ⟨e,n,h⟩ := exhaust u; exact ⟨(e,n),h,fun v hv => normalInj (hv.trans h.symm)⟩

end MetaMathlibExt
