/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourLifts155
open WeierstrassCurve WeierstrassCurve.Affine
/-- The smooth projective group of y²=x³−2x. -/
@[expose] public def E : Affine ℚ := ⟨0,0,0,-2,0⟩
private local instance el : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
private lemma on (x y : ℚ) (h : y ^ 2 = x ^ 3 - 2 * x) : E.Nonsingular x y := by
  rw [←Affine.equation_iff_nonsingular,equation_iff]; simp [E]; linear_combination h
/-- A free generator of the rational point group. -/
public noncomputable def P : E.Point := Point.some (-1) (-1) (on _ _ (by norm_num))
/-- The rational point of order two. -/
public noncomputable def T : E.Point := Point.some 0 0 (on _ _ (by norm_num))
/-- The usual two-isogeny descent quantity, including the two exceptional values. -/
public def delta : E.Point → ℚ
  | .zero => 1
  | .some x _ _ => if x=0 then -2 else x
/-- Agreement after multiplying by a nonzero rational square. -/
public def same (x y : ℚ) := ∃ w : ℚ,w≠0 ∧ x=y*w^2
private lemma refl (x : ℚ) : same x x := ⟨1,one_ne_zero,by ring⟩
private lemma sym {x y : ℚ} (h : same x y) : same y x := by
  obtain ⟨w,n,rfl⟩ := h; exact ⟨1/w,one_div_ne_zero n,by field_simp⟩
private lemma trans {x y z : ℚ} (h : same x y) (k : same y z) : same x z := by
  obtain ⟨a,n,rfl⟩ := h; obtain ⟨b,m,rfl⟩ := k; exact ⟨b*a,mul_ne_zero m n,by ring⟩
private lemma mul {a b c d : ℚ} (h : same a b) (k : same c d) : same (a*c) (b*d) := by
  obtain ⟨x,n,rfl⟩ := h; obtain ⟨y,m,rfl⟩ := k; exact ⟨x*y,mul_ne_zero n m,by ring⟩
/-- The universal two-isogeny descent law for the function x away from the kernel point. -/
public def Descent := ∀ A B : E.Point,same (delta (A+B)) (delta A*delta B)
/-- A Mordell–Weil parametrization with the generators P and T. -/
public def MW (e : ℤ × ZMod 2 ≃+ E.Point) := e (1,0)=P ∧ e (0,1)=T
/-- Representatives of the four twists, indexed by the parities of the two generators. -/
public def d (i j : ZMod 2) : ℚ := (if i=0 then 1 else -1)*(if j=0 then 1 else -2)
private lemma dz (i j : ZMod 2) : d i j≠0 := (by decide +kernel : ∀ a b : ZMod 2,d a b≠0) i j
private lemma dmul (a b c e : ZMod 2) : same (d a b*d c e) (d (a+c) (b+e)) := by
  have t := (by decide +kernel : ∀ a b c e : ZMod 2,∃ w∈([1,2]:List ℚ),d a b*d c e=d (a+c)
    (b+e)*w^2) a b c e
  obtain ⟨w,mem,eq⟩ := t
  exact ⟨w,by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with
    rfl|rfl <;> norm_num,eq⟩
private lemma distinct (a b c e : ZMod 2) : same (d a b) (d c e) ↔ (a,b)=(c,e) := by
  constructor
  · rintro ⟨w,_,eq⟩
    have s : IsSquare (d a b/d c e) := ⟨w,by field_simp [dz c e]; linear_combination eq⟩
    have test : ∀ a b c e : ZMod 2,(IsSquare (d a b/d c e).num ∧ IsSquare (d a b/d c e).den) →
      (a,b)=(c,e) := by decide +kernel
    exact test _ _ _ _ (Rat.isSquare_iff.mp s)
  · intro h; obtain rfl := congrArg Prod.fst h; obtain rfl := congrArg Prod.snd h; exact refl _
private lemma squareClass (law : Descent) (e : ℤ × ZMod 2 ≃+ E.Point) (mw : MW e) (n : ℤ)
    (j : ZMod 2) :
    same (delta (e (n,j))) (d (n:ZMod 2) j) := by
  have add (a b : ℤ × ZMod 2) (ha : same (delta (e a)) (d (a.1:ZMod 2) a.2))
      (hb : same (delta (e b)) (d (b.1:ZMod 2) b.2)) : same (delta (e (a+b))) (d
        ((a+b).1:ZMod 2) (a+b).2) := by
    rw [map_add]; apply trans (law ..); apply trans (mul ha hb)
    simpa only [Prod.fst_add,Prod.snd_add,Int.cast_add] using dmul (a.1:ZMod 2) a.2 (b.1:ZMod 2) b.2
  have z : same (delta (e (0,0))) (d 0 0) := by
    change same (delta (e 0)) _; rw [map_zero]; exact ⟨1,one_ne_zero,by decide +kernel⟩
  have u : same (delta (e (1,0))) (d 1 0) := by rw [mw.1]; exact ⟨1,one_ne_zero,by decide +kernel⟩
  have u' : same (delta (e (-1,0))) (d (-1) 0) := by
    change same (delta (e (-(1,0)))) _; rw [map_neg,mw.1]; exact ⟨1,one_ne_zero,by decide +kernel⟩
  have w : same (delta (e (0,1))) (d 0 1) := by rw [mw.2]; exact ⟨1,one_ne_zero,by decide +kernel⟩
  have t (a : ℤ) : same (delta (e (a,0))) (d (a:ZMod 2) 0) := by
    induction a using Int.induction_on with
    | zero => exact z
    | succ a ih =>
      have zz := add ((a:ℤ),0) (1,0) ih u
      simpa only [Prod.mk_add_mk,add_zero,Int.cast_natCast,Int.natCast_add_one] using zz
    | pred a ih => simpa [sub_eq_add_neg] using add (- (a:ℤ),0) (-1,0) ih u'
  fin_cases j
  · exact t n
  · change same (delta (e (n,1))) (d (n:ZMod 2) 1)
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using add (n,0) (0,1) (t n) w
private lemma coset (e : ℤ × ZMod 2 ≃+ E.Point) (a b : ℤ × ZMod 2) :
    ((a.1:ZMod 2),a.2)=((b.1:ZMod 2),b.2) ↔ ∃ Q : E.Point,e a-e b=2 • Q := by
  constructor
  · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    change (a.1:ZMod 2)=(b.1:ZMod 2) at h1; change a.2=b.2 at h2
    have dv : (2:ℤ)∣a.1-b.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; rw
      [h1,sub_self])
    obtain ⟨k,v⟩ := dv; refine ⟨e (k,0),?_⟩
    rw [←map_sub,←map_nsmul]; apply congrArg e; apply Prod.ext
    · change a.1-b.1=2 • k; rw [two_nsmul]; omega
    · change a.2-b.2=2 • 0; rw [h2]; simp
  · rintro ⟨Q,h⟩; let R := e.symm Q; have hr : e R=Q := e.apply_symm_apply _
    rw [←hr,←map_nsmul,←map_sub] at h
    have e1 := congrArg Prod.fst (e.injective h); have e2 := congrArg Prod.snd (e.injective h)
    apply Prod.ext
    · apply (ZMod.intCast_eq_intCast_iff ..).mpr; change a.1%2=b.1%2
      change a.1-b.1=2 • R.1 at e1; rw [two_nsmul] at e1; omega
    · change a.2-b.2=2 • R.2 at e2
      rw [two_nsmul,show R.2+R.2=0 from (by decide +kernel : ∀ i : ZMod 2,i+i=0) _] at e2
      exact sub_eq_zero.mp e2

/-- The fiber away from infinity, in the quartic twist with parameter D. -/
public def fiber (D x y : ℚ) := {q : ℚ×ℚ | D*q.2^2=D^2*q.1^4-2 ∧ x=D*q.1^2 ∧ y=D*q.1*q.2}
private lemma finiteFiber (D x y : ℚ) (nD : D ≠ 0) (nx : x ≠ 0) (curve : y ^ 2 = x ^ 3 - 2 * x) :
    (fiber D x y).Nonempty ↔ same x D := by
  constructor
  · rintro ⟨⟨u,v⟩,_,hx,_⟩; exact ⟨u,fun z => nx (by simp [z,hx]),hx⟩
  · rintro ⟨u,nu,hx⟩; let v := y/(D*u); refine ⟨(u,v),?_,hx,?_⟩
    · change D*v^2=D^2*u^4-2; dsimp [v]; field_simp [nD,nu]; rw [hx] at curve
      linear_combination curve
    · change y=D*u*v; dsimp [v]; field_simp
private lemma pairFiber (D x y u v : ℚ) (nd : D ≠ 0) (nx : x ≠ 0) (h : (u, v) ∈ fiber D x y) :
    fiber D x y={(u,v),(-u,-v)} ∧ (u,v)≠(-u,-v) := by
  obtain ⟨h₁,h₂,h₃⟩ := h; change D*v^2=D^2*u^4-2 at h₁; change x=D*u^2 at h₂; change y=D*u*v at h₃
  have nu : u≠0 := fun z => nx (by simp [h₂,z]); constructor
  · ext p; obtain ⟨a,b⟩ := p; change (D*b^2=D^2*a^4-2 ∧ x=D*a^2 ∧ y=D*a*b) ↔ _
    constructor
    · rintro ⟨_,w,t⟩; have eq := mul_left_cancel₀ nd (h₂.symm.trans w); have z : (a-u)*(a+u)=0 := by
        linear_combination -eq
      rcases mul_eq_zero.mp z with z|z
      · obtain rfl := sub_eq_zero.mp z
        have eq := mul_left_cancel₀ (mul_ne_zero nd nu) (h₃.symm.trans t); simp [eq]
      · have au := eq_neg_of_add_eq_zero_left z; subst a
        have eq : b= -v := by apply mul_left_cancel₀ (mul_ne_zero nd nu); linear_combination t-h₃
        simp [eq]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨h₁,h₂,h₃⟩
      · exact ⟨by linear_combination h₁,by linear_combination h₂,by linear_combination h₃⟩
  · intro eq; have h := congrArg Prod.fst eq; change u= -u at h; exact nu (by linarith)
private lemma exceptional (i j : ZMod 2) : (fiber (d i j) 0 0).Nonempty ↔ (i,j)=(0,1) := by
  constructor
  · rintro ⟨⟨u,v⟩,e,h,_⟩; change 0=d i j*u^2 at h
    obtain rfl : u=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left (dz _ _))
    change d i j*v^2=d i j^2*0^4-2 at e
    simp only [zero_pow (by decide : 4≠0),mul_zero,zero_sub] at e
    have sv : same (d 0 1) (d i j) := ⟨v,fun z => by
        rw [z] at e; norm_num at e,by simpa [d] using e.symm⟩
    exact ((distinct ..).mp sv).symm
  · intro e; have hi : i=0 := congrArg Prod.fst e; have hj : j=1 := congrArg Prod.snd e
    subst i; subst j; rw [show d 0 1= -2 by decide +kernel]
    exact ⟨(0,1),by change (-2:ℚ)*1^2=(-2:ℚ)^2*0^4-2 ∧ 0=(-2:ℚ)*0^2 ∧ 0=(-2:ℚ)*0*1; norm_num⟩
private lemma infinity (i j : ZMod 2) : (∃ v : ℚ,v^2=d i j) ↔ (i,j)=(0,0) := by
  constructor
  · rintro ⟨v,h⟩
    have sv : same (d i j) (d 0 0) := ⟨v,fun z => dz i j (by rw [←h,z]; norm_num),
      by rw [←h]; norm_num [d]⟩
    exact (distinct ..).mp sv
  · intro e; have hi : i=0 := congrArg Prod.fst e; have hj : j=0 := congrArg Prod.snd e
    subst i; subst j; exact ⟨1,by decide +kernel⟩
/-- The rational lifting image of the d-twist, using the two charts at the special points. -/
public def Lifts (i j : ZMod 2) : E.Point → Prop
  | .zero => ∃ v : ℚ,v^2=d i j
  | .some x y _ => (fiber (d i j) x y).Nonempty
private lemma liftClass (i j : ZMod 2) (A : E.Point) : Lifts i j A ↔ same (delta A) (d i j) := by
  cases A with
  | zero =>
    change (∃ v : ℚ,v^2=d i j) ↔ same 1 (d i j)
    have one : d 0 0=1 := by decide +kernel
    rw [infinity,←one,distinct,eq_comm]
  | some x y h =>
    have ec : y^2=x^3-2*x := by simpa [E,equation_iff,sub_eq_add_neg] using h.1
    by_cases nx : x=0
    · subst x; obtain rfl : y=0 := by simpa using ec
      change (fiber (d i j) 0 0).Nonempty ↔ same (-2) (d i j)
      have m : d 0 1= -2 := by decide +kernel
      rw [exceptional,←m,distinct,eq_comm]
    · change (fiber (d i j) x y).Nonempty ↔ same (if x=0 then -2 else x) _
      rw [ite_eq_right nx]; exact finiteFiber _ _ _ (dz i j) nx ec
private lemma classify (law : Descent) (e : ℤ × ZMod 2 ≃+ E.Point) (mw : MW e)
    (n : ℤ) (t i j : ZMod 2) : Lifts i j (e (n,t)) ↔ ((n:ZMod 2),t)=(i,j) := by
  rw [liftClass]; have c := squareClass law e mw n t
  refine ⟨fun h => (distinct ..).mp (trans (sym c) h),fun h => trans c ((distinct ..).mpr h)⟩
/-- The j-map on the locus x≠0. -/
public def jmap (x : ℚ) := 256*(x^4-1)^3/x^4
private def pt (x y : ℚ) (h : y ^ 2 = x ^ 3 - 2 * x) := Point.some x y (on _ _ h)
private lemma sample : P+T=pt 2 (-2) (by norm_num) ∧ 2 • P=pt (9/4) (21/8) (by norm_num) ∧
    2 • P+T=pt (-8/9) (28/27) (by norm_num) := by decide +kernel
end FourLifts155
open FourLifts155

/-- **Four disjoint rational lifting classes on the modular curve X155.**
On X155: y²=x³−2x let P=(−1,−1) and T=(0,0). For d=1,−1,2,−2 use the quartics
dv²=d²u⁴−2 mapping by x=du² and y=duv. The Mordell–Weil description ℤP⊕(ℤ/2)T
and the general two-isogeny descent law for x modulo rational squares are inputs.
At nP+eT the unique lift parameter is the representative (−1)ⁿ(−2)ᵉ modulo squares;
thus the four images are distinct cosets of twice the rational group. For x≠0 the two
lifts differ by (u,v)↦(−u,−v). At T only d=−2 occurs, with v=±1 and u=0; at infinity
only d=1 occurs, with the two signs in the reciprocal chart.

P+T=(2,−2), 2P=(9/4,21/8), 2P+T=(−8/9,28/27) realize the other classes. The values
of j=256(x⁴−1)³/x⁴ at P, P+T, 2P are 0, 54000 and 250642822625/1679616.
This divides the rational points among covers; it does not assert an elliptic specialization
has the entire H155 image.

Source: J. Rouse and D. Zureick-Brown, *Elliptic curves over Q and 2-adic images of Galois*,
[Example 6.1, p. 18](https://arxiv.org/pdf/1402.5997#page=18), gives the curve, generators,
j-map and modular covering union. The disjoint cosets and rational fibers are derived here. -/
public theorem four_disjoint_rational_lifting_classes_on_the_modular_curve_x155
    (law : Descent) (e : ℤ × ZMod 2 ≃+ E.Point) (mw : MW e) :
    (∀ n t i j,Lifts i j (e (n,t)) ↔ ((n:ZMod 2),t)=(i,j)) ∧
    (∀ a b : ℤ × ZMod 2,((a.1:ZMod 2),a.2)=((b.1:ZMod 2),b.2) ↔ ∃ Q,e a-e b=2 • Q) ∧
    (∀ D x y u v : ℚ,D≠0 → x≠0 → (u,v)∈fiber D x y →
      fiber D x y={(u,v),(-u,-v)} ∧ (u,v)≠(-u,-v)) ∧
    jmap (-1)=0 ∧ jmap 2=54000 ∧ jmap (9/4)=250642822625/1679616 :=
  ⟨classify law e mw,coset e,pairFiber,by decide +kernel,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
