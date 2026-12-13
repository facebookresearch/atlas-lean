/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **A shifted geometric mean is the best follow-up after two series-circuit calibrations.**
At intensity $t>0$, independent channels of positive load $a$ pass with probability $t/(t+a)$.
Compare a parallel pair of loads $a,b$ followed by a series gate $c$ with a simple series
pair of positive loads $x,y$. Their end-to-end probabilities agree at two prescribed settings
$0<u<v$. Suppose $c\ne a+b$. Measure discrepancy by the absolute difference of inverse pass
probabilities multiplied by $t^2$. Among all follow-ups in the closed calibration interval,
the unique best intensity is $h=\sqrt{(u+a+b)(v+a+b)}-a-b$, strictly inside. Its discrepancy
is $ab|c-a-b|(u+v-2h)/((u+a+b)(v+a+b))$. The best setting does not depend on the gate load
or on the fitted series loads. This calibration premise is attainable on *every* interval:
the fixed loads $1,4,6$ have a positive series fit at any two settings and at no third one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.37, p. 471, uses a binary erasure model.
Proved here: the optimal separating intensity and a physical two-setting ambiguity on every
interval.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem parallel_gate_diagnostic_intensity (u v : ℝ) (up : 0 < u) (uv : u < v) :
    let N:=fun a b c t : ℝ => t^2*(t+a+b)/((t+a)*(t+b)*(t+c))
    let S:=fun x y t : ℝ => t^2/((t+x)*(t+y))
    let same:=fun a b c x y t => N a b c t=S x y t
    (∀ a>0,∀ b>0,∀ c>0,∀ x>0,∀ y>0,c≠a+b → same a b c x y u → same a b c x y v →
      let h:=Real.sqrt ((u+a+b)*(v+a+b))-a-b
      let E:=fun t : ℝ => |t^2/(N a b c t)-t^2/(S x y t)|
      h∈Set.Ioo u v ∧ E h=a*b*abs (c-a-b)*(u+v-2*h)/((u+a+b)*(v+a+b)) ∧
        ∀ t∈Set.Icc u v,E t≤E h ∧ (E t=E h ↔ t=h)) ∧
      ∃ x>0,∃ y>0,∀ t>0,(same 1 4 6 x y t ↔ t=u ∨ t=v) := by
  intro N S same; have vp:=up.trans uv
  let F:=fun a b c x y t : ℝ => (t+x)*(t+y)*(t+a+b)-(t+a)*(t+b)*(t+c)
  have same' a b c x y t (ap : 0<a) (bp : 0<b) (cp : 0<c) (xp : 0<x) (yp : 0<y) (tp : 0<t) :
      same a b c x y t ↔ F a b c x y t=0 := by
    dsimp only [same,N,S,F]; rw [div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro h; apply mul_left_cancel₀ (sq_pos_of_pos tp).ne'; linear_combination h
    · intro h; linear_combination t^2*h
  constructor
  · intro a ap b bp c cp x xp y yp ne fu fv h E
    let k:=a+b; let d:=(u+k)*(v+k); let G:=a*b*(c-k)
    have kp : 0<k := add_pos ap bp; have dp : 0<d := mul_pos (add_pos up kp) (add_pos vp kp)
    have gn : G≠0 := mul_ne_zero (mul_pos ap bp).ne' (sub_ne_zero.mpr ne)
    have q t (tp : 0<t) : t^2/N a b c t-t^2/S x y t=
        (c-x-y)*t+(a*b-x*y)+G/(t+k) := by dsimp only [N,S,G,k]; field_simp; ring
    have zero t (tp : 0<t) (hit : same a b c x y t) :
        ((c-x-y)*t+(a*b-x*y))*(t+k)+G=0 := by
      have eq:=q t tp; dsimp only [same] at hit; rw [hit,sub_self] at eq
      field_simp [(add_pos tp kp).ne'] at eq; linarith only [eq]
    have zu:=zero _ up fu; have zv:=zero _ vp fv
    have lead : d*(c-x-y)=G := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr uv.ne); dsimp only [d]
      linear_combination (v+k)*zu-(u+k)*zv
    have intercept : a*b-x*y= -(c-x-y)*(u+v+k) := by
      apply mul_right_cancel₀ (add_pos up kp).ne'; dsimp only [d] at lead
      linear_combination zu+lead
    have frac t (tp : 0<t) : t^2/N a b c t-t^2/S x y t=G*(t-u)*(t-v)/(d*(t+k)) := by
      rw [q _ tp,intercept,←lead]; field_simp [dp.ne',(add_pos tp kp).ne']; dsimp only [d]; ring
    let z:=Real.sqrt d; have zp : 0<z := Real.sqrt_pos.mpr dp
    have zz : z^2=d := Real.sq_sqrt dp.le
    have hk : h+k=z := by dsimp only [h,z,d,k]; ring
    have box : h∈Set.Ioo u v := by
      have uu:=mul_pos (add_pos up kp) (sub_pos.mpr uv)
      have vv:=mul_pos (add_pos vp kp) (sub_pos.mpr uv); dsimp only [d] at zz
      constructor <;> by_contra! bad
      · have le : z≤u+k := by linarith
        nlinarith only [zz,uu,mul_self_le_mul_self zp.le le]
      · have le : v+k≤z := by linarith
        nlinarith only [zz,vv,mul_self_le_mul_self (add_pos vp kp).le le]
    have curve t (l : u≤t) (r : t≤v) : E t=abs G/d*((t-u)*(v-t)/(t+k)) := by
      dsimp only [E]; rw [frac _ (up.trans_le l),abs_div,abs_mul,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr r),
        abs_of_pos (mul_pos dp (add_pos (up.trans_le l) kp))]; field_simp; ring
    have loss t (tp : 0<t) : (u+v-2*h)-(t-u)*(v-t)/(t+k)=(t-h)^2/(t+k) := by
      field_simp [(add_pos tp kp).ne']; have sq := congrArg (·^2) hk; dsimp only [d] at zz
      linear_combination -zz-sq
    have peak : E h=abs G/d*(u+v-2*h) := by
      rw [curve _ box.1.le box.2.le]; have eq:=loss h (up.trans box.1); rw [sub_self] at eq
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div] at eq
      rw [sub_eq_zero.mp eq]
    refine ⟨box,?_,?_⟩
    · rw [peak]; dsimp only [G,d,k]; rw [abs_mul,abs_of_pos (mul_pos ap bp)]
      rw [show c-(a+b)=c-a-b by ring]; ring
    · intro t ht; rw [curve t ht.1 ht.2,peak]; have weight:=div_pos (abs_pos.mpr gn) dp
      have eq:=loss t (up.trans_le ht.1); have den:=add_pos (up.trans_le ht.1) kp
      have cap := div_nonneg (sq_nonneg (t-h)) den.le
      refine ⟨mul_le_mul_of_nonneg_left (by linarith only [cap,eq]) weight.le,?_⟩; constructor
      · intro e; have z':=mul_left_cancel₀ weight.ne' e; rw [z',sub_self] at eq
        have sq0:=(div_eq_zero_iff.mp eq.symm).resolve_right den.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq0)
      · rintro rfl; exact (curve h box.1.le box.2.le).symm.trans peak
  · let d:=(u+5)*(v+5); have dp : 0<d := mul_pos (by linarith) (by linarith)
    let s:=6-4/d; let p:=4+4*(u+v+5)/d
    have sd : s*d=6*d-4 := by dsimp only [s]; field_simp
    have pd : p*d=4*d+4*(u+v+5) := by dsimp only [p]; field_simp
    have big : 5<s := by
      dsimp only [s]; apply lt_sub_iff_add_lt.mpr; rw [←lt_sub_iff_add_lt',div_lt_iff₀ dp]
      dsimp only [d]; nlinarith only [mul_pos up vp,up,vp]
    have pp : 0<p := by dsimp only [p]; positivity
    have cap : p<5 := by
      dsimp only [p]; rw [add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ dp]
      dsimp only [d]; nlinarith only [mul_pos up vp,up,vp]
    let r:=Real.sqrt (s^2-4*p)
    have discr : 0<s^2-4*p := by nlinarith only [cap,big,sq_nonneg (s-5)]
    have rr : r^2=s^2-4*p := Real.sq_sqrt discr.le; have rp : 0<r := Real.sqrt_pos.mpr discr
    let x:=(s-r)/2; let y:=(s+r)/2
    have xp : 0<x := by
      dsimp only [x]; by_contra! e
      nlinarith only [rr,pp,mul_self_le_mul_self (by linarith : 0≤s) (by linarith : s≤r)]
    have yp : 0<y := by dsimp only [y]; linarith
    have sum : x+y=s := by dsimp [x,y]; ring
    have prod : x*y=p := by dsimp only [x,y]; nlinarith only [rr]
    have fact t : d*F 1 4 6 x y t= -4*(t-u)*(t-v) := by
      have dd : d=(u+5)*(v+5) := rfl
      dsimp only [F]
      linear_combination d*t*(t+5)*sum+d*(t+5)*prod+t*(t+5)*sd+(t+5)*pd-4*dd
    refine ⟨x,xp,y,yp,?_⟩
    intro t tp; rw [same' _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) xp yp tp]
    constructor
    · intro e; have z:=fact t; rw [e,mul_zero] at z; have f : (t-u)*(t-v)=0 := by linarith only [z]
      exact (mul_eq_zero.mp f).imp sub_eq_zero.mp sub_eq_zero.mp
    · intro hit; have e:=fact t; rcases hit with hu|hv
      · rw [hu,sub_self,mul_zero,zero_mul] at e
        rw [hu]; exact (mul_eq_zero.mp e).resolve_left dp.ne'
      · rw [hv,sub_self,mul_zero] at e; rw [hv]; exact (mul_eq_zero.mp e).resolve_left dp.ne'

end InformationTheory
