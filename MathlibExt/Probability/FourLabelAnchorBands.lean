/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Separated anchor-diagonal bands for censored four-label sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The positive four-label
completion region after anonymizing unequal pairs is local.
-/

@[expose] public section

namespace MathlibExt.Probability.FourLabelAnchorBands

/-- **Positive anonymous two-source fits in anchor units.**
Four labels have two unknown positive source weights apiece. Only unordered distinct
pairs are observed, with mass $p_iq_j+q_ip_j$. Divide each nonanchor label's weights by
its observed pair mass with the anchor, making all three anchor readings one. Reciprocal
rescaling of the two sources lets the anchor's first weight be one. Its second is $t/2$,
so $t$ is the missing diagonal in these units. The three remaining pair masses in order
are $u,v,w$. Individual weights are not separately normalized in these units.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent trials. These units for a pair
observation missing both order and ties are defined here. -/
def fits (t u v w : ℝ) := ∃ a b c x y z : ℝ, 0<t ∧
  0<a ∧ 0<b ∧ 0<c ∧ 0<x ∧ 0<y ∧ 0<z ∧ x+t/2*a=1 ∧ y+t/2*b=1 ∧ z+t/2*c=1 ∧
  a*y+b*x=u ∧ a*z+c*x=v ∧ b*z+c*y=w

private theorem box (t u v w : ℝ) : fits t u v w ↔ 0<t ∧ ∃ A B C : ℝ,
    A∈Set.Ioo (-1) 1 ∧ B∈Set.Ioo (-1) 1 ∧ C∈Set.Ioo (-1) 1 ∧
    A*B=1-t*u ∧ A*C=1-t*v ∧ B*C=1-t*w := by
  constructor
  · rintro ⟨a,b,c,x,y,z,pt,pa,pb,pc,px,py,pz,hx,hy,hz,ab,ac,bc⟩
    refine ⟨pt,t*a-1,t*b-1,t*c-1,⟨by nlinarith [mul_pos pt pa],by linarith⟩,
      ⟨by nlinarith [mul_pos pt pb],by linarith⟩,⟨by nlinarith [mul_pos pt pc],by
          linarith⟩,?_,?_,?_⟩
    · linear_combination -t*ab+t*b*hx+t*a*hy
    · linear_combination -t*ac+t*c*hx+t*a*hz
    · linear_combination -t*bc+t*c*hy+t*b*hz
  · rintro ⟨pt,A,B,C,ha,hb,hc,ab,ac,bc⟩
    refine ⟨(1+A)/t,(1+B)/t,(1+C)/t,(1-A)/2,(1-B)/2,(1-C)/2,pt,
      div_pos (by linarith [ha.1]) pt,div_pos (by linarith [hb.1]) pt,div_pos (by linarith
          [hc.1]) pt,
      by linarith [ha.2],by linarith [hb.2],by linarith [hc.2],?_,?_,?_,?_,?_,?_⟩ <;>
      field_simp [pt.ne'] <;> nlinarith only [ab,ac,bc]

private theorem products {U V W : ℝ} (ord : W < V ∧ V < U) :
    (∃ A B C : ℝ,A∈Set.Ioo (-1) 1 ∧ B∈Set.Ioo (-1) 1 ∧ C∈Set.Ioo (-1) 1 ∧ A*B=U ∧ A*C=V ∧ B*C=W) ↔
      0<U*V*W ∧ U*V/W<1 ∧ U*W/V<1 ∧ V*W/U<1 := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,rfl,rfl,rfl⟩
    have na : a≠0 := by intro e; rw [e] at ord; simp at ord
    have nb : b≠0 := by intro e; rw [e] at ord; simp at ord; linarith only [ord.1,ord.2]
    have nc : c≠0 := by intro e; rw [e] at ord; simp at ord
    have sq {v : ℝ} (h : v∈Set.Ioo (-1) 1) : v*v<1 := by
      nlinarith only [mul_pos (sub_pos.mpr h.2) (show 0<1+v by linarith only [h.1])]
    refine ⟨?_,?_,?_,?_⟩
    · have h := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero na nb) nc); nlinarith only [h]
    · convert sq ha using 1; field_simp
    · convert sq hb using 1; field_simp
    · convert sq hc using 1; field_simp
  · rintro ⟨hp,ha,hb,hc⟩
    have nu : U≠0 := by intro e; simp [e] at hp
    have nv : V≠0 := by intro e; simp [e] at hp
    have nw : W≠0 := by intro e; simp [e] at hp
    have qpos : 0<U*V/W := by
      rcases mul_pos_iff.mp hp with h|h
      · exact div_pos h.1 h.2
      · exact div_pos_of_neg_of_neg h.1 h.2
    let a := Real.sqrt (U*V/W); have ap : 0<a := Real.sqrt_pos.2 qpos
    have aa : a^2 = U*V/W := Real.sq_sqrt qpos.le
    have bb : (U/a)^2=U*W/V := by field_simp [ap.ne',nv,nw] at aa ⊢; nlinarith only [aa]
    have cc : (V/a)^2=V*W/U := by field_simp [ap.ne',nv,nw,nu] at aa ⊢; nlinarith only [aa]
    have inside {z : ℝ} (h : z^2<1) : z∈Set.Ioo (-1) 1 := by
      rw [sq_lt_one_iff_abs_lt_one] at h; exact abs_lt.mp h
    refine ⟨a,U/a,V/a,inside (aa.trans_lt ha),inside (bb.trans_lt hb),inside (cc.trans_lt
        hc),?_,?_,?_⟩
    · field_simp
    · field_simp
    · field_simp [ap.ne',nw] at aa ⊢; linarith only [aa]

/-- **A censored four-label table leaves two separated bands for the anchor diagonal.**
Suppose the three normalized nonanchor readings satisfy $0<u<v<w$. A positive fit
exists for a given missing anchor diagonal $t$ exactly on the union of two open
intervals: from zero to $(u+v-w)/(uv)$, and from $(u+w-v)/(uw)$ to $(v+w-u)/(vw)$.
When $u+v≤w$ both are empty. When $u+v>w$ both are nonempty and separated. These are
actual positive two-source fits, not merely completions by signed rank-two matrices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The two-band ambiguity for
a missing anchor diagonal after censoring is proved here. -/
theorem bands (t u v w : ℝ) (pu : 0 < u) (uv : u < v) (vw : v < w) : fits t u v w ↔
    (0<t ∧ t<(u+v-w)/(u*v)) ∨ ((u+w-v)/(u*w)<t ∧ t<(v+w-u)/(v*w)) := by
  have pv := pu.trans uv; have pw := pv.trans vw
  have U := mul_pos pu pv; have V := mul_pos pu pw; have W := mul_pos pv pw
  rw [box]; by_cases pt : 0<t
  · rw [and_iff_right pt,products ⟨by nlinarith only [mul_pos pt (sub_pos.mpr vw)],
      by nlinarith only [mul_pos pt (sub_pos.mpr uv)]⟩]
    let A := 1-t*u; let B := 1-t*v; let C := 1-t*w
    have ord : C<B ∧ B<A := by
      dsimp [A,B,C]
      constructor <;> nlinarith [mul_pos pt (sub_pos.mpr uv),mul_pos pt (sub_pos.mpr vw)]
    have id1 : A*B-C=t*(t*u*v-(u+v-w)) := by dsimp [A,B,C]; ring
    have id2 : A*C-B=t*(t*u*w-(u+w-v)) := by dsimp [A,B,C]; ring
    have id3 : B*C-A=t*(t*v*w-(v+w-u)) := by dsimp [A,B,C]; ring
    change (0<A*B*C ∧ A*B/C<1 ∧ A*C/B<1 ∧ B*C/A<1) ↔ _
    rw [lt_div_iff₀ U,div_lt_iff₀ V,lt_div_iff₀ W]
    have cancelNeg {z : ℝ} (h : t*z<0) : z<0 := by
      rcases mul_neg_iff.mp h with h|h <;> linarith [h.1,h.2]
    constructor
    · rintro ⟨prod,a,b,c⟩
      rcases lt_trichotomy 0 C with hc|hc|hc
      · left; refine ⟨pt,?_⟩; have h := (div_lt_one hc).1 a
        nlinarith only [id1,cancelNeg (show t*(t*u*v-(u+v-w))<0 by linarith only [h,id1])]
      · rw [←hc] at prod; linarith
      · have negab : A*B<0 := by rcases mul_pos_iff.mp prod with h|h <;> linarith [h.1,h.2]
        have signs := mul_neg_iff.mp negab
        have hb : B<0 := by rcases signs with z|z <;> linarith [ord.2,z.1,z.2]
        have ha : 0<A := by rcases signs with z|z <;> linarith [ord.2,z.1,z.2]
        right; have f := (div_lt_iff_of_neg hb).1 b; have g := (div_lt_one ha).1 c
        constructor
        · have p : 0<t*(t*u*w-(u+w-v)) := by linarith only [f,id2]
          have z := (mul_pos_iff_of_pos_left pt).1 p; linarith only [z]
        · have p : t*(t*v*w-(v+w-u))<0 := by linarith only [g,id3]
          have z := cancelNeg p; linarith only [z]
    · rintro (⟨_,low⟩|⟨left,right⟩)
      · have hw : t*w<1 := by
          have z := mul_lt_mul_of_pos_right low pw
          by_contra! no
          nlinarith only [z,mul_pos (sub_pos.mpr (uv.trans vw)) (sub_pos.mpr
              vw),mul_le_mul_of_nonneg_right no U.le]
        have hc : 0<C := by dsimp [C]; linarith
        have hb := hc.trans ord.1; have ha := hb.trans ord.2
        have h : A*B<C := by
          nlinarith only [id1,mul_neg_of_pos_of_neg pt (show t*u*v-(u+v-w)<0 by linarith only
              [low])]
        refine ⟨mul_pos (mul_pos ha hb) hc,(div_lt_one hc).2 h,(div_lt_one hb).2 ?_,(div_lt_one
            ha).2 ?_⟩
        · dsimp [A] at *; nlinarith only [ord.1,mul_nonneg (mul_nonneg pt.le pu.le) hc.le]
        · dsimp [B] at *; nlinarith only [ord.1,ord.2,mul_nonneg (mul_nonneg pt.le pv.le) hc.le]
      · have tu : t*u<1 := by
          have z := mul_lt_mul_of_pos_right right pu
          by_contra! no
          nlinarith only [z,mul_pos (sub_pos.mpr uv) (sub_pos.mpr (uv.trans
              vw)),mul_le_mul_of_nonneg_right no W.le]
        have tv : 1<t*v := by
          have z := mul_lt_mul_of_pos_right left pv
          by_contra! no
          nlinarith only [z,mul_pos (sub_pos.mpr uv) (sub_pos.mpr
              vw),mul_le_mul_of_nonneg_right no V.le]
        have ha : 0<A := by dsimp [A]; linarith
        have hb : B<0 := by dsimp [B]; linarith
        have hc := ord.1.trans hb
        have f : B<A*C := by
          nlinarith only [id2,mul_pos pt (show 0<t*u*w-(u+w-v) by linarith only [left])]
        have g : B*C<A := by
          nlinarith only [id3,mul_neg_of_pos_of_neg pt (show t*v*w-(v+w-u)<0 by linarith only
              [right])]
        refine ⟨mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb) hc,(div_lt_iff_of_neg hc).2 ?_,
          (div_lt_iff_of_neg hb).2 (by simpa using f),(div_lt_one ha).2 g⟩
        have a1 : A<1 := by dsimp [A]; nlinarith only [mul_pos pt pu]
        nlinarith only [ord.1,mul_pos_of_neg_of_neg (sub_neg.mpr a1) hb]
  · simp only [pt,false_and,false_or]; rw [div_lt_iff₀ V]; constructor
    · intro e; exact False.elim e
    · rintro ⟨h,_⟩
      have z := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt pt) V.le
      linarith only [h,z,pu,vw]


end MathlibExt.Probability.FourLabelAnchorBands
