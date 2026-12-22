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

/-- **Two discounts always admit a serial explanation of unequal parallel exponential clocks.**
The maximum of two independent exponential durations with distinct positive rates $a,b$
has Laplace reading $P(z)=ab(2z+a+b)/[(z+a)(z+b)(z+a+b)]$. For a sum of two independent
exponentials with means $u,v$ the reading is $Q(z)=1/[(1+uz)(1+vz)]$. At any prescribed
two positive discounts $x<y$ there are positive unequal serial means matching both readings.
At every intermediate discount the parallel reading is strictly larger; at every positive
exterior discount it is strictly smaller. Thus the third reading separates the two models
without choosing a special spacing of the three discounts.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.1, p. 660, considers independent exponential observations.
Proved here: two-discount agreement and strict separation for serial versus parallel waits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem serial_parallel_discount_separation (a b x y : ℝ) (ap : 0 < a) (bp : 0 < b)
    (ab : a ≠ b) (xp : 0 < x) (xy : x < y) :
    let P := fun z : ℝ => a*b*(2*z+a+b)/((z+a)*(z+b)*(z+a+b))
    let Q := fun u v z : ℝ => 1/((1+u*z)*(1+v*z))
    ∃ u>0,∃ v>u,Q u v x=P x ∧ Q u v y=P y ∧
      ∀ U V : ℝ,Q U V x=P x → Q U V y=P y → ∀ z>0,
        (P z>Q U V z ↔ x<z ∧ z<y) ∧ (P z<Q U V z ↔ z<x ∨ y<z) := by
  intro P Q; let S := a+b; let L := a*b; let D := (a-b)^2/4
  let A := fun z : ℝ => 2*z+S
  have sp : 0<S := add_pos ap bp; have lp : 0<L := mul_pos ap bp
  have dp : 0<D := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ab)) (by norm_num)
  have ax z (zp : 0<z) : 0<A z := add_pos (by positivity) sp
  have yp := xp.trans xy; let H := A x*A y; have hp : 0<H := mul_pos (ax _ xp) (ax _ yp)
  let m := (1/2-2*D/H)/L; let n := (3*S/4+D*(2*x+2*y+S)/H)/L
  have hs : S^2<H := by dsimp only [H,A]; nlinarith only [mul_pos xp yp,mul_pos sp xp,mul_pos sp yp]
  have sD : S^2=4*D+4*L := by dsimp only [S,D,L]; ring
  have mp : 0<m := by
    apply div_pos _ lp; apply sub_pos.mpr ((div_lt_iff₀ hp).mpr _)
    linarith only [hs,sD,lp]
  have lb : 3*S/4<n*L := by
    dsimp only [n]; rw [div_mul_cancel₀ _ lp.ne']; linarith only [div_pos
      (mul_pos dp (show 0<2*x+2*y+S by positivity)) hp]
  have np : 0<n := pos_of_mul_pos_left (lt_trans (by positivity) lb) lp.le
  have ub : m*L<1/2 := by
    dsimp only [m]; rw [div_mul_cancel₀ _ lp.ne']
    linarith only [div_pos (mul_pos (by norm_num : 0<(2:ℝ)) dp) hp]
  have disc : 0<n^2-4*m := by
    apply pos_of_mul_pos_left (b:=L^2) _ (sq_nonneg _)
    nlinarith only [sq_lt_sq' (show -(n*L)<3*S/4 by linarith only [lb,sp]) lb,
      mul_lt_mul_of_pos_right ub lp,sD,dp,lp]
  let d := Real.sqrt (n^2-4*m); have ds : d^2=n^2-4*m := Real.sq_sqrt disc.le
  have dd : 0<d := Real.sqrt_pos.mpr disc
  have dn : d<n := (sq_lt_sq₀ dd.le np.le).mp (by linarith only [ds,mp])
  let u := (n-d)/2; let v := (n+d)/2
  have up : 0<u := div_pos (sub_pos.mpr dn) (by norm_num)
  have uv : u<v := by dsimp only [u,v]; linarith only [dd]
  have su : u+v=n := by dsimp only [u,v]; ring
  have pr : u*v=m := by dsimp only [u,v]; linear_combination -ds/4
  let diff := fun z : ℝ => (z+a)*(z+b)*(z+S)-L*A z*((1+u*z)*(1+v*z))
  have form z : diff z=4*D*z*(z-x)*(z-y)/H := by
    have denom : (1+u*z)*(1+v*z)=1+n*z+m*z^2 := by linear_combination z*su+z^2*pr
    dsimp only [diff]; rw [denom]; dsimp only [n,m]; field_simp [lp.ne',hp.ne']
    dsimp only [D,A,H,S,L]; ring
  have compare z (zp : 0<z) : (P z=Q u v z ↔ diff z=0) ∧
      (P z>Q u v z ↔ diff z<0) ∧ (P z<Q u v z ↔ 0<diff z) := by
    have l : 0<(z+a)*(z+b)*(z+a+b) := by positivity
    have r : 0<(1+u*z)*(1+v*z) := by have vp := up.trans uv; positivity
    change (a*b*(2*z+a+b)/_=1/_ ↔ _=0) ∧
      (1/((1+u*z)*(1+v*z))<a*b*(2*z+a+b)/((z+a)*(z+b)*(z+a+b)) ↔ diff z<0) ∧
      (a*b*(2*z+a+b)/((z+a)*(z+b)*(z+a+b))<1/((1+u*z)*(1+v*z)) ↔ 0<diff z)
    rw [div_eq_div_iff l.ne' r.ne',div_lt_div_iff₀ r l,div_lt_div_iff₀ l r]
    dsimp only [diff,L,A,S]; simp only [one_mul]
    constructor
    · constructor <;> intro h <;> linarith only [h]
    · constructor <;> constructor <;> intro h <;> linarith only [h]
  have ex := ((compare x xp).1.mpr (show diff x=0 by rw [form]; ring)).symm
  have ey := ((compare y yp).1.mpr (show diff y=0 by rw [form]; ring)).symm
  refine ⟨u,up,v,uv,ex,ey,?_⟩; intro U V hx hy z zp
  let c := U+V-u-v; let e := U*V-u*v
  have pin w (wp : 0<w) (hw : Q U V w=Q u v w) : c+e*w=0 := by
    simp only [Q,one_div,inv_inj] at hw; apply (mul_left_cancel₀ wp.ne'); rw [mul_zero]
    dsimp only [c,e]; linear_combination hw
  have j := pin x xp (hx.trans ex.symm); have k := pin y yp (hy.trans ey.symm)
  have eq : e*(y-x)=0 := by linear_combination k-j
  have zero := (mul_eq_zero.mp eq).resolve_right (sub_pos.mpr xy).ne'
  rw [zero,zero_mul,add_zero] at j
  have same : Q U V z=Q u v z := by
    dsimp only [Q]; congr 1; dsimp only [c] at j; dsimp only [e] at zero
    linear_combination z*j+z^2*zero
  rw [same,(compare z zp).2.1,(compare z zp).2.2,form]
  have pos : 0<4*D*z/H := by positivity
  rw [show 4*D*z*(z-x)*(z-y)/H=4*D*z/H*((z-x)*(z-y)) by ring]
  have neg (v : ℝ) : 4*D*z/H*v<0 ↔ v<0 := by
    constructor
    · intro h; by_contra! no; exact h.not_ge (mul_nonneg pos.le no)
    · exact mul_neg_of_pos_of_neg pos
  have plus (v : ℝ) : 0<4*D*z/H*v ↔ 0<v := by
    constructor
    · intro h; by_contra! no; exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos pos.le no)
    · exact mul_pos pos
  rw [neg,plus,mul_neg_iff,mul_pos_iff]; simp only [sub_pos,sub_neg]
  constructor
  · exact or_iff_left (fun h => (xy.trans h.2).not_gt h.1)
  · constructor
    · rintro (h|h); · exact Or.inr h.2
      exact Or.inl h.1
    · rintro (h|h); · exact Or.inr ⟨h,h.trans xy⟩
      exact Or.inl ⟨xy.trans h,h⟩

end InformationTheory
