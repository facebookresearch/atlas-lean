/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **An unknown pedestal on six cyclic product readings has at most one isolated twin.**
Six positive gains are arranged in a ring. Read the product across each edge plus the same
unknown additive offset. Write $a,b,c,d,e,f$ for the six positive products in cyclic order.
Put $S=a+c+e-b-d-f$ and $P=ac+ce+ea-bd-df-fb$. Lowering the offset by $h$ can be absorbed
into new positive gains exactly when all six shifted products remain positive and either
$h=0$ or $Sh+P=0$. Thus a nonzero $S$ permits only the one additional candidate $-P/S$;
when $S=P=0$, every shift satisfying positivity fits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses system identification for a dynamical model.
Proved here: the complete pedestal ambiguity on a ring of six gain-product measurements.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem six_link_pedestal_twin (u v w x y z h : ℝ) :
    let a := u*v; let b := v*w; let c := w*x; let d := x*y; let e := y*z; let f := z*u
    let S := a+c+e-b-d-f; let P := a*c+c*e+e*a-b*d-d*f-f*b
    (∃ U V W X Y Z : ℝ,0<U ∧ 0<V ∧ 0<W ∧ 0<X ∧ 0<Y ∧ 0<Z ∧
      U*V=a+h ∧ V*W=b+h ∧ W*X=c+h ∧ X*Y=d+h ∧ Y*Z=e+h ∧ Z*U=f+h) ↔
      0<a+h ∧ 0<b+h ∧ 0<c+h ∧ 0<d+h ∧ 0<e+h ∧ 0<f+h ∧ (h=0 ∨ S*h+P=0) := by
  intro a b c d e f S P
  have raw : a*c*e=b*d*f := by dsimp only [a,b,c,d,e,f]; ring
  have cubic : (a+h)*(c+h)*(e+h)-(b+h)*(d+h)*(f+h)=h*(S*h+P) := by
    dsimp only [S,P]; linear_combination raw
  constructor
  · rintro ⟨U,V,W,X,Y,Z,p,q,r,s,t,k,g₀,g₁,g₂,g₃,g₄,g₅⟩
    refine ⟨g₀ ▸ mul_pos p q,g₁ ▸ mul_pos q r,g₂ ▸ mul_pos r s,g₃ ▸ mul_pos s t,
      g₄ ▸ mul_pos t k,g₅ ▸ mul_pos k p,mul_eq_zero.mp ?_⟩
    rw [←cubic,←g₀,←g₁,←g₂,←g₃,←g₄,←g₅]; ring
  · rintro ⟨p,q,r,s,t,k,alt⟩
    let V := a+h; let W := (b+h)/V; let X := (c+h)/W; let Y := (d+h)/X; let Z := f+h
    have Wp : 0<W := div_pos q p; have Xp : 0<X := div_pos r Wp; have Yp : 0<Y := div_pos s Xp
    have VW : V*W=b+h := by rw [show W=(b+h)/V from rfl,mul_div_cancel₀ _ (show V≠0 from p.ne')]
    have WX : W*X=c+h := by dsimp only [X]; field_simp
    have XY : X*Y=d+h := by dsimp only [Y]; field_simp
    refine ⟨1,V,W,X,Y,Z,zero_lt_one,p,Wp,Xp,Yp,k,one_mul _,VW,WX,XY,?_,mul_one _⟩
    have last := cubic.trans (mul_eq_zero.mpr alt)
    change (V*(c+h))*(e+h)-(b+h)*(d+h)*Z=0 at last
    rw [←VW,←WX,←XY] at last; apply mul_left_cancel₀ (mul_pos (mul_pos p Wp) Xp).ne'
    linarith only [last]

end InformationTheory
