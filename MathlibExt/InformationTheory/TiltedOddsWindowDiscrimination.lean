/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set Real

/-- **The best fixed-width odds window for telling two tilts apart has two off-center positions.**
For a cut with nominal odds $z>0$ the cumulative probability is $z/(1+z)$. Consider two
possible common multipliers $k$ and $1/k$, with $k>1$. A bit reports membership between
cuts of odds $z/b$ and $bz$, where $b>1$ is fixed. To maximize the squared difference
of the two bit probabilities, set $A=k+1/k$ and $B=b+1/b$. There is $d>2$ satisfying
$d^3=(A^2+B^2+4)d+4AB$. A center $z$ is best exactly when $z+1/z=d$, giving two
reciprocal centers rather than the uninformative central position $z=1$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, asks about binary testing regions.
Proved here: placement of a fixed log-odds-width bit for discriminating two specified tilts.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem tilted_odds_window_discrimination (k b : ℝ) (hk : 1 < k) (hb : 1 < b) :
    let P := fun v : ℝ => v/(1+v)
    let I := fun v : ℝ => P (b*v)-P (v/b)
    let G := fun z : ℝ => (I (k*z)-I (z/k))^2
    let A := k+1/k; let B := b+1/b
    ∃ d>2,d^3=(A^2+B^2+4)*d+4*A*B ∧ ∀ z>0,(∀ t>0,G t≤G z) ↔ z+1/z=d := by
  intro P I G A B
  have kp := zero_lt_one.trans hk; have bp := zero_lt_one.trans hb
  let C := A^2+B^2-4; let M := A*B; let N := ((b-1/b)*(k-1/k))^2
  have ap : 2≤A := by dsimp only [A]; field_simp; nlinarith only [sq_nonneg (k-1)]
  have bp' : 2≤B := by dsimp only [B]; field_simp; nlinarith only [sq_nonneg (b-1)]
  have mp : 0<M := mul_pos (by linarith only [ap]) (by linarith only [bp'])
  have cp : 0<C := by dsimp only [C]; nlinarith only [ap,bp',sq_nonneg (A-2),sq_nonneg (B-2)]
  have np : 0<N := by
    have a : 0<b-1/b := by
      field_simp; nlinarith only [mul_pos (sub_pos.mpr hb) (show 0<b+1 by linarith only [hb])]
    have c : 0<k-1/k := by
      field_simp; nlinarith only [mul_pos (sub_pos.mpr hk) (show 0<k+1 by linarith only [hk])]
    exact sq_pos_of_pos (mul_pos a c)
  let F := fun x : ℝ => x^2+M*x+C
  let H := fun x : ℝ => (x^2-4)/(F x)^2
  have norm z (zp : 0<z) : G z=N*H (z+1/z) := by
    have sh : 0<z+1/z := by positivity
    have fp : 0<F (z+1/z) := by dsimp only [F]; positivity
    have den : F (z+1/z)=(B+k*z+1/(k*z))*(B+z/k+k/z) := by
      dsimp only [F,C,M,A,B]; field_simp; ring
    have i v (vp : 0<v) : I v=(b-1/b)/(B+v+1/v) := by
      dsimp only [I,P,B]; field_simp; ring
    have g : I (k*z)-I (z/k)= -(b-1/b)*(k-1/k)*(z-1/z)/F (z+1/z) := by
      rw [i _ (mul_pos kp zp),i _ (div_pos zp kp),den,one_div_div]; field_simp; ring
    dsimp only [G,H,N]; rw [g]; field_simp; ring
  let J := fun x : ℝ => x^3-(C+8)*x-4*M
  let hi := C+10+4*M
  have hp : 2<hi := by dsimp only [hi]; linarith only [cp,mp]
  have neg : J 2<0 := by dsimp only [J]; linarith only [cp,mp]
  have pos : 0<J hi := by
    have e : hi-(C+8)=4*M+2 := by dsimp only [hi]; ring
    have hpos : 0<hi := by linarith only [hp]
    have h₁ : 0<hi-1 := by linarith only [hp]
    have h₂ : hi<hi^2 := by nlinarith only [mul_pos hpos h₁]
    dsimp only [J]; nlinarith only [e,mul_pos (show 0<hi by linarith only [hp]) (sub_pos.mpr h₂),
      mul_pos (show 0<hi-1 by linarith only [hp]) (show 0<4*M+2 by linarith only [mp]),
      congrArg (fun z : ℝ => hi*z) e]
  have continuous : Continuous J := by dsimp only [J]; fun_prop
  obtain ⟨d,mem,root⟩ := intermediate_value_Icc hp.le continuous.continuousOn ⟨neg.le,pos.le⟩
  have dp : 2<d := lt_of_le_of_ne mem.1 (fun h => neg.ne (h ▸ root))
  have p : 0<d := by linarith only [dp]
  have d₂ : 0<d^2-4 := by nlinarith only [mul_pos (sub_pos.mpr dp) (by linarith only [dp] : 0<d+2)]
  have c : C=d^2-8-4*M/d := by dsimp only [J] at root; field_simp; linarith only [root]
  have strict x (xp : 2≤x) (ne : x≠d) : H x<H d := by
    have px : 0<x := by linarith only [xp]
    have fd : 0<F d := by dsimp only [F]; positivity
    have fx : 0<F x := by dsimp only [F]; positivity
    let W := (d^2-4)*x^2+2*(M+d)*(d^2-4)*x+((d^2-4)*C^2+4*(F d)^2)/d^2
    have factor : (d^2-4)*(F x)^2-(x^2-4)*(F d)^2=(x-d)^2*W := by
      dsimp only [W,F]; rw [c]; field_simp; ring
    dsimp only [H]; rw [div_lt_div_iff₀ (sq_pos_of_pos fx) (sq_pos_of_pos fd)]
    apply sub_pos.mp; rw [factor]; apply mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    dsimp only [W]; positivity
  let t := (d+sqrt (d^2-4))/2; have tp : 0<t := by dsimp only [t]; positivity
  have ts : t+1/t=d := by
    have sq := sq_sqrt d₂.le
    have h : t*(d-t)=1 := by dsimp only [t]; linear_combination -sq/4
    field_simp; linarith only [h]
  refine ⟨d,dp,?_,?_⟩
  · dsimp only [J,C,M] at root; linarith only [root]
  · have lower (z : ℝ) (zp : 0<z) : 2≤z+1/z := by field_simp; nlinarith only [sq_nonneg (z-1)]
    intro z zp; constructor
    · intro best; by_contra ne; have h := best t tp; rw [norm _ tp,norm _ zp,ts] at h
      exact (mul_lt_mul_of_pos_left (strict _ (lower _ zp) ne) np).not_ge h
    · intro eq v vp; rw [norm _ vp,norm _ zp,eq]; by_cases e : v+1/v=d
      · rw [e]
      · exact (mul_lt_mul_of_pos_left (strict _ (lower _ vp) e) np).le

end InformationTheory
