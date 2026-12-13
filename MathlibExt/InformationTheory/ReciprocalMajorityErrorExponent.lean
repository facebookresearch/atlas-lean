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

/-- **Reciprocal mixed-majority polls have a square-root inverse, but no linear error guarantee.**
One poll takes two independent signs from the first source and one from the second; another
interchanges their roles. Each reports only the mean majority sign. Neither raw source mean
nor their pooled mean is given. For any two pairs of source means in the closed sign range,
the squared sum of the two absolute input changes is at most eight times the sum of the two
absolute poll changes. Square-root scaling is necessary near deterministic agreement: at
every distance parameter $0<e<1$ there are two laws whose total input distance is $2e$ and
whose two poll readings differ by exactly $e^2$ in total.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §17.2, p. 345, uses majority decoding in repetition blocks.
Proved here: uniform inversion stability and the sharp error exponent for the two mixed polls.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reciprocal_majority_error_exponent :
    let I := Set.Icc (-1:ℝ) 1; let F := fun x y : ℝ => x+(1-x^2)*y/2
    let gap := fun a b c d : ℝ => |F a b-F c d|+|F b a-F d c|
    (∀ a∈I,∀ b∈I,∀ c∈I,∀ d∈I,(|a-c|+|b-d|)^2≤8*gap a b c d) ∧
      ∀ e∈Set.Ioo (0:ℝ) 1,∃ a∈I,∃ b∈I,∃ c∈I,∃ d∈I,|a-c|+|b-d|=2*e ∧ gap a b c d=e^2 := by
  intro I F gap
  have sq x (ok : x∈I) : x^2≤1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ok.2) (show 0≤1+x by linarith only [ok.1])]
  have margin a c b d (ha : a∈I) (hc : c∈I) :
      |a-c|/4≤1-(a+c)*(b+d)/4-(1-(b^2+d^2)/2)/2 := by
    let u:=(a+c)/2; let v:=(b+d)/2
    have side : |a-c|/2≤1-|u| := by
      dsimp only [u]; apply le_sub_comm.mp; rw [abs_le]; rcases le_total c a with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]
    have small : |u|≤1 := abs_le.mpr ⟨by dsimp [u]; linarith [ha.1,hc.1],
      by dsimp [u]; linarith [ha.2,hc.2]⟩
    have prod := mul_nonneg (abs_nonneg u) (sub_nonneg.mpr small)
    have uu : abs u * abs u=u^2 := by rw [←abs_mul,←pow_two,abs_of_nonneg (sq_nonneg u)]
    have delta:=sq_nonneg (u-v); rw [mul_sub,mul_one,uu] at prod
    dsimp only [u,v] at side prod delta; nlinarith only [side,prod,delta,sq_nonneg (b-d)]
  constructor
  · intro a ha b hb c hc d hd
    let m:=1-(a+c)*(b+d)/4; let n:= (1-(a^2+c^2)/2)/2; let k:=(1-(b^2+d^2)/2)/2
    have np : 0≤n := by dsimp only [n]; linarith only [sq a ha,sq c hc]
    have kp : 0≤k := by dsimp only [k]; linarith only [sq b hb,sq d hd]
    have ac : |a-c|/4≤m-k := margin a c b d ha hc
    have bd : |b-d|/4≤m-n := by dsimp only [m,n]; rw [mul_comm (a+c)]; exact margin b d a c hb hd
    have mp : 0≤m := by linarith only [ac,kp,abs_nonneg (a-c)]
    have one : F a b-F c d=m*(a-c)+n*(b-d) := by dsimp only [F,m,n]; ring
    have two : F b a-F d c=m*(b-d)+k*(a-c) := by dsimp only [F,m,k]; ring
    have tri (x y : ℝ) : abs x - abs y ≤ abs (x+y) := by
      have sum:=abs_add_le (x+y) (-y)
      rw [show x+y+-y=x by ring,abs_neg] at sum; linarith only [sum]
    have l:=tri (m*(a-c)) (n*(b-d)); have r:=tri (m*(b-d)) (k*(a-c))
    rw [←one,abs_mul,abs_mul,abs_of_nonneg mp,abs_of_nonneg np] at l
    rw [←two,abs_mul,abs_mul,abs_of_nonneg mp,abs_of_nonneg kp] at r
    dsimp only [gap]; nlinarith only [l,r,mul_le_mul_of_nonneg_right ac (abs_nonneg (a-c)),
      mul_le_mul_of_nonneg_right bd (abs_nonneg (b-d)),sq_nonneg (abs (a-c) - abs (b-d))]
  · intro e he; have one : (1:ℝ)∈I := ⟨by norm_num,le_rfl⟩
    have other : 1-e∈I := ⟨by linarith [he.2],by linarith [he.1]⟩
    refine ⟨1,one,1-e,other,1-e,other,1,one,?_,?_⟩
    · rw [abs_of_nonneg (by linarith [he.1] : 0≤1-(1-e)),
        abs_of_nonpos (by linarith [he.1] : 1-e-1≤0)]
      ring
    · dsimp only [gap]; rw [abs_sub_comm (F (1-e) 1)]; have h : F 1 (1-e)-F (1-e) 1=e^2/2 := by
        dsimp only [F]; ring
      rw [h,abs_of_nonneg (by positivity : 0≤e^2/2)]; ring

end InformationTheory
