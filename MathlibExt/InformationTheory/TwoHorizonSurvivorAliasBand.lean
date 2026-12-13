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

/-- **A prescribed first discordance allows a two-horizon lifetime alias only in a narrow band.**
Two independent clocks survive each period with constant probabilities strictly between zero
and one. At each horizon we observe only the probability that exactly one clock is still
running. Fix the first reading $x$. Two unordered pairs can have different joint survival
probabilities and agree at both horizons one and two exactly when $x<1/2$ and $x^2+2x>1$.
Neither endpoint is included. No simultaneous reading at a third horizon is assumed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, specifies independent binary observations at a
fixed success probability. Proved here: the range of first-horizon readings admitting two fits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_horizon_survivor_alias_band (x : ℝ) :
    let fit := fun u v : ℝ => u∈Set.Ioo (0:ℝ) 1 ∧ v∈Set.Ioo (0:ℝ) 1 ∧ u+v-2*(u*v)=x
    let second := fun u v : ℝ => u^2+v^2-2*(u*v)^2
    (∃ a b c d : ℝ,fit a b ∧ fit c d ∧ a*b<c*d ∧ second a b=second c d) ↔
      0<x ∧ 2*x<1 ∧ 1<x^2+2*x := by
  intro fit second
  have moment u v (h : fit u v) : second u v=x^2+(4*x-2)*(u*v)+2*(u*v)^2 := by
    dsimp only [second]; rw [←h.2.2]; ring
  constructor
  · rintro ⟨a,b,c,d,f,g,lt,eq⟩; rw [moment _ _ f,moment _ _ g] at eq
    obtain ⟨⟨ap,au⟩,⟨bp,bu⟩,ab⟩ := f; obtain ⟨⟨cp,cu⟩,⟨dp,du⟩,cd⟩ := g
    have prod : (c*d-a*b)*(a*b+c*d+2*x-1)=0 := by linear_combination -eq/2
    have sum := ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr lt.ne'))
    have xp : 0<x := by linarith only [ab,mul_pos ap (sub_pos.mpr bu),mul_pos bp (sub_pos.mpr au)]
    have bound : c*d<1/2 := by
      by_contra! h; have csmall : 1/2≤c := by nlinarith only [h,mul_pos cp (sub_pos.mpr du)]
      have dsmall : 1/2≤d := by nlinarith only [h,mul_pos dp (sub_pos.mpr cu)]
      nlinarith only [sum,cd,mul_nonneg (sub_nonneg.mpr cu.le) (by linarith : 0≤2*d-1),
        mul_pos cp (sub_pos.mpr du),mul_pos ap bp]
    refine ⟨xp,by linarith only [sum,mul_pos ap bp,mul_pos cp dp],?_⟩
    have gap := mul_pos (sub_pos.mpr lt) (by linarith only [bound] : 0<1-2*(c*d))
    have disc : 0≤(x+2*(c*d))^2-4*(c*d) := by rw [←cd]; nlinarith only [sq_nonneg (c-d)]
    nlinarith only [gap,disc,sum,mul_eq_zero_of_left sum (a*b-c*d)]
  · rintro ⟨xp,cap,window⟩
    let mid := (1-2*x)/2; let gap := x^2+2*x-1; let t := min (mid/2) (gap/8)
    have mp : 0<mid := by dsimp [mid]; linarith
    have gp : 0<gap := by dsimp [gap]; linarith
    have tp : 0<t := lt_min (by positivity) (by positivity)
    have tm : t≤mid/2 := min_le_left ..; have tg : t≤gap/8 := min_le_right ..
    have roots (p : ℝ) (pp : 0<p) (h : 0≤(x+2*p)^2-4*p) (small : x+p<1)
        (ss : x+2*p<2) : ∃ u v,fit u v ∧ u*v=p := by
      let z := Real.sqrt ((x+2*p)^2-4*p); have sq : z^2=(x+2*p)^2-4*p := Real.sq_sqrt h
      have zp : 0≤z := Real.sqrt_nonneg _
      have z1 : z<x+2*p := by nlinarith only [sq,pp,xp,zp,sq_nonneg (z-(x+2*p))]
      have z2 : z<2-(x+2*p) := by
        by_contra! ge; have := mul_self_le_mul_self (by linarith : 0≤2-(x+2*p)) ge
        nlinarith only [this,sq,small]
      refine ⟨(x+2*p-z)/2,(x+2*p+z)/2,?_,?_⟩
      · refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩; nlinarith only [sq]
      · nlinarith only [sq]
    have cross : x*t<t := by nlinarith only [mul_pos tp (by linarith : 0 < 1-x)]
    dsimp only [mid] at *; dsimp only [gap] at tg
    obtain ⟨a,b,f,pr⟩ := roots ((1-2*x)/2-t) (by linarith) (by nlinarith [sq_nonneg t])
      (by linarith) (by linarith)
    obtain ⟨c,d,g,qr⟩ := roots ((1-2*x)/2+t) (by linarith) (by nlinarith [sq_nonneg t])
      (by linarith) (by linarith)
    refine ⟨a,b,c,d,f,g,by linarith only [pr,qr,tp],?_⟩
    rw [moment _ _ f,moment _ _ g,pr,qr]; ring

end InformationTheory
