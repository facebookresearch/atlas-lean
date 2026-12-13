/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Four staggered readings conceal a second decay rate only beyond a sharp boundary.**
A pulse decays by a constant factor $0<r<1$ each tick. This includes a relaxation towards
equilibrium. Two recording banks use the same unknown positive gain but different arbitrary
offsets. The even bank is read at ticks zero and six, the odd bank at one and three. A different
factor in the open unit interval can fit all four readings after recalibration exactly when
$r(2+r+r^2)>1$ and $r^2(1+3r^2)\ne1$. Such a rival is unique. For any chosen positive original
gain and any original offsets, all calibrations matching the four observations also match an
extra even-bank reading at tick two if and only if the factors coincide.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Example 33.8, p. 641, discusses convergence to stationarity.
Proved here: the staggered sampling ambiguity and its resolution with separate bank offsets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem staggered_decay_bank_twin (r g a b : ℝ) (ri : r ∈ Ioo (0 : ℝ) 1) (gp : 0 < g) :
    let fits := fun t G A B : ℝ => a+g=A+G ∧ a+g*r^6=A+G*t^6 ∧
      b+g*r=B+G*t ∧ b+g*r^3=B+G*t^3
    let rival := fun t => t∈Ioo (0:ℝ) 1 ∧ t≠r ∧ ∃ G>0,∃ A B,fits t G A B
    ((∃ t,rival t) ↔ 1<r*(2+r+r^2) ∧ r^2*(1+3*r^2)≠1) ∧
      (∀ t u,rival t → rival u → t=u) ∧ ∀ t∈Ioo (0:ℝ) 1,∀ G>0,∀ A B,
        fits t G A B → (a+g*r^2=A+G*t^2 ↔ t=r) := by
  intro fits rival; obtain ⟨rp,ru⟩:=ri
  let S:=fun t : ℝ => 1+t^2+t^4
  let K:=fun t : ℝ => r*t*(1+r^2+r*t+t^2)
  have mono : StrictMonoOn K (Icc 0 1) := by
    intro x hx y hy lt; dsimp only [K]; have yp:=hx.1.trans_lt lt
    have xy : x^2≤y^2 := pow_le_pow_left₀ hx.1 lt.le 2
    have prod:=mul_pos (mul_pos rp (sub_pos.mpr lt)) (show 0<1+r^2+r*y+y^2 by positivity)
    nlinarith only [prod,mul_nonneg (mul_nonneg rp.le hx.1) (show 0≤r*(y-x)+(y^2-x^2) by
      nlinarith only [xy,mul_pos rp (sub_pos.mpr lt)])]
  have sd t : 0<S t := by dsimp [S]; positivity
  have unit t (ti : t∈Ioo (0:ℝ) 1) : 0<1-t^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ti.2) (show 0<1+t by linarith [ti.1])]
  have need t G A B (f : fits t G A B) :
      g*(1-r^2)*S r=G*(1-t^2)*S t ∧ g*(1-r^2)*r=G*(1-t^2)*t := by
    obtain ⟨e,h,y,z⟩:=f; dsimp only [S]; constructor
    · linear_combination e-h
    · linear_combination y-z
  have root t (ti : t∈Ioo (0:ℝ) 1) : rival t ↔ t≠r ∧ K t=1 := by
    constructor
    · rintro ⟨_,ne,G,_,A,B,h⟩; obtain ⟨s,v⟩:=need _ _ _ _ h
      have eq : r*S t=t*S r := by
        apply mul_left_cancel₀ (mul_pos gp (unit r ⟨rp,ru⟩)).ne'; linear_combination S t*v-t*s
      refine ⟨ne,?_⟩; apply mul_left_cancel₀ (sub_ne_zero.mpr ne); dsimp only [K,S] at *
      linear_combination eq
    · rintro ⟨ne,k⟩; let G:=g*(1-r^2)*r/((1-t^2)*t)
      have pp := mul_pos (unit _ ti) ti.1
      have GG : 0<G := div_pos (mul_pos (mul_pos gp (unit r ⟨rp,ru⟩)) rp) pp
      have y : G*((1-t^2)*t)=g*(1-r^2)*r := div_mul_cancel₀ _ pp.ne'
      have z : g*(1-r^6)=G*(1-t^6) := by
        apply mul_right_cancel₀ ti.1.ne'; dsimp only [K] at k
        linear_combination -(1+t^2+t^4)*y-g*(1-r^2)*(t-r)*k
      refine ⟨ti,ne,G,GG,a+g-G,b+g*r-G*t,by ring,?_,by ring,?_⟩ <;> linarith only [z,y]
  have top : K 1=r*(2+r+r^2) := by dsimp [K]; ring
  have diag : K r=r^2*(1+3*r^2) := by dsimp [K]; ring
  constructor
  · constructor
    · rintro ⟨t,h⟩; have tw:=h.1; obtain ⟨ne,k⟩:=(root t tw).mp h
      refine ⟨?_,?_⟩
      · have lt:=mono (Ioo_subset_Icc_self tw) (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) tw.2
        rwa [k,top] at lt
      · rw [←diag,←k]; intro e; exact ne (mono.injOn (Ioo_subset_Icc_self tw) ⟨rp.le,ru.le⟩ e.symm)
    · rintro ⟨high,no⟩; rw [←top] at high; have cont : Continuous K := by dsimp only [K]; fun_prop
      have zero : K 0=0 := by simp [K]
      obtain ⟨t,box,eq⟩:=intermediate_value_Icc (zero_le_one : (0:ℝ)≤1) cont.continuousOn
        (show (1:ℝ)∈Icc (K 0) (K 1) from ⟨by rw [zero]; norm_num,high.le⟩)
      have ti : t∈Ioo (0:ℝ) 1 := by
        constructor
        · exact lt_of_le_of_ne box.1 (fun e => by rw [←e,zero] at eq; norm_num at eq)
        · exact lt_of_le_of_ne box.2 (fun e => by rw [e] at eq; linarith)
      exact ⟨t,(root _ ti).mpr ⟨fun e => no (by rw [←diag,←e,eq]),eq⟩⟩
  · constructor
    · intro t u ht hu; exact mono.injOn (Ioo_subset_Icc_self ht.1) (Ioo_subset_Icc_self hu.1)
        (((root _ ht.1).mp ht).2.trans ((root _ hu.1).mp hu).2.symm)
    · intro t ti G _ A B h; obtain ⟨_,y⟩:=need _ _ _ _ h; constructor
      · intro e; have z : g*(1-r^2)=G*(1-t^2) := by linear_combination h.1-e
        apply mul_left_cancel₀ (mul_pos gp (unit _ ⟨rp,ru⟩)).ne'; linear_combination t*z-y
      · rintro rfl
        have z : g=G := by
          apply mul_right_cancel₀ (mul_pos (unit _ ⟨rp,ru⟩) rp).ne'; linear_combination y
        linarith only [h.1,congrArg (fun x=>x*t^2) z,z]

end InformationTheory
