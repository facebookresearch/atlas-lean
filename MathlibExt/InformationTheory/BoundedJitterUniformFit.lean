/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open Finset

namespace InformationTheory

private noncomputable def window (z x : ℝ) := min (min x 1) ((1+x-z)/2)

private theorem upper_window {m t x : ℝ} (hm : 0 < m) (mu : m < 1) (ht : 0 ≤ t) (tu : t ≤ 1)
    : min x ((1 + x - m) / 2) - x / (1 + t) ≤ (1 - m) * t / (1 + t) := by
  have pos : 0<1+t := by linarith
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ pos]
  by_cases h : x≤1-m
  · rw [min_eq_left (by linarith)]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]
  · rw [min_eq_right (by linarith)]; nlinarith only [mul_nonneg (sub_nonneg.mpr tu)
      (show 0≤x-(1-m) by linarith)]

private theorem low_window {B z t x : ℝ} (pB : 0 < B) (B1 : B ≤ 1) (pz : 0 ≤ z) (zu : z ≤ B)
    (pt : 0 ≤ t) (tB : t ≤ B) (px : 0 ≤ x) :
    min (x/(1+t)) 1-window z x ≤ z*(B-t)/(2*B) := by
  let L := 1+t; have lp : 0<L := by dsimp [L]; linarith
  have ez : 0≤z*(B-t)/(2*B) := by positivity
  have corner : z-t≤z*(B-t)/B :=
    (le_div_iff₀ pB).mpr (by nlinarith [mul_nonneg pt (sub_nonneg.mpr zu)])
  have half : z*(B-t)/(2*B)=(z*(B-t)/B)/2 := by ring
  have bound : min (x/L) 1 ≤ (1+x-z)/2+z*(B-t)/(2*B) := by
    by_cases h : x≤L
    · rw [min_eq_left ((div_le_one lp).mpr h),div_le_iff₀ lp]
      have ratio := mul_nonneg (show 0≤2-L by dsimp [L]; linarith) (sub_nonneg.mpr h)
      have base : 1≤(1+L-z)/2+z*(B-t)/(2*B) := by rw [half]; dsimp [L]; linarith
      nlinarith only [ratio,mul_le_mul_of_nonneg_right base lp.le]
    · rw [min_eq_right ((one_le_div lp).mpr (le_of_not_ge h))]; rw [half]; dsimp [L] at h; linarith
  change min (x/L) 1-min (min x 1) _≤_
  rw [sub_le_iff_le_add]
  rw [add_min,add_min]; apply le_min (le_min ?_ ?_) (by simpa only [add_comm] using bound)
  · have r : x/L≤x := (div_le_iff₀ lp).mpr (by dsimp [L]; nlinarith [mul_nonneg px pt])
    linarith only [min_le_left (x/L) 1,r,ez]
  · linarith only [min_le_right (x/L) 1,ez]

/-- **The best uniform fit when only a jitter cap and mean magnitude are known.**
A reading uniform on $[-1,1]$ receives independent additive noise. Its absolute magnitude
has any finite law supported on $[0,B]$ with mean $m$, where $0<m<B\le1$. For a fixed noise
magnitude $z$, the CDF of the absolute reading at $x\ge0$ is $\min(x,1,(1+x-z)/2)$; for a
law of the magnitude it is the corresponding mixture of these. Approximate it
by the CDF of the absolute value of a centered uniform with half-width $1+t$ (the uniform
law on $[0,1+t]$), namely $\min(x/(1+t),1)$, where $0\le t\le B$. For every such law and
every cutoff $x\ge0$, the absolute CDF error is at most the larger of $A(t)=(1-m)t/(1+t)$
and $D(t)=m(B-t)/(2B)$. The constant noise magnitude $m$ exceeds the fit by exactly $A(t)$
at cutoff $1-m$, and the law with weights $1-m/B$ on $0$ and $m/B$ on $B$ falls short of it
by exactly $D(t)$ at cutoff $1+t$. There is a $k\in(0,B)$ with
$mk^2+(2B(1-m)+m(1-B))k=mB$ and $A(k)=D(k)$, and the larger of $A(k)$ and $D(k)$ is
strictly smaller than the larger of $A(t)$ and $D(t)$ for every other $t\in[0,B]$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §2.4, p. 29, for adding noise independently of a signal.
Proved here: the worst uniform-fit error with fixed mean jitter magnitude and its minimax width.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bounded_jitter_uniform_fit {m B : ℝ} (pm : 0 < m) (mb : m < B) (bu : B ≤ 1) :
    let F := fun z x : ℝ => min (min x 1) ((1+x-z)/2)
    let U := fun t x : ℝ => min (x/(1+t)) 1
    let A := fun t => (1-m)*t/(1+t); let D := fun t => m*(B-t)/(2*B)
    let W := fun t => max (A t) (D t)
    (∀ t∈Set.Icc (0:ℝ) B, ∀ {I : Type} [Fintype I] (w z : I → ℝ),
      (∀ i, 0≤w i ∧ z i∈Set.Icc (0:ℝ) B) → (∑ i,w i)=1 → (∑ i,w i*z i)=m → ∀ x≥0,
      |(∑ i,w i*F (z i) x)-U t x|≤W t) ∧
    (∀ t∈Set.Icc (0:ℝ) B, F m (1-m)-U t (1-m)=A t ∧
      U t (1+t)-((1-m/B)*F 0 (1+t)+(m/B)*F B (1+t))=D t) ∧
    ∃ k∈Set.Ioo (0:ℝ) B, m*k^2+(2*B*(1-m)+m*(1-B))*k=m*B ∧ A k=D k ∧
      ∀ t∈Set.Icc (0:ℝ) B,t≠k → W k<W t := by
  let A := fun t : ℝ => (1-m)*t/(1+t); let D := fun t : ℝ => m*(B-t)/(2*B)
  have pb := pm.trans mb; have m1 := mb.trans_le bu
  refine ⟨?_,?_,?_⟩
  · intro t ht I inst w z hz sw sm x px
    let U := min (x/(1+t)) 1; let W := max (A t) (D t); let F := fun i => window (z i) x
    have pt := ht.1; have tb := ht.2; have lp : 0<1+t := by linarith
    have zero : 0≤A t := div_nonneg (mul_nonneg (sub_nonneg.mpr m1.le) pt) lp.le
    have low := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
      (low_window pb bu (hz i).2.1 (hz i).2.2 pt tb px) (hz i).1
    have lo : U-(∑ i,w i*F i)≤D t := by
      simp only [mul_sub, sum_sub_distrib,← sum_mul,sw,one_mul] at low
      calc _ ≤ ∑ i,w i*(z i*(B-t)/(2*B)) := by simpa only [mul_sub] using low
           _ = _ := by dsimp [D]; rw [← sm]; simp only [sum_div,sum_mul]; apply sum_congr rfl
                       intro i _; ring
    have h1 : ∀ y, (∀ i,F i≤y) → (∑ i,w i*F i)≤y := fun y h => by
      simpa only [← sum_mul,sw,one_mul] using sum_le_sum (s:=univ) fun i _ =>
        mul_le_mul_of_nonneg_left (h i) (hz i).1
    have bound : (∑ i,w i*F i)-U≤A t := by
      by_cases h : x≤1+t
      · have e := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
          (min_le_right (min x 1) ((1+x-z i)/2)) (hz i).1
        have ee : (∑ i,w i*((1+x-z i)/2))=(1+x-m)/2 := by
          simp_rw [mul_div_assoc',mul_sub]; rw [← sum_div,sum_sub_distrib,← sum_mul,sw,sm]; ring
        rw [ee] at e
        have le := le_min (h1 x (fun _ => (min_le_left _ _).trans (min_le_left _ _))) e
        dsimp [U]; rw [min_eq_left ((div_le_one lp).mpr h)]
        exact (sub_le_sub_right le _).trans (upper_window pm m1 pt (tb.trans bu))
      · dsimp [U]; rw [min_eq_right ((one_le_div lp).mpr (le_of_not_ge h))]
        linarith only [h1 1 (fun _ => (min_le_left _ _).trans (min_le_right _ _)),zero]
    change |(∑ i,w i*F i)-U|≤max (A t) (D t)
    exact abs_le.mpr ⟨by linarith only [lo,le_max_right (A t) (D t)],bound.trans (le_max_left _ _)⟩
  · intro t ht; have lp : 0<1+t := by linarith [ht.1]
    dsimp only; rw [min_eq_left (by linarith : 1-m≤1),min_eq_left (by linarith : 1-m≤(1+(1-m)-m)/2),
      min_eq_left ((div_le_one lp).mpr (by linarith [ht.1]) : (1-m)/(1+t)≤1),
      div_self lp.ne',min_self,min_eq_right (by linarith [ht.1] : 1≤1+t)]
    rw [min_eq_left (by linarith [ht.1] : 1≤(1+(1+t)-0)/2),
      min_eq_right (by linarith [ht.2] : (1+(1+t)-B)/2≤1)]; constructor <;> field_simp <;> ring
  · let c := 2*B*(1-m)+m*(1-B); let k := (Real.sqrt (c^2+4*m^2*B)-c)/(2*m)
    have cp : 0<c := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg pm.le (sub_nonneg.mpr bu))
    have rad : 0<c^2+4*m^2*B := by positivity
    have sq := Real.sq_sqrt rad.le; have nz := Real.sqrt_nonneg (c^2+4*m^2*B)
    have kp : 0<k := by
      dsimp [k]; apply div_pos _ (by positivity); by_contra! bad
      have le : Real.sqrt (c^2+4*m^2*B)≤c := by linarith
      nlinarith only [sq,mul_self_le_mul_self nz le,mul_pos (show 0<4*m^2 by positivity) pb]
    let Z := Real.sqrt (c^2+4*m^2*B)
    have root : m*k^2+c*k=m*B := by
      change m*((Z-c)/(2*m))^2+c*((Z-c)/(2*m))=m*B
      have eq : Z^2=c^2+4*m^2*B := sq
      field_simp [pm.ne']; linear_combination eq
    have tie : A k=D k := by dsimp [A,D]; field_simp; dsimp [c] at root; linear_combination root
    have kb : k<B := by
      by_contra! bad
      have e : D k≤0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos pm.le (sub_nonpos.mpr bad)) (by positivity)
      have pos : 0<A k := div_pos (mul_pos (sub_pos.mpr m1) kp) (by positivity)
      linarith only [tie,e,pos]
    refine ⟨k,⟨kp,kb⟩,root,tie,?_⟩
    intro t ht ne; change max (A k) (D k)<max (A t) (D t); rw [tie,max_self]
    rcases lt_or_gt_of_ne ne with lt|lt
    · apply lt_of_lt_of_le _ (le_max_right _ _); dsimp [D]; exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (by linarith) pm) (by positivity)
    · apply lt_of_lt_of_le _ (le_max_left _ _); rw [← tie]; dsimp [A]
      apply (div_lt_div_iff₀ (by positivity) (by linarith [ht.1])).mpr
      nlinarith only [mul_pos (sub_pos.mpr m1) (sub_pos.mpr lt)]

end InformationTheory
