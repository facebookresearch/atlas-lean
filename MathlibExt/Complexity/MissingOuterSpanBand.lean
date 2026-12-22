/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem realizeSpanFromFloor (A Y Z U B s k : ℝ) (ya : Y < A) (yz : Y < Z)
    (uz : U < Z) (ub : U < B) (ky : k < Y) (ku : k < U) (port : (s - k) * (Z - k) = (Y - k) *
      (U - k)) :
    ∃ g a b c d : ℝ, 0 < g ∧ 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 1 ∧
      k + g * a * (1 - b) = A ∧ k + g * a * (1 - c) = Y ∧ k + g * b * (1 - c) = Z ∧ k + g * b *
        (1 - d) = U ∧
        k + g * c * (1 - d) = B ∧ k + g * a * (1 - d) = s := by
  have pz := sub_pos.mpr (ky.trans yz)
  have frac x y (kx : k<x) (xy : x<y) : (x-k)/(y-k)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr kx) (sub_pos.mpr (kx.trans xy)),
      (div_lt_one (sub_pos.mpr (kx.trans xy))).mpr (sub_lt_sub_right xy k)⟩
  let p := (U-k)/(B-k); let q := (Y-k)/(A-k)
  have hp : p∈Ioo (0:ℝ) 1 := frac _ _ ku ub; have hq : q∈Ioo (0:ℝ) 1 := frac _ _ ky ya
  have pq : p*q<1 := (mul_lt_mul_of_pos_right hp.2 hq.1).trans (by simpa using hq.2)
  let c := (1-q)/(1-p*q); let b := p*c
  have pc : 0<c := div_pos (sub_pos.mpr hq.2) (sub_pos.mpr pq)
  have c1 : c<1 := (div_lt_one (sub_pos.mpr pq)).mpr (by
    nlinarith only [mul_lt_mul_of_pos_right hp.2 hq.1])
  have pb : 0<b := mul_pos hp.1 pc
  have bc : b<c := by dsimp only [b]; simpa only [one_mul] using mul_lt_mul_of_pos_right hp.2 pc
  have rhs : 1-c=q*(1-b) := by
    have z : c*(1-p*q)=1-q := div_mul_cancel₀ _ (sub_pos.mpr pq).ne'
    dsimp only [b]; linear_combination -z
  let t := (Y-k)/(Z-k); let v := (U-k)/(Z-k)
  have ht : t∈Ioo (0:ℝ) 1 := frac _ _ ky yz; have hv : v∈Ioo (0:ℝ) 1 := frac _ _ ku uz
  let a := t*b; let d := 1-v*(1-c); let g := (Z-k)/(b*(1-c))
  have pg : 0<g := div_pos pz (mul_pos pb (sub_pos.mpr c1))
  have middle : g*(b*(1-c))=Z-k := div_mul_cancel₀ _ (mul_pos pb (sub_pos.mpr c1)).ne'
  have ac : g*a*(1-c)=Y-k := by
    dsimp only [a]; linear_combination t*middle+div_mul_cancel₀ (Y-k) pz.ne'
  have bd : g*b*(1-d)=U-k := by
    dsimp only [d]; linear_combination v*middle+div_mul_cancel₀ (U-k) pz.ne'
  have ab : g*a*(1-b)=A-k := by
    apply mul_right_cancel₀ hq.1.ne'; rw [show g*a*(1-b)*q=g*a*(1-c) by rw [rhs]; ring,ac]
    exact (div_mul_cancel₀ (Y-k) (sub_pos.mpr (ky.trans ya)).ne').symm.trans (mul_comm q (A-k))
  have cd : g*c*(1-d)=B-k := by
    apply mul_right_cancel₀ hp.1.ne'; rw [show g*c*(1-d)*p=g*b*(1-d) by dsimp only [b]; ring,bd]
    exact (div_mul_cancel₀ (U-k) (sub_pos.mpr (ku.trans ub)).ne').symm.trans (mul_comm p (B-k))
  have tc : t*(Z-k)=Y-k := div_mul_cancel₀ _ pz.ne'
  have outer : g*a*(1-d)=s-k := calc
    g*a*(1-d)=t*(g*b*(1-d)) := by dsimp only [a]; ring
    _ = t*(U-k) := congrArg (t*·) bd
    _ = s-k := mul_right_cancel₀ pz.ne' (by rw [mul_right_comm t (U-k) (Z-k),tc,port])
  have plus {v x : ℝ} (eq : v=x-k) : k+v=x := by linarith only [eq]
  refine ⟨g,a,b,c,d,pg,mul_pos ht.1 pb,?_,bc,?_,?_,plus ab,plus ac,?_,plus bd,plus cd,
    plus outer⟩
  · simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 pb
  · dsimp only [d]; nlinarith only [mul_lt_mul_of_pos_right hv.2 (sub_pos.mpr c1)]
  · exact sub_lt_self _ (mul_pos hv.1 (sub_pos.mpr c1))
  · apply plus; rw [mul_assoc]; exact middle

/-- **Five joint interval readings leave an exact open band for the unread outer pair.**
Draw two independent endpoints of an interval from one law. Four ordered cuts have strictly
increasing cumulative masses strictly between zero and one. For each pair retain its joint cover
frequency with a common positive real gain and an arbitrary real additive background. The outer
pair $(1,4)$ is not read. Write $A,Y,Z,U,B$ for the real readings at $(1,2),(1,3),(2,3),(2,4),
(3,4)$ respectively. If $Y<A$, $Y<Z$, $U<Z$ and $U<B$, the possible unread readings are exactly
$(Y+U-Z,\min(Y,U))$. Both ends are excluded, and varying either outside adjacent-pair reading
within its allowed half-line cannot change the band.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies iid draws on a positive finite
alphabet. The response band for a missing outer span is proved here. -/
theorem missing_outer_span_band (A Y Z U B : ℝ) (ya : Y < A) (yz : Y < Z)
    (uz : U < Z) (ub : U < B) :
    let R := fun k g x y : ℝ => k+g*x*(1-y)
    ∀ s : ℝ,s∈Ioo (Y+U-Z) (min Y U) ↔ ∃ k g a b c d : ℝ,
      0<g ∧ 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧
        R k g a b=A ∧ R k g a c=Y ∧ R k g b c=Z ∧ R k g b d=U ∧ R k g c d=B ∧
          R k g a d=s := by
  intro R s; constructor
  · rintro ⟨lo,hi⟩; have sy := hi.trans_le (min_le_left ..)
    have su := hi.trans_le (min_le_right ..)
    let e := s-(Y+U-Z); have pe : 0<e := sub_pos.mpr lo
    let k := Z-(Z-Y)*(Z-U)/e
    have key : (Z-k)*e=(Z-Y)*(Z-U) := by dsimp only [k]; field_simp [pe.ne']; ring
    have ky : k<Y := by
      have sm : e<Z-U := by dsimp only [e]; linarith only [sy]
      by_contra! no; nlinarith only [key,mul_lt_mul_of_pos_left sm (sub_pos.mpr yz),
        mul_le_mul_of_nonneg_right (sub_le_sub_left no Z) pe.le]
    have ku : k<U := by
      have sm : e<Z-Y := by dsimp only [e]; linarith only [su]
      by_contra! no; nlinarith only [key,mul_lt_mul_of_pos_right sm (sub_pos.mpr uz),
        mul_le_mul_of_nonneg_right (sub_le_sub_left no Z) pe.le]
    have port : (s-k)*(Z-k)=(Y-k)*(U-k) := by dsimp only [e] at key; linear_combination key
    exact ⟨k,realizeSpanFromFloor _ _ _ _ _ _ _ ya yz uz ub ky ku port⟩
  · rintro ⟨k,g,a,b,c,d,pg,pa,ab,_,cd,d1,rfl,rfl,rfl,rfl,rfl,rfl⟩
    dsimp only [R,mem_Ioo]; refine ⟨?_,lt_min ?_ ?_⟩
    · nlinarith only [mul_pos (mul_pos pg (sub_pos.mpr ab)) (sub_pos.mpr cd)]
    · nlinarith only [mul_pos (mul_pos pg pa) (sub_pos.mpr cd)]
    · nlinarith only [mul_pos (mul_pos pg (sub_pos.mpr ab)) (sub_pos.mpr d1)]

end MathlibExt.Probability
