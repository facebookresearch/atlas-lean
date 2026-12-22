/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A biased reset produces a fold of the negative triple-majority equilibria.**
Retain the majority of three iid input signs with probability $a$; otherwise draw a
fresh sign of mean $b/(1-a)$. For positive field $b<1-a$ and retention above two
thirds, there is one positive stationary sign mean. At the threshold below the two
negative equilibria meet. Below it there is one on each side of the negative turning
point; above it none is possible. No unbiased reset is included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, introduces the odd sign majority. The
negative-equilibrium threshold under biased resets is proved here. -/
theorem biased_reset_majority_fold (a b : ℝ) (minA : 2 / 3 < a) (maxA : a < 1) (pb : 0 < b)
    (reset : b < 1 - a) :
    let F := fun x : ℝ => b+a*(3*x-x^3)/2
    let z := sqrt ((3*a-2)/(3*a)); let h := a*z^3
    (∃! x,x∈Ioo (0:ℝ) 1 ∧ F x=x) ∧
      (b<h → (∃! x,x∈Ioo (-1:ℝ) (-z) ∧ F x=x) ∧ (∃! x,x∈Ioo (-z) 0 ∧ F x=x)) ∧
      (b=h → ∀ x∈Icc (-1:ℝ) 0,F x=x ↔ x= -z) ∧
      (h<b → ∀ x∈Icc (-1:ℝ) 0,F x≠x) := by
  intro F z h; have pa : 0<a := by linarith only [minA]
  have frac : 0<(3*a-2)/(3*a) := div_pos (by linarith only [minA]) (by positivity)
  have pz : 0<z := sqrt_pos.mpr frac; have z2 := sq_sqrt frac.le; change z^2=_ at z2
  have rel := (eq_div_iff (by positivity : 3*a≠0)).mp z2
  have z1 : z<1 := by
    by_contra! no; nlinarith only [rel,mul_nonneg pa.le (mul_nonneg (sub_nonneg.mpr no)
      (show 0≤z+1 by linarith only [pz])),pa]
  let D := fun x => F x-x
  have shape x : D x=b+a*x*(3*z^2-x^2)/2 := by dsimp only [D,F]; linear_combination -x*rel/2
  have at0 : D 0=b := by rw [shape]; ring
  have atz : D z=b+h := by dsimp only [h]; rw [shape]; ring
  have atn : D (-z)=b-h := by dsimp only [h]; rw [shape]; ring
  have posL : 0<D (-1) := by dsimp [D,F]; linarith only [maxA,pb]
  have negR : D 1<0 := by dsimp [D,F]; linarith only [reset]
  have dr x : HasDerivAt D (3*a*(z-x)*(z+x)/2) x := by
    have e := (hasDerivAt_const x b).add
      ((((hasDerivAt_id x).const_mul 3).sub (hasDerivAt_pow 3 x)).const_mul (a/2))
    convert e.sub (hasDerivAt_id x) using 1
    · funext y; dsimp only [D,F]; simp; ring
    · dsimp; linear_combination rel/2
  have cont : Continuous D := continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt
  have up : StrictMonoOn D (Icc (-z) z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [(dr x).deriv]; exact div_pos (mul_pos (mul_pos (by positivity)
      (sub_pos.mpr hx.2)) (by linarith only [hx.1])) (by norm_num)
  have left : StrictAntiOn D (Icc (-1) (-z)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [(dr x).deriv]; apply div_neg_of_neg_of_pos _ (by norm_num)
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith only [hx.2,pz]))
      (by linarith only [hx.2])
  have right : StrictAntiOn D (Icc z 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [(dr x).deriv]; apply div_neg_of_neg_of_pos _ (by norm_num)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx.1))
      (by linarith only [hx.1,pz])
  have rootAnti u v (uv : u<v) (lo : 0<D u) (hi : D v<0) (dec : StrictAntiOn D (Icc u v)) :
      ∃! x,x∈Ioo u v ∧ F x=x := by
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' uv.le cont.continuousOn ⟨hi.le,lo.le⟩
    refine ⟨x,⟨⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith only [eq,lo]),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith only [eq,hi])⟩,sub_eq_zero.mp eq⟩,?_⟩
    rintro y ⟨hy,ey⟩; exact dec.injOn ⟨hy.1.le,hy.2.le⟩ hx ((sub_eq_zero.mpr ey).trans eq.symm)
  have min x (hx : x∈Icc (-1:ℝ) 0) : x≠ -z → D (-z)<D x := by
    intro ne; rcases lt_or_gt_of_ne ne with l|r
    · exact left ⟨hx.1,l.le⟩ ⟨by linarith,le_rfl⟩ l
    · exact up ⟨le_rfl,by linarith⟩ ⟨r.le,hx.2.trans pz.le⟩ r
  have ph : 0<h := mul_pos pa (pow_pos pz _)
  obtain ⟨x,hx,unique⟩ := rootAnti z 1 z1 (by linarith only [atz,pb,ph]) negR right
  refine ⟨⟨x,⟨⟨pz.trans hx.1.1,hx.1.2⟩,hx.2⟩,?_⟩,?_,?_,?_⟩
  · rintro t ⟨ht,eq⟩; apply unique; refine ⟨⟨?_,ht.2⟩,eq⟩; by_contra! le
    have e := up.monotoneOn (show 0∈Icc (-z) z from ⟨by linarith,pz.le⟩)
      ⟨by linarith only [ht.1,pz],le⟩ ht.1.le; dsimp only [D] at e; linarith only [eq,e,at0,pb]
  · intro low; refine ⟨rootAnti _ _ (by linarith) posL (by linarith only [atn,low]) left,?_⟩
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (by linarith : -z≤0) cont.continuousOn
      (show 0∈Icc (D (-z)) (D 0) by rw [atn,at0]; exact ⟨by linarith,pb.le⟩)
    refine ⟨t,⟨⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ht.2 (by rintro rfl; linarith)⟩,
      sub_eq_zero.mp eq⟩,?_⟩
    rintro y ⟨hy,ey⟩; exact up.injOn ⟨hy.1.le,hy.2.le.trans pz.le⟩ ⟨ht.1,ht.2.trans pz.le⟩
      ((sub_eq_zero.mpr ey).trans eq.symm)
  · intro tie t ht; constructor
    · intro e; by_contra! ne; have lo := min t ht ne; dsimp only [D] at lo
      linarith only [lo,atn,tie,e]
    · rintro rfl; apply sub_eq_zero.mp; linarith only [atn,tie]
  · intro high t ht e; by_cases eq : t= -z
    · subst t; have pos : 0<D (-z) := by linarith only [atn,high]
      exact pos.ne' (sub_eq_zero.mpr e)
    · have lo := min t ht eq; dsimp only [D] at lo atn; linarith only [lo,atn,high,e]

end MathlibExt.Probability
