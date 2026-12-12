/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Correcting a noisy covariate can turn a partial correlation at an interior reliability.**
Let $a$ be the original two-variable correlation and $b,c$ the observed correlations
with a covariate of unknown reliability $u$. Assume $0<b<c$, $0<a<1$. After correcting
both covariate correlations, the squared partial correlation has denominator
$(u-b^2)(u-c^2)$ and numerator $(au-bc)^2$. For $u>c^2$ feasibility is equivalent to a
single determinant bound $L\le u$. In the stated positive-correlation, interior-turn
regime this square decreases strictly to $m$ and then increases strictly, giving a
unique least partial correlation. The endpoints do not suffice to find it.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.13, p. 27, expresses variance as a centered squared norm
on the cube. The reliability interval and reversal of monotonicity for adjusted correlations are
proved here. -/
theorem partial_correlation_turn (a b c : ℝ) (pa : a ∈ Ioo (0 : ℝ) 1)
    (pb : 0 < b) (bc : b < c) :
    let L := (b^2+c^2-2*a*b*c)/(1-a^2)
    let D := 2*b*c-a*(b^2+c^2)
    let m := (b*c*(b^2+c^2)-2*a*b^2*c^2)/D
    let F := fun u : ℝ => (a*u-b*c)^2/((u-b^2)*(u-c^2))
    0<D → c^2<L → b*c<a*L → L<m → m<1 →
      (∀ u>c^2,F u≤1 ↔ L≤u) ∧ StrictAntiOn F (Icc L m) ∧ StrictMonoOn F (Icc m 1) ∧
        ∀ u∈Icc L 1,F m≤F u ∧ (F u=F m ↔ u=m) := by
  intro L D m F pD lc num lm m1
  have pc := pb.trans bc
  have bounds u (hu : c^2<u) : 0<u-b^2 ∧ 0<u-c^2 := by
    have sq := mul_pos (sub_pos.mpr bc) (add_pos pc pb); constructor <;> linarith only [sq,hu]
  have pos := mul_pos (sub_pos.mpr pa.2) (add_pos one_pos pa.1)
  have scale : 0<1-a^2 := by linarith only [pos]
  have Lval : L*(1-a^2)=b^2+c^2-2*a*b*c := div_mul_cancel₀ _ scale.ne'
  have Mval : m*D=b*c*(b^2+c^2)-2*a*b^2*c^2 := div_mul_cancel₀ _ pD.ne'
  have cont : ContinuousOn F (Icc L 1) := by
    intro u hu; have v := bounds u (lc.trans_le hu.1); apply ContinuousAt.continuousWithinAt
    have nz := (mul_pos v.1 v.2).ne'; dsimp only [F]; fun_prop (disch := assumption)
  have derivF u (hu : c^2<u) : deriv F u=(a*u-b*c)*D*(u-m)/(((u-b^2)*(u-c^2))^2) := by
    obtain ⟨l,r⟩ := bounds u hu
    have n : HasDerivAt (fun u : ℝ => a*u-b*c) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).sub_const (b*c)
    have d := (((hasDerivAt_id u).sub_const (b^2)).mul ((hasDerivAt_id u).sub_const (c^2)))
    have v := ((n.pow 2).div d (mul_pos l r).ne').deriv
    convert v using 1
    · rfl
    · dsimp only [Pi.mul_apply,id_eq,Pi.sub_apply,Pi.pow_apply]; field_simp [l.ne',r.ne']
      dsimp only [D] at Mval ⊢; linear_combination -(a*u-b*c)*Mval
  have positive u (hu : L≤u) : 0<a*u-b*c := by
    linarith only [num,mul_le_mul_of_nonneg_left hu pa.1.le]
  have left : StrictAntiOn F (Icc L m) := strictAntiOn_of_deriv_neg (convex_Icc ..)
    (cont.mono (Icc_subset_Icc_right m1.le)) (by
      intro u hu; rw [interior_Icc] at hu; rw [derivF u (lc.trans hu.1)]
      obtain ⟨p,q⟩ := bounds u (lc.trans hu.1); exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (positive u hu.1.le) pD) (sub_neg.mpr hu.2))
        (sq_pos_of_pos (mul_pos p q)))
  have right : StrictMonoOn F (Icc m 1) := strictMonoOn_of_deriv_pos (convex_Icc ..)
    (cont.mono (Icc_subset_Icc_left lm.le)) (by
      intro u hu; rw [interior_Icc] at hu; have lu := lm.trans hu.1; rw [derivF u (lc.trans lu)]
      obtain ⟨p,q⟩ := bounds u (lc.trans lu); exact div_pos
        (mul_pos (mul_pos (positive u lu.le) pD) (sub_pos.mpr hu.1)) (sq_pos_of_pos (mul_pos p q)))
  refine ⟨fun u hu => ?_,left,right,fun u hu => ?_⟩
  · have v := bounds u hu; rw [show F u=(a*u-b*c)^2/((u-b^2)*(u-c^2)) by rfl,
      div_le_one (mul_pos v.1 v.2)]
    have diff : (u-b^2)*(u-c^2)-(a*u-b*c)^2=u*((1-a^2)*(u-L)) := by linear_combination u*Lval
    rw [←sub_nonneg,diff,mul_nonneg_iff_of_pos_left ((sq_pos_of_pos pc).trans hu),
      mul_nonneg_iff_of_pos_left scale,sub_nonneg]
  · rcases lt_trichotomy u m with lt|eq|gt
    · have v := left ⟨hu.1,lt.le⟩ ⟨lm.le,le_rfl⟩ lt; exact ⟨v.le,iff_of_false v.ne' lt.ne⟩
    · rw [eq]; simp
    · have v := right ⟨le_rfl,m1.le⟩ ⟨gt.le,hu.2⟩ gt; exact ⟨v.le,iff_of_false v.ne' gt.ne'⟩

end MathlibExt.Probability
