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
open Set

/-- **A gap in allowed stratum shares makes a lottery useful only across a specific odds cutoff.**
Normalize two stratum standard-deviation loads to $p,1-p$. At effort share $z$ the variance
relative to continuous oracle precision costs $R(p,z)=p^2/z+(1-p)^2/(1-z)$. The unknown
load has endpoints $a<b$; either endpoint suffices for worst risk since risk is convex in
$p$. The allowed shares omit the open interval $(x,y)$ containing the midpoint of $a,b$,
but include $x,y$. A lottery between these two shares strictly beats *every* fixed share
outside the gap exactly when the load odds at $a,b$ straddle the geometric mean of the two
allocation odds. Merely straddling the midpoint of the gap is not the criterion. Adjacent
feasible sample counts give such a gap without changing the total effort.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses estimation in a fixed linear design.
Proved here: the sharp randomization boundary for uncertain normalized stratum variances.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem stratum_allocation_lottery_window (a b x y : ℝ) (bounds : 0 ≤ a ∧ a < b ∧ b ≤ 1)
    (xp : 0 < x) (yu : y < 1) (mx : 2 * x < a + b) (my : a + b < 2 * y) :
    let R := fun p z : ℝ => p^2/z+(1-p)^2/(1-z)
    let K := fun p : ℝ => p^2*(1-x)*(1-y)-(1-p)^2*x*y
    (∃ t∈Ioo (0:ℝ) 1,∀ z∈Ioo (0:ℝ) 1,z≤x ∨ y≤z →
      max (t*R a x+(1-t)*R a y) (t*R b x+(1-t)*R b y)<max (R a z) (R b z)) ↔ K a<0 ∧ 0<K b := by
  intro R K; have ab := bounds.2.1; have xy : x<y := by linarith only [mx,my]
  have yp := xp.trans xy; have xu := xy.trans yu
  have delta (p i j : ℝ) (ip : 0 < i) (iu : i < 1) (jp : 0 < j) (ju : j < 1) :
      R p i-R p j=(j-i)*(p^2*(1-i)*(1-j)-(1-p)^2*i*j)/(i*j*(1-i)*(1-j)) := by
    dsimp only [R]; field_simp [(sub_pos.mpr iu).ne',(sub_pos.mpr ju).ne']; ring
  have swap p : R p x-R p y=(y-x)*K p/(x*y*(1-x)*(1-y)) := delta p x y xp xu yp yu
  have denom := mul_pos (mul_pos (mul_pos xp yp) (sub_pos.mpr xu)) (sub_pos.mpr yu)
  have low : R a x<R b x := by
    have eq : R b x-R a x=(b-a)*(a+b-2*x)/(x*(1-x)) := by
      dsimp only [R]; field_simp [(sub_pos.mpr xu).ne']; ring
    exact sub_pos.mp (eq ▸ div_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr mx))
      (mul_pos xp (sub_pos.mpr xu)))
  have high : R b y<R a y := by
    have eq : R a y-R b y=(b-a)*(2*y-(a+b))/(y*(1-y)) := by
      dsimp only [R]; field_simp [(sub_pos.mpr yu).ne']; ring
    exact sub_pos.mp (eq ▸ div_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr my))
      (mul_pos yp (sub_pos.mpr yu)))
  have equiv : (R a x<R a y ∧ R b y<R b x) ↔ K a<0 ∧ 0<K b := by
    have hp := sub_pos.mpr xy; constructor
    · rintro ⟨l,r⟩; constructor
      · by_contra! n; have h := div_nonneg (mul_nonneg hp.le n) denom.le
        linarith only [swap a,l,h]
      · by_contra! n; have h := div_nonpos_of_nonpos_of_nonneg
                         (mul_nonpos_of_nonneg_of_nonpos hp.le n) denom.le
        linarith only [swap b,r,h]
    · rintro ⟨l,r⟩; constructor
      · exact sub_neg.mp ((swap a) ▸ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp l) denom)
      · exact sub_pos.mp ((swap b) ▸ div_pos (mul_pos hp r) denom)
  rw [←equiv]; constructor
  · rintro ⟨t,ti,all⟩; have hx := all x ⟨xp,xu⟩ (Or.inl le_rfl)
    have hy := all y ⟨yp,yu⟩ (Or.inr le_rfl); rw [max_eq_right low.le] at hx
    rw [max_eq_left high.le] at hy; constructor
    · by_contra! no; nlinarith only [(max_lt_iff.mp hy).1,mul_nonneg ti.1.le (sub_nonneg.mpr no)]
    · by_contra! no; nlinarith only [(max_lt_iff.mp hx).2,
        mul_nonneg (sub_nonneg.mpr ti.2.le) (sub_nonneg.mpr no)]
  · rintro ⟨ax,by'⟩; let u := R b x-R a x; let v := R a y-R b y
    have up := sub_pos.mpr low; have vp := sub_pos.mpr high; change 0<u at up; change 0<v at vp
    let t := v/(u+v); have d := add_pos up vp; have tp : 0<t := div_pos vp d
    have tu : t<1 := (div_lt_one d).mpr (by linarith only [up]); refine ⟨t,⟨tp,tu⟩,?_⟩
    let m := t*R a x+(1-t)*R a y
    have eq : t*R b x+(1-t)*R b y=m := by
      have e := div_mul_cancel₀ v d.ne'; change t*(u+v)=v at e; dsimp only [u,v] at e
      dsimp only [m]; linear_combination e
    change ∀ z∈Ioo (0:ℝ) 1,z≤x ∨ y≤z → max m _<_
    rw [eq,max_self]; intro z zi side; rcases side with l|r
    · apply lt_of_lt_of_le _ (le_max_right ..)
      have one : m<R b x := by rw [←eq]; nlinarith only [mul_pos (sub_pos.mpr tu) (sub_pos.mpr by')]
      apply lt_of_lt_of_le one; apply sub_nonneg.mp; rw [delta _ _ _ zi.1 zi.2 xp xu]
      have xb : x<b := by linarith only [ab,mx]
      have zb := l.trans_lt xb
      have split : b^2*(1-z)*(1-x)-(1-b)^2*z*x=b*(1-z)*(b-x)+x*(1-b)*(b-z) := by ring
      rw [split]; apply div_nonneg (mul_nonneg (sub_nonneg.mpr l) _)
        (mul_nonneg (mul_nonneg (mul_nonneg zi.1.le xp.le) (sub_nonneg.mpr zi.2.le))
          (sub_nonneg.mpr xu.le))
      exact add_nonneg (mul_nonneg (mul_nonneg (bounds.1.trans ab.le) (sub_nonneg.mpr zi.2.le))
        (sub_nonneg.mpr xb.le)) (mul_nonneg (mul_nonneg xp.le (sub_nonneg.mpr bounds.2.2))
        (sub_nonneg.mpr zb.le))
    · apply lt_of_lt_of_le _ (le_max_left ..)
      have one : m<R a y := by dsimp only [m]; nlinarith only [mul_pos tp (sub_pos.mpr ax)]
      apply lt_of_lt_of_le one; apply sub_nonneg.mp; rw [delta _ _ _ zi.1 zi.2 yp yu]
      have ay : a<y := by linarith only [ab,my]
      have az := ay.trans_le r
      have split : a^2*(1-z)*(1-y)-(1-a)^2*z*y=a*(1-z)*(a-y)+y*(1-a)*(a-z) := by ring
      rw [split]; apply div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr r) _)
        (mul_nonneg (mul_nonneg (mul_nonneg zi.1.le yp.le) (sub_nonneg.mpr zi.2.le))
          (sub_nonneg.mpr yu.le))
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg bounds.1 (sub_nonneg.mpr zi.2.le))
        (sub_nonpos.mpr ay.le)) (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg yp.le
        (sub_nonneg.mpr (ab.le.trans bounds.2.2))) (sub_nonpos.mpr az.le))

end InformationTheory
