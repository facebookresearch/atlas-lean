/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **Critical weights and flat stationary points of a Gaussian pair have explicit locations.**
Take unnormalized Gaussians centered at $-a,a$ with $a>0$, common variance $v>0$, and
positive weights in ratio $w$ (right to left). A point $x$ is stationary precisely when
$-a<x<a$ and $w=(a+x)\exp(-2ax/v)/(a-x)$. There the second derivative divided by the
density equals $(a^2-x^2-v)/v^2$. In particular the stationary point is degenerate exactly
at $x^2=a^2-v$, with the stated weight ratio; none exists if $a^2<v$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. The
exact weight ratio for stationarity at each point and the criterion for a degenerate stationary
point in a two-component mixture with arbitrary positive weights are proved here. -/
theorem two_gaussian_critical_odds (a v w : ℝ) (sep : 0 < a) (var : 0 < v) (weight : 0 < w) :
    let k := fun m x => exp (-((x-m)^2)/(2*v))
    let f := fun x => k (-a) x+w*k a x
    let odds := fun x => (a+x)/(a-x)*exp (-2*a*x/v)
    (∀ x,deriv f x=0 ↔ x∈Set.Ioo (-a) a ∧ w=odds x) ∧
      (∀ x,deriv f x=0 → deriv (deriv f) x/f x=(a^2-x^2-v)/v^2) ∧
      (∀ x,deriv f x=0 ∧ deriv (deriv f) x=0 ↔
        x∈Set.Ioo (-a) a ∧ w=odds x ∧ x^2=a^2-v) := by
  classical
  intro k f odds
  let D := fun m x => ((m-x)/v)*k m x
  let C := fun m x => (((m-x)^2-v)/v^2)*k m x
  have dk m x : HasDerivAt (k m) (D m x) x := by
    have arg : HasDerivAt (fun y : ℝ => -((y-m)^2)/(2*v)) ((m-x)/v) x := by
      convert ((((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2*v)) using 1 <;>
        first | rfl | (dsimp; ring)
    simpa only [D,k,mul_comm] using arg.exp
  have dd m x : HasDerivAt (D m) (C m x) x := by
    dsimp only [D,C]
    convert ((((hasDerivAt_const x m).sub (hasDerivAt_id x)).div_const v).mul (dk m x)) using 1 <;>
      first | rfl | (dsimp [D]; field_simp; ring)
  have first x : deriv f x=D (-a) x+w*D a x := ((dk (-a) x).add ((dk a x).const_mul w)).deriv
  have second x : deriv (deriv f) x=C (-a) x+w*C a x := by
    rw [funext first]; exact ((dd (-a) x).add ((dd a x).const_mul w)).deriv
  have eq x : deriv f x=0 ↔ w*k a x*(a-x)=k (-a) x*(a+x) := by
    rw [first]; dsimp only [D]; field_simp [var.ne']; constructor <;> intro h <;> linarith only [h]
  have pos x : 0<f x := add_pos (exp_pos _) (mul_pos weight (exp_pos _))
  have ratio x : k a x*exp (-2*a*x/v)=k (-a) x := by dsimp only [k]; rw [←exp_add]; congr 1; ring
  have stat x : deriv f x=0 ↔ x∈Set.Ioo (-a) a ∧ w=odds x := by
    rw [eq]; constructor
    · intro h
      have bar : x∈Set.Ioo (-a) a := by
        have pp : 0<w*k a x := mul_pos weight (exp_pos _)
        have pm : 0<k (-a) x := exp_pos _
        constructor
        · by_contra! le; have n := mul_nonpos_of_nonneg_of_nonpos pm.le (by linarith : a+x≤0)
          have p := mul_pos pp (by linarith : 0<a-x); linarith only [h,n,p]
        · by_contra! le; have n := mul_nonpos_of_nonneg_of_nonpos pp.le (sub_nonpos.mpr le)
          have p := mul_pos pm (by linarith : 0<a+x); linarith only [h,n,p]
      refine ⟨bar,?_⟩; dsimp only [odds]; rw [←ratio x] at h
      let g := exp (-2*a*x/v)
      change w*k a x*(a-x)=k a x*g*(a+x) at h
      change w=(a+x)/(a-x)*g; rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr bar.2).ne']
      apply mul_right_cancel₀ (show k a x≠0 from (exp_pos _).ne'); linear_combination h
    · rintro ⟨bar,rfl⟩; dsimp only [odds]; rw [←ratio x]; field_simp [(sub_pos.mpr bar.2).ne']
  have curv x (h : deriv f x=0) : deriv (deriv f) x/f x=(a^2-x^2-v)/v^2 := by
    have balance := (eq x).mp h; apply (div_eq_div_iff (pos x).ne' (pow_ne_zero _ var.ne')).mpr
    rw [second]; dsimp only [C,f]; field_simp [var.ne']
    linear_combination (-2*x)*balance
  refine ⟨stat,curv,?_⟩; intro x; constructor
  · rintro ⟨dx,dxx⟩; obtain ⟨bar,rwgt⟩ := (stat x).mp dx; refine ⟨bar,rwgt,?_⟩
    have v0 := curv x dx; rw [dxx,zero_div] at v0; field_simp at v0; linarith only [v0]
  · rintro ⟨bar,rwgt,id⟩; have dx := (stat x).mpr ⟨bar,rwgt⟩; refine ⟨dx,?_⟩
    have v0 := curv x dx; rw [id] at v0
    apply (div_eq_zero_iff.mp (show deriv (deriv f) x/f x=0 by rw [v0]; ring)).resolve_right
      (pos x).ne'

end MathlibExt.Probability
