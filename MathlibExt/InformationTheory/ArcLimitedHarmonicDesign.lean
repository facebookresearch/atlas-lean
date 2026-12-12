/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Set Real

/-- **A three-phase harmonic design stops expanding once its available arc reaches $4\pi/3$.**
Fit a constant, cosine and sine from three ordered phases, with outer half-span $w$ and
middle offset $u$ from their midpoint. The absolute design volume is twice $\sin w$ times
$\cos u-\cos w$. If $0<w\le W<\pi$ and $|u|\le w$, its unique optimum has middle offset
zero and half-span $\min(W,2\pi/3)$. A short arc uses both ends; on a longer arc the
three equally spaced phases already maximize the volume, up to rotating the whole design.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear regression).
Proved here: the optimal three-row sampling geometry for first-harmonic regression on an arc.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem arc_limited_harmonic_design (W : ℝ) (hw : W ∈ Ioo 0 π) :
    let V := fun w u : ℝ => |(cos u-cos (-w))*(sin w-sin (-w))-
      (sin u-sin (-w))*(cos w-cos (-w))|
    let cut := 2*π/3; let m := min W cut
    0<m ∧ m≤W ∧ ∀ w∈Ioc (0:ℝ) W,∀ u : ℝ, |u|≤w →
      V w u=2*sin w*(cos u-cos w) ∧ V w u≤V m 0 ∧ (V w u=V m 0 ↔ w=m ∧ u=0) := by
  intro V cut m
  have cp : 0<cut := by dsimp only [cut]; positivity
  have cu : cut<π := by dsimp only [cut]; linarith only [pi_pos]
  have cv : cos cut= -1/2 := by
    dsimp only [cut]; rw [show 2*π/3=π-π/3 by ring,cos_pi_sub,cos_pi_div_three]; ring
  let F := fun x : ℝ => 2*sin x*(1-cos x)
  have der x : HasDerivAt F (2*(1-cos x)*(1+2*cos x)) x := by
    convert (((hasDerivAt_sin x).const_mul 2).mul ((hasDerivAt_cos x).const_sub 1)) using 1
    simp; nlinarith only [sin_sq_add_cos_sq x]
  have nz x (h : x∈Ioo (0:ℝ) π) : 0<1-cos x := by
    have c := strictAntiOn_cos (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,pi_pos.le⟩) ⟨h.1.le,h.2.le⟩ h.1
    rw [cos_zero] at c; linarith only [c]
  have inc : StrictMonoOn F (Icc 0 cut) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]
    have cmp := strictAntiOn_cos ⟨hx.1.le,(hx.2.trans cu).le⟩ ⟨cp.le,cu.le⟩ hx.2
    exact mul_pos (mul_pos (by norm_num) (nz x ⟨hx.1,hx.2.trans cu⟩)) (by linarith only [cmp,cv])
  have dec : StrictAntiOn F (Icc cut π) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]
    have cmp := strictAntiOn_cos ⟨cp.le,cu.le⟩ ⟨(cp.trans hx.1).le,hx.2.le⟩ hx.1
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (nz x ⟨cp.trans hx.1,hx.2⟩))
      (by linarith only [cmp,cv])
  have mp : 0<m := lt_min hw.1 cp; have mw : m≤W := min_le_left _ _
  have form w (e : w∈Ioc (0:ℝ) W) u (h : |u|≤w) : V w u=2*sin w*(cos u-cos w) := by
    have wc := e.2.trans_lt hw.2
    have sw := sin_pos_of_pos_of_lt_pi e.1 wc
    have c := strictAntiOn_cos.antitoneOn ⟨abs_nonneg u,h.trans wc.le⟩ ⟨e.1.le,wc.le⟩ h
    rw [cos_abs] at c; dsimp only [V]; rw [cos_neg,sin_neg,sub_self,mul_zero,sub_zero,
      show sin w- -sin w=2*sin w by ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr c) (by positivity))]; ring
  refine ⟨mp,mw,?_⟩; intro w ew u eu
  have sw := sin_pos_of_pos_of_lt_pi ew.1 (ew.2.trans_lt hw.2)
  have mid : V m 0=F m := by rw [form m ⟨mp,mw⟩ 0 (by simpa using mp.le),cos_zero]
  have upper : V w u≤F w := by
    rw [form w ew u eu]; dsimp only [F]
    nlinarith only [mul_nonneg sw.le (sub_nonneg.mpr (cos_le_one u))]
  have span : F w≤F m ∧ (F w=F m ↔ w=m) := by
    by_cases e : w≤cut
    · have r : w≤m := le_min ew.2 e; have wm : m≤cut := min_le_right _ _
      exact ⟨inc.monotoneOn ⟨ew.1.le,e⟩ ⟨mp.le,wm⟩ r,inc.injOn.eq_iff ⟨ew.1.le,e⟩ ⟨mp.le,wm⟩⟩
    · have r := lt_of_not_ge e; have me : m=cut := min_eq_right (r.le.trans ew.2); rw [me]
      have s := dec ⟨le_rfl,cu.le⟩ ⟨r.le,(ew.2.trans_lt hw.2).le⟩ r
      exact ⟨s.le,iff_of_false s.ne r.ne'⟩
  refine ⟨form w ew u eu,mid ▸ upper.trans span.1,⟨?_,?_⟩⟩
  · intro eq; rw [mid] at eq; have we := span.2.mp (le_antisymm span.1 (eq ▸ upper))
    have same : V w u=F w := we ▸ eq; rw [form w ew u eu] at same
    change 2*sin w*(cos u-cos w)=2*sin w*(1-cos w) at same
    have c : cos u=1 := by
      linarith only [(mul_right_inj' (mul_pos (by norm_num : (0:ℝ)<2) sw).ne').mp same]
    have ah := strictAntiOn_cos.injOn ⟨abs_nonneg u,eu.trans (ew.2.trans_lt hw.2).le⟩
      (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,pi_pos.le⟩) (by rw [cos_abs,cos_zero]; exact c)
    exact ⟨we,abs_eq_zero.mp ah⟩
  · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
