/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A centered two-precision Gaussian mixture has a sharp central-odds concavity threshold.**
With precisions $b$ and $b+d$ and positive central height ratio $k$ of the narrower
component to the broader, the density has just one mode at zero. Nevertheless its log
can have positive curvature. The criterion below locates the critical narrow-component
odds. At equality a nonzero position has zero curvature; beyond it a nonzero position
has positive curvature. The shape depends on the precision ratio, not the length unit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the Gaussian density. The centered
two-precision curvature threshold is proved here. -/
theorem gaussian_scale_mix_curvature (b d k : ℝ) (pb : 0 < b) (pd : 0 < d) (pk : 0 < k) :
    let w := b/d; let c := 1+w-sqrt (1+w+w^2)
    let B := fun u : ℝ => log (u/(1-u))+(w+u)/(2*u*(1-u))
    let L := fun x : ℝ => -b*x^2/2+log (1+k*exp (-d*x^2/2))
    let C := fun x : ℝ => deriv (deriv L) x
    0<c ∧ c<1 ∧ (∀ x>0,deriv L x<0) ∧ ((∀ x : ℝ,C x≤0) ↔ log k≤B c) ∧
      (B c≤log k → ∃ x>0,(C x=0 ↔ B c=log k) ∧ (0<C x ↔ B c<log k)) := by
  intro w c B L C; have pw : 0<w := div_pos pb pd; let z := sqrt (1+w+w^2)
  have sz : z^2=1+w+w^2 := sq_sqrt (by positivity); have pz : 0<z := sqrt_pos.mpr (by positivity)
  have pc : 0<c := by
    change 0<1+w-z; by_contra! no
    have gap := mul_nonneg (show 0≤z-(1+w) by linarith only [no]) (show 0≤z+(1+w) by positivity)
    nlinarith only [gap,sz,pw]
  have cl : c<1 := by
    change 1+w-z<1; by_contra! no
    nlinarith only [sz,pw,mul_nonneg (by linarith only [no] : 0≤w-z) (add_nonneg pw.le pz.le)]
  have Bd u (hu : u∈Ioo (0:ℝ) 1) : deriv B u=(u-c)*(1+w+z-u)/(2*u^2*(1-u)^2) := by
    have a := hasDerivAt_id u; have e := (hasDerivAt_const u (1:ℝ)).sub a
    have p := sub_pos.mpr hu.2; have odds := div_pos hu.1 p
    have l := (a.div e p.ne').log odds.ne'
    have v := (a.const_add w).div ((a.const_mul 2).mul e)
      (mul_pos (mul_pos (by norm_num) hu.1) p).ne'
    have den : 0<u/(1-u) := div_pos hu.1 p
    rw [show deriv B u=_ from (l.add v).deriv]
    dsimp only [id_eq,Pi.sub_apply,Pi.mul_apply,Pi.div_apply]
    change _=(u-(1+w-z))*(1+w+z-u)/(2*u^2*(1-u)^2)
    have factor : (u-(1+w-z))*(1+w+z-u)=2*u-u^2-w+2*w*u := by linear_combination sz
    rw [factor]; field_simp [hu.1.ne',p.ne',den.ne']; ring
  have cont (s : Set ℝ) (ok : s⊆Ioo (0:ℝ) 1) : ContinuousOn B s := by
    intro u h; have a := (ok h).1; have b := sub_pos.mpr (ok h).2; have o := div_pos a b
    dsimp only [B]; fun_prop (disch := positivity)
  have minimum u (hu : u∈Ioo (0:ℝ) 1) : B c≤B u := by
    rcases le_or_gt u c with h|h
    · have sub : Icc u c⊆Ioo (0:ℝ) 1 := fun v hv => ⟨hu.1.trans_le hv.1,hv.2.trans_lt cl⟩
      apply (strictAntiOn_of_deriv_neg (convex_Icc u c) (cont _ sub) _).antitoneOn
        ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
      intro v hv; rw [interior_Icc] at hv; have hh := sub (show v∈Icc u c from ⟨hv.1.le,hv.2.le⟩)
      rw [Bd v hh]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hv.2)
        (by linarith only [hh.2,pw,pz])) (by have a := hh.1; have b := sub_pos.mpr hh.2; positivity)
    · have sub : Icc c u⊆Ioo (0:ℝ) 1 := fun v hv => ⟨pc.trans_le hv.1,hv.2.trans_lt hu.2⟩
      apply (strictMonoOn_of_deriv_pos (convex_Icc c u) (cont _ sub) _).monotoneOn
        ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h.le
      intro v hv; rw [interior_Icc] at hv; have hh := sub (show v∈Icc c u from ⟨hv.1.le,hv.2.le⟩)
      rw [Bd v hh]; exact div_pos (mul_pos (sub_pos.mpr hv.1) (by linarith only [hh.2,pw,pz]))
        (by have a := hh.1; have b := sub_pos.mpr hh.2; positivity)
  let A := fun x : ℝ => k*exp (-d*x^2/2); let U := fun x => A x/(1+A x)
  have pA x : 0<A x := mul_pos pk (exp_pos _)
  have box x : U x∈Ioo (0:ℝ) 1 := ⟨div_pos (pA x) (by linarith [pA x]),
    (div_lt_one (by linarith [pA x])).mpr (by linarith)⟩
  have dA x : HasDerivAt A (-d*x*A x) x := by
    apply (((((hasDerivAt_pow 2 x).const_mul (-d)).div_const 2).exp).const_mul k).congr_deriv
    dsimp only [A]; ring
  have dU x : HasDerivAt U (-d*x*(U x*(1-U x))) x := by
    have den : 0<1+A x := by linarith only [pA x]
    apply ((dA x).div ((dA x).const_add 1) den.ne').congr_deriv
    dsimp only [U]; field_simp [den.ne']; ring
  have slope : deriv L=fun x => -b*x-d*x*U x := by
    funext x; have h := (((hasDerivAt_pow 2 x).const_mul (-b)).div_const 2).add
      (((dA x).const_add 1).log (show 1+A x≠0 by linarith only [pA x]))
    rw [show deriv L x=_ from h.deriv]; dsimp only [U]
    field_simp [show 1+A x≠0 by linarith only [pA x]]; ring
  have sign x : C x=2*d*(U x*(1-U x))*(log k-B (U x)) := by
    have h := ((hasDerivAt_id x).const_mul (-b)).sub (((hasDerivAt_id x).const_mul d).mul (dU x))
    dsimp only [C]; rw [slope,show deriv (fun t => -b*t-d*t*U t) x=_ from h.deriv]
    dsimp only [id_eq]
    have den : 0<1+A x := by linarith only [pA x]
    have o : U x/(1-U x)=A x := by dsimp only [U]; field_simp [den.ne']; ring
    have logA : log (A x)=log k+(-d*x^2/2) := by
      dsimp only [A]; rw [log_mul pk.ne' (exp_pos _).ne',log_exp]
    dsimp only [B]; rw [o,logA]
    have wd := div_mul_cancel₀ b pd.ne'; change w*d=b at wd
    field_simp [(box x).1.ne',(sub_pos.mpr (box x).2).ne']; linear_combination wd
  have reach (large : B c≤log k) : ∃ x>0,U x=c := by
    have gap : 0<log k-log (c/(1-c)) := by
      dsimp only [B] at large
      have p : 0<(w+c)/(2*c*(1-c)) := div_pos (add_pos pw pc)
        (mul_pos (mul_pos (by norm_num) pc) (sub_pos.mpr cl))
      linarith only [large,p]
    let x := sqrt (2*(log k-log (c/(1-c)))/d)
    have xx : x^2=2*(log k-log (c/(1-c)))/d := sq_sqrt (by positivity)
    refine ⟨x,sqrt_pos.mpr (by positivity),?_⟩
    have e : -d*x^2/2=log (c/(1-c))-log k := by rw [xx]; field_simp; ring
    have val : A x=c/(1-c) := by
      dsimp only [A]; rw [e,exp_sub,exp_log (div_pos pc (sub_pos.mpr cl)),exp_log pk]; field_simp
    dsimp only [U]; rw [val]; field_simp [(sub_pos.mpr cl).ne']; ring
  have plus x : 0<2*d*(U x*(1-U x)) := mul_pos (mul_pos (by norm_num) pd)
    (mul_pos (box x).1 (sub_pos.mpr (box x).2))
  have decreasing x (px : 0<x) : deriv L x<0 := by
    rw [slope]; nlinarith only [mul_pos pb px,mul_pos (mul_pos pd px) (box x).1]
  refine ⟨pc,cl,decreasing,⟨?_,?_⟩,?_⟩
  · intro all; by_contra! no; obtain ⟨x,_,eq⟩ := reach no.le
    exact (not_lt.mpr (all x)) (by rw [sign]; exact mul_pos (plus x) (sub_pos.mpr (eq ▸ no)))
  · intro h x; rw [sign]
    exact mul_nonpos_of_nonneg_of_nonpos (plus x).le (sub_nonpos.mpr (h.trans (minimum _ (box x))))
  · intro large; obtain ⟨x,h,eq⟩ := reach large
    have pos := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) pd) (mul_pos pc (sub_pos.mpr cl))
    refine ⟨x,h,?_,?_⟩ <;> rw [sign,eq]
    · rw [mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,eq_comm]
    · rw [mul_pos_iff_of_pos_left pos,sub_pos]

end MathlibExt.Probability
