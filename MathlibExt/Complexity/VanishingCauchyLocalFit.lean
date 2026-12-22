/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Filter Set Topology

/-- **A vanishing contamination fraction has a sharp threshold for a remote Cauchy fit.**
Take Cauchy location loss at two data values zero and $L$, with mass $c/L$ on the
outlier. For $0<c<2$, at large separations the loss increases strictly throughout
the remote half of the gap. For $c\ge2$ it has a local minimum strictly between $L-1$
and $L$ whose loss is worse than that at zero. Thus even as the contamination tends
to zero, a locally chosen fit can escape to arbitrarily large distance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, defines finite sampling averages. The
vanishing-contamination threshold for a Cauchy location fit is proved here. -/
theorem vanishing_cauchy_local_fit (c : ℝ) (pc : 0 < c) :
    let Q := fun L x : ℝ => (1-c/L)*log (1+x^2)+(c/L)*log (1+(x-L)^2)
    (c<2 → ∀ᶠ L : ℝ in atTop,StrictMonoOn (Q L) (Icc (L/2) L)) ∧
      (2≤c → ∀ᶠ L : ℝ in atTop,∃ x∈Ioo (L-1) L,IsLocalMin (Q L) x ∧ Q L 0<Q L x) := by
  intro Q; let s := fun x : ℝ => x/(1+x^2)
  have deriv L x : HasDerivAt (Q L) (2*((1-c/L)*s x+(c/L)*s (x-L))) x := by
    have base := (((hasDerivAt_pow 2 x).const_add 1).log (by dsimp; positivity)).const_mul (1-c/L)
    have shift := ((hasDerivAt_pow 2 (x-L)).comp x ((hasDerivAt_id x).sub_const L)).const_add 1
    have h := base.add ((shift.log (by dsimp; positivity)).const_mul (c/L))
    convert h using 1
    · funext y; dsimp only [Q,id_eq,Function.comp_apply,Pi.add_apply]
    · dsimp only [s,id_eq,Function.comp_apply,Pi.add_apply]; ring
  have pos (x : ℝ) : 0<1+x^2 := by positivity
  have low x : -(1/2)≤s x := by apply (le_div_iff₀ (pos x)).mpr; nlinarith only [sq_nonneg (x+1)]
  have dec x y (px : 1≤x) (xy : x≤y) : s y≤s x := by
    apply (div_le_div_iff₀ (pos y) (pos x)).mpr
    have ge : 1≤x*y := one_le_mul_of_one_le_of_one_le px (px.trans xy)
    nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr ge)]
  constructor
  · intro sm; filter_upwards [eventually_gt_atTop (max (max 4 c) (3*c/(2-c)))] with L large
    have l4 := (le_max_left 4 c).trans_lt ((le_max_left ..).trans_lt large)
    have lc := (le_max_right 4 c).trans_lt ((le_max_left ..).trans_lt large)
    have big := (div_lt_iff₀ (sub_pos.mpr sm)).mp ((le_max_right ..).trans_lt large)
    have pL : 0<L := by linarith
    have p := div_pos pc pL
    have q := sub_pos.mpr ((div_lt_one pL).mpr lc)
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x _ => (deriv L x).continuousAt.continuousWithinAt)
    intro x hx; have iv := interior_subset hx; rw [(deriv L x).deriv]
    have m := mul_le_mul_of_nonneg_left (dec x L (by linarith only [iv.1,l4]) iv.2) q.le
    have n := mul_le_mul_of_nonneg_left (low (x-L)) p.le
    have test : c/L/2<(1-c/L)*s L := by
      dsimp only [s]; field_simp [pL.ne', (pos L).ne']
      nlinarith only [mul_pos pL (sub_pos.mpr big),mul_pos pc (show 0<L-1 by linarith)]
    linarith only [m,n,test]
  · intro big; filter_upwards [eventually_gt_atTop (max 4 (4*c))] with L large
    have l4 := (le_max_left ..).trans_lt large; have lc := (le_max_right ..).trans_lt large
    have pL : 0<L := by linarith
    have p := div_pos pc pL
    have q : 0<1-c/L := sub_pos.mpr ((div_lt_one pL).mpr (by linarith))
    have l : L-1<L := by linarith
    have d1 := deriv L (L-1); have d2 := deriv L L
    have neg : 2*((1-c/L)*s (L-1)+(c/L)*s ((L-1)-L))<0 := by
      have a : s (L-1)<1/(L-1) := by
        apply (div_lt_div_iff₀ (pos _) (by linarith : 0<L-1)).mpr; nlinarith only [sq_nonneg (L-1)]
      have b : (1-c/L)*(1/(L-1))<c/L/2 := by
        have gap : 0<L-1 := by linarith only [l4]
        apply (mul_lt_mul_iff_right₀ (mul_pos pL gap)).mp
        field_simp [pL.ne',gap.ne']; nlinarith only [mul_nonneg pL.le (sub_nonneg.mpr big),pc]
      rw [show (L-1)-L= -1 by ring,show s (-1)= -1/2 by norm_num [s]]
      linarith only [mul_lt_mul_of_pos_left a q,b]
    have positive : 0<2*((1-c/L)*s L+(c/L)*s (L-L)) := by
      rw [sub_self,show s 0=0 by norm_num [s],mul_zero,add_zero]; dsimp only [s]; positivity
    obtain ⟨x,hx,min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l.le)
      (fun x _ => (deriv L x).continuousAt.continuousWithinAt)
    have inter : x∈Ioo (L-1) L := by
      refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
      · intro eq; subst x; have slope := (hasDerivAt_iff_tendsto_slope_left_right.mp d1).2
        have non := slope.eventually_lt_const neg
        have inside : ∀ᶠ y in 𝓝[>] (L-1), L-1<y := self_mem_nhdsWithin
        obtain ⟨y,hy,close,ad⟩ :=
          (inside.and (((eventually_lt_nhds l).filter_mono nhdsWithin_le_nhds).and non)).exists
        change L-1<y at hy; rw [slope_def_field] at ad
        have worse := min (show y∈Icc (L-1) L from ⟨hy.le,close.le⟩)
        exact (not_lt.mpr (div_nonneg (sub_nonneg.mpr worse) (sub_pos.mpr hy).le)) ad
      · intro eq; subst x; have slope := (hasDerivAt_iff_tendsto_slope_left_right.mp d2).1
        have non := slope.eventually_const_lt positive
        have inside : ∀ᶠ y in 𝓝[<] L, y<L := self_mem_nhdsWithin
        obtain ⟨y,hy,close,ad⟩ :=
          (inside.and (((eventually_gt_nhds l).filter_mono nhdsWithin_le_nhds).and non)).exists
        change y<L at hy; rw [slope_def_field] at ad
        have worse := min (show y∈Icc (L-1) L from ⟨close.le,hy.le⟩)
        exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr worse) (sub_neg.mpr hy).le)) ad
    refine ⟨x,inter,min.isLocalMin (Icc_mem_nhds inter.1 inter.2),?_⟩
    have x1 : 1+x^2≥L := by nlinarith only [inter.1,l4,sq_nonneg (x-1)]
    have L3 : 1+L^2≤L^3 := by
      nlinarith only [mul_nonneg (show 0≤L-2 by linarith) (sq_nonneg L),sq_nonneg (L-1),l4]
    have log1 := log_le_log pL x1; have log2 := log_le_log (pos L) L3; rw [log_pow] at log2
    have comp : 3*(c/L)<1-c/L := by
      have e := div_mul_cancel₀ c pL.ne'; by_contra! bad
      nlinarith only [lc,e,mul_nonneg pL.le (sub_nonneg.mpr bad)]
    have posLog := log_pos (show 1<L by linarith)
    have other := log_nonneg (show 1≤1+(x-L)^2 by linarith only [sq_nonneg (x-L)])
    dsimp only [Q]; simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      add_zero,log_one,mul_zero,zero_add,zero_sub,even_two.neg_pow]
    nlinarith only [mul_le_mul_of_nonneg_left log1 q.le,mul_le_mul_of_nonneg_left log2 p.le,
      mul_lt_mul_of_pos_right comp posLog,mul_nonneg p.le other]

end MathlibExt.Probability
