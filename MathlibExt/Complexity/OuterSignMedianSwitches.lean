/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Median risk beats mean risk in one bounded band of symmetric contamination.**
Each of three independent location errors has an independent fair sign. Its magnitude
is one except with probability $p$, when it is $R>1$. Under squared loss a median beats
the mean only above a critical outer radius, and then only between two interior rates.
At the critical radius the two risks merely touch. The critical contamination rate
is independent of the outer radius.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, encodes the majority of an odd sign panel. The
two risk switches for a three-sample location estimate under symmetric outer contamination are
proved here. -/
theorem outer_sign_median_switches (R : ℝ) (big : 1 < R) :
    let mean := fun p : ℝ => ((1-p)+p*R^2)/3
    let med := fun p : ℝ => 1+(R^2-1)*(2*((p/2)^3+3*(p/2)^2*(1-p/2)))
    let B := fun p : ℝ => 2*p-9*p^2+3*p^3; let z := 1-sqrt 7/3
    let c := 4/(R^2-1)
    z∈Ioo (0:ℝ) 1 ∧ (∀ p∈Icc (0:ℝ) 1,med p<mean p ↔ c<B p) ∧
      (B z≤c → ∀ p∈Icc (0:ℝ) 1,mean p≤med p) ∧
      (B z=c → ∀ p∈Icc (0:ℝ) 1,mean p=med p ↔ p=z) ∧
      (c<B z → ∃ l∈Ioo (0:ℝ) z,∃ u∈Ioo z 1,∀ p∈Icc (0:ℝ) 1,
        (med p<mean p ↔ p∈Ioo l u) ∧ (med p=mean p ↔ p=l ∨ p=u)) := by
  intro mean med B z c
  have root := sq_sqrt (by norm_num : (0:ℝ)≤7); have pr := sqrt_pos.mpr (by norm_num : (0:ℝ)<7)
  have hz : z∈Ioo (0:ℝ) 1 := by
    have lt : sqrt 7<3 := by nlinarith only [root,pr,sq_nonneg (sqrt 7-3)]
    dsimp only [z]; constructor <;> linarith only [lt,pr]
  have rad : 0<R^2-1 := by nlinarith only [mul_pos (sub_pos.mpr big) (by linarith : 0<R+1)]
  have pc : 0<c := div_pos (by norm_num) rad; have exactC : c*(R^2-1)=4 := div_mul_cancel₀ _ rad.ne'
  have gap p : 6*(mean p-med p)=(B p-c)*(R^2-1) := by
    dsimp only [mean,med,B]; linear_combination exactC
  have wins p : med p<mean p ↔ c<B p := by
    have e := gap p; constructor
    · intro h; apply sub_pos.mp; apply (mul_pos_iff_of_pos_right rad).mp; rw [←e]; linarith only [h]
    · intro h; have pos := mul_pos (sub_pos.mpr h) rad; linarith only [e,pos]
  have ties p : med p=mean p ↔ B p=c := by
    have e := gap p; constructor
    · intro h; have v : (B p-c)*(R^2-1)=0 := by rw [←e,h]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right rad.ne')
    · intro h; rw [h] at e; linarith only [e]
  have factor u : 2-18*u+9*u^2=9*(z-u)*(1+sqrt 7/3-u) := by dsimp only [z]; linear_combination root
  have deriv u : HasDerivAt B (2-18*u+9*u^2) u := by
    convert (((hasDerivAt_id u).const_mul 2).sub (((hasDerivAt_pow 2 u).const_mul 9))).add
      ((hasDerivAt_pow 3 u).const_mul 3) using 1
    · funext x; dsimp [B]
    · dsimp; ring
  have cont : Continuous B := continuous_iff_continuousAt.mpr fun u => (deriv u).continuousAt
  have up : StrictMonoOn B (Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [(deriv x).deriv,factor]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2)) (by linarith only [hx.2,hz.2,pr])
  have down : StrictAntiOn B (Icc z 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [(deriv x).deriv,factor]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hx.1))
      (by linarith only [hx.2,pr])
  have top p (hp : p∈Icc (0:ℝ) 1) : p≠z → B p<B z := by
    intro ne; rcases lt_or_gt_of_ne ne with l|r
    · exact up ⟨hp.1,l.le⟩ ⟨hz.1.le,le_rfl⟩ l
    · exact down ⟨le_rfl,hz.2.le⟩ ⟨r.le,hp.2⟩ r
  refine ⟨hz,fun p _ => wins p,?_,?_,?_⟩
  · intro h p hp; apply le_of_not_gt; rw [wins]; by_cases e : p=z
    · simpa only [e,not_lt] using h
    · exact not_lt.mpr ((top p hp e).le.trans h)
  · intro h p hp; rw [eq_comm,ties,←h]; exact ⟨fun e => by_contra fun ne => (top p hp ne).ne e,
      fun e => e ▸ rfl⟩
  · intro h; obtain ⟨l,hl,el⟩ := intermediate_value_Icc hz.1.le cont.continuousOn
      (show c∈Icc (B 0) (B z) by constructor <;> first | exact h.le | simpa [B] using pc.le)
    obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' hz.2.le cont.continuousOn
      (show c∈Icc (B 1) (B z) by
        constructor <;> first | exact h.le | norm_num [B]; linarith only [pc])
    have hlz : l<z := lt_of_le_of_ne hl.2 (by rintro rfl; exact h.ne el.symm)
    have hzu : z<u := lt_of_le_of_ne hu.1 (by rintro rfl; exact h.ne eu.symm)
    refine ⟨l,⟨lt_of_le_of_ne hl.1 (by rintro rfl; norm_num [B] at el; linarith only [el,pc]),hlz⟩,
      u,⟨hzu,lt_of_le_of_ne hu.2 (by rintro rfl; norm_num [B] at eu; linarith only [eu,pc])⟩,?_⟩
    intro p hp; rw [wins,ties]; rcases le_total p z with lt|gt
    · have mem : p∈Icc (0:ℝ) z := ⟨hp.1,lt⟩; rw [←el,up.lt_iff_lt hl mem,up.eq_iff_eq mem hl]
      simp [Set.mem_Ioo,lt_of_le_of_lt lt hzu,(lt_of_le_of_lt lt hzu).ne]
    · have mem : p∈Icc z 1 := ⟨gt,hp.2⟩; rw [←eu,down.lt_iff_gt hu mem,down.eq_iff_eq mem hu]
      simp [Set.mem_Ioo,lt_of_lt_of_le hlz gt,(lt_of_lt_of_le hlz gt).ne',eq_comm]

end MathlibExt.Probability
