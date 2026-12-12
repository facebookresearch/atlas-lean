/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open ProbabilityTheory MeasureTheory Real Set
open scoped NNReal

/-- **A Gaussian KL center balances the extreme variances until location uncertainty dominates.**
The target is normal with mean in $[-a,a]$ and variance in $[l,h]$, $0<l<h$. Among normal
proposals, the unique minimizer of worst forward KL divergence has mean zero and variance
$v_* = \max(l+a^2,(h-l)/(\log h-\log l))$. The worst target uses a farthest mean and one
of the two endpoint variances. At $v_*$ both variances are worst if $l+a^2$ does not exceed
the logarithmic mean; otherwise only $l$ is worst among the endpoints.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the Gaussian density convention. The
minimax forward-divergence Gaussian center and its variance transition are proved here. -/
theorem gaussian_rectangle_kl_center (a l h : ℝ) (pa : 0 ≤ a) (pl : 0 < l) (lh : l < h) :
    let K := fun (m s c v : ℝ) => (log v-log s+(s+(m-c)^2)/v-1)/2
    let R := fun c v => max (K (a+|c|) l 0 v) (K (a+|c|) h 0 v)
    let b := (h-l)/(log h-log l); let V := max b (l+a^2)
    (∀ m c : ℝ,∀ s v : ℝ,∀ ps : 0<s,0<v →
      (∫ x, (log v-log s+(x-c)^2/v-(x-m)^2/s)/2 ∂gaussianReal m ⟨s,ps.le⟩)=K m s c v) ∧
      l<b ∧ b<h ∧ ∀ c v : ℝ,0<v →
      IsGreatest {d | ∃ m∈Icc (-a) a,∃ s∈Icc l h,K m s c v=d} (R c v) ∧
      R 0 V≤R c v ∧ (R 0 V=R c v ↔ c=0 ∧ v=V) ∧
      (K a l 0 V=K a h 0 V ↔ l+a^2≤b) := by
  intro K R b V
  have ph := pl.trans lh; have pd := sub_pos.mpr (log_lt_log pl lh)
  have eq : b*(log h-log l)=h-l := div_mul_cancel₀ _ pd.ne'
  have lower : l<b := by
    apply (lt_div_iff₀ pd).mpr
    have lt := log_lt_sub_one_of_pos (div_pos ph pl) (ne_of_gt ((one_lt_div pl).mpr lh))
    rw [log_div ph.ne' pl.ne'] at lt; have v := mul_lt_mul_of_pos_right lt pl
    field_simp [pl.ne'] at v; linarith only [v]
  have upper : b<h := by
    apply (div_lt_iff₀ pd).mpr
    have lt := log_lt_sub_one_of_pos (div_pos pl ph) (ne_of_lt ((div_lt_one ph).mpr lh))
    rw [log_div pl.ne' ph.ne'] at lt; have v := mul_lt_mul_of_pos_right lt ph
    field_simp [ph.ne'] at v; linarith only [v]
  have pb := pl.trans lower; have pV := pb.trans_le (le_max_left b (l+a^2))
  constructor
  · intro m c s v ps pv; let S : ℝ≥0 := ⟨s,ps.le⟩; let μ := gaussianReal m S
    let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gaussianReal m S))
    have int1 : Integrable (fun x : ℝ => x) μ := (memLp_id_gaussianReal 1).integrable (by norm_num)
    have int2 (u : ℝ) : Integrable (fun x : ℝ => (x-u)^2) μ := by
      have x0 : MemLp id 2 μ := memLp_id_gaussianReal 2
      have h := x0.sub (memLp_const u)
      exact h.integrable_sq
    have var := variance_eq_integral (X := id) (μ := μ) measurable_id.aemeasurable
    dsimp only [μ] at var; rw [variance_id_gaussianReal] at var
    simp only [integral_id_gaussianReal,id_eq] at var
    have mean : (∫ x : ℝ,x ∂μ)=m := integral_id_gaussianReal
    have shifted : (∫ x : ℝ,(x-c)^2 ∂μ)=s+(m-c)^2 := by
      have pt x : (x-c)^2=(x-m)^2+2*(m-c)*x+(c^2-m^2) := by ring
      have is : Integrable (fun x => (x-m)^2+2*(m-c)*x) μ := (int2 m).add (int1.const_mul _)
      conv_lhs => arg 2; ext x; rw [pt x]
      rw [integral_add is (integrable_const _),integral_add (int2 m) (int1.const_mul _),
        integral_const_mul,mean,integral_const];
      simp only [probReal_univ,one_smul]
      rw [show (∫ x : ℝ,(x-m)^2 ∂μ)=s from var.symm]; ring
    change (∫ x : ℝ, (log v-log s+(x-c)^2/v-(x-m)^2/s)/2 ∂μ)=_
    have is : Integrable (fun x => log v-log s+(x-c)^2/v) μ :=
      (integrable_const _).add ((int2 c).div_const v)
    rw [integral_div,integral_sub is ((int2 m).div_const s),
      integral_add (integrable_const _) ((int2 c).div_const v),
      integral_const,integral_div,integral_div,shifted,
      show (∫ x : ℝ,(x-m)^2 ∂μ)=s from var.symm,div_self ps.ne']
    simp [K]
  · refine ⟨lower,upper,?_⟩; intro c v pv
    let A := fun t => K a l 0 t; let B := fun t => K a h 0 t
    have at0 t : R 0 t=max (A t) (B t) := by simp [R,A,B]
    have branch t (pt : 0<t) : (A t-B t)*(2*t)=(t-b)*(log h-log l) := by
      dsimp only [A,B,K]; field_simp [pt.ne']; linear_combination eq
    have below t (pt : 0<t) (le : t≤b) : R 0 t=B t := by
      rw [at0,max_eq_right]; have e := branch t pt
      by_contra! z; nlinarith only [e,mul_pos (sub_pos.mpr z) (by linarith only [pt] : 0<2*t),
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) pd.le]
    have above t (le : b≤t) : R 0 t=A t := by
      rw [at0,max_eq_left]; have e := branch t (pb.trans_le le)
      by_contra! z
      nlinarith only [e,mul_neg_of_neg_of_pos (sub_neg.mpr z) (by linarith only [pb,le] : 0<2*t),
        mul_nonneg (sub_nonneg.mpr le) pd.le]
    have atD s t (pt : 0<t) : HasDerivAt (fun v => K a s 0 v) ((t-(s+a^2))/(2*t^2)) t := by
      have e := ((((hasDerivAt_log pt.ne').sub_const (log s)).add
        ((hasDerivAt_const t (s+a^2)).div (hasDerivAt_id t) pt.ne')).sub_const 1).div_const 2
      convert e using 1 <;> first | (ext z; simp [K]) | (simp; field_simp [pt.ne']; ring)
    have down s (ps : 0<s) : StrictAntiOn (fun v => K a s 0 v) (Ioc 0 (s+a^2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc ..)
        (fun t ht => (atD s t ht.1).continuousAt.continuousWithinAt)
      intro t ht; rw [interior_Ioc] at ht; have pt := ht.1; rw [(atD s t pt).deriv]
      exact div_neg_of_neg_of_pos (sub_neg.mpr ht.2) (by positivity)
    have up s (ps : 0<s) : StrictMonoOn (fun v => K a s 0 v) (Ici (s+a^2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
        (fun t ht => (atD s t
          (by linarith only [show s+a^2≤t from ht,ps,sq_nonneg a])).continuousAt.continuousWithinAt)
      intro t ht; rw [interior_Ici] at ht; have pt : 0<t := by
        linarith only [show s+a^2<t from ht,ps,sq_nonneg a]
      rw [(atD s t pt).deriv]; exact div_pos (sub_pos.mpr ht) (by positivity)
    have rb := above V (le_max_left ..)
    have compare t (pt : 0<t) (ne : t≠V) : R 0 V<R 0 t := by
      by_cases le : b≤t
      · rw [above t le,rb]; by_cases h : b≤l+a^2
        · rw [show V=l+a^2 from max_eq_right h] at ne ⊢; rcases lt_or_gt_of_ne ne with lt|gt
          · exact down l pl ⟨pt,lt.le⟩ ⟨by positivity,le_rfl⟩ lt
          · exact up l pl le_rfl gt.le gt
        · rw [show V=b from max_eq_left (le_of_not_ge h)] at ne ⊢
          exact up l pl (le_of_not_ge h) ((le_of_not_ge h).trans le) (le.lt_of_ne ne.symm)
      · have tb := lt_of_not_ge le
        have h1 : R 0 b<R 0 t := by
          rw [below b pb le_rfl,below t pt tb.le]
          exact down h ph ⟨pt,by linarith only [tb,upper,sq_nonneg a]⟩
            ⟨pb,by linarith only [upper,sq_nonneg a]⟩ tb
        apply lt_of_le_of_lt _ h1; rw [above b le_rfl,rb]; by_cases h : b≤l+a^2
        · rw [show V=l+a^2 from max_eq_right h]
          exact (down l pl).antitoneOn ⟨pb,h⟩ ⟨by positivity,le_rfl⟩ h
        · rw [show V=b from max_eq_left (le_of_not_ge h)]
    have strict : R 0 v≤R c v := by
      dsimp only [R,K]; simp only [abs_zero,add_zero,sub_zero]
      apply max_le_max <;> gcongr <;> linarith only [abs_nonneg c,pa]
    have sdiff : c≠0 → R 0 v<R c v := by
      intro ne; have hpos := abs_pos.mpr ne; dsimp only [R,K]
      simp only [abs_zero,add_zero,sub_zero]
      apply max_lt_max <;> gcongr <;> nlinarith only [hpos,sq_pos_of_pos hpos,mul_nonneg pa hpos.le]
    have base : R 0 V≤R 0 v := by
      by_cases e : v=V
      · rw [e]
      · exact (compare v pv e).le
    refine ⟨?_,base.trans strict,⟨?_,?_⟩,?_⟩
    · let x := if 0≤c then -a else a
      have far : (x-c)^2=(a+|c|)^2 := by
        dsimp [x]; split <;> rename_i h <;>
          first | (rw [abs_of_nonneg h]; ring) | (rw [abs_of_neg (lt_of_not_ge h)]; ring)
      have endp s : K x s c v=K (a+|c|) s 0 v := by dsimp [K]; rw [sub_zero,far]
      have largest s (hs : s∈Icc l h) : K (a+|c|) s 0 v≤R c v := by
        have cv : ConvexOn ℝ (Icc l h) (fun y => -log y) :=
          ((strictConcaveOn_log_Ioi.concaveOn.neg).subset
            (fun _ h => pl.trans_le h.1) (convex_Icc ..))
        let t := (s-l)/(h-l)
        have nn : 0≤t := div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr lh).le
        have lt : t≤1 := (div_le_one (sub_pos.mpr lh)).mpr (sub_le_sub_right hs.2 _)
        have e : (1-t)*l+t*h=s := by
          have z := div_mul_cancel₀ (s-l) (sub_pos.mpr lh).ne'; dsimp only [t]; linarith only [z]
        have z := cv.2 (left_mem_Icc.mpr lh.le) (right_mem_Icc.mpr lh.le) (sub_nonneg.mpr lt) nn
          (show 1-t+t=1 by ring)
        simp only [smul_eq_mul,e] at z
        have x := le_max_left (K (a+|c|) l 0 v) (K (a+|c|) h 0 v)
        have y := le_max_right (K (a+|c|) l 0 v) (K (a+|c|) h 0 v)
        let z0 := a+|c|
        have exactGap : K z0 s 0 v-((1-t)*K z0 l 0 v+t*K z0 h 0 v)=
            (-log s-((1-t)*(-log l)+t*(-log h)))/2 := by
          dsimp only [K]; linear_combination -(1/(2*v))*e
        change K z0 s 0 v≤max (K z0 l 0 v) (K z0 h 0 v)
        have ch : K z0 s 0 v≤(1-t)*K z0 l 0 v+t*K z0 h 0 v := by linarith only [exactGap,z]
        apply ch.trans; linarith only [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr lt),
          mul_le_mul_of_nonneg_left y nn]
      refine ⟨?_,?_⟩
      · have mem : x∈Icc (-a) a := by dsimp [x]; split <;> constructor <;> linarith only [pa]
        rcases le_total (K x l c v) (K x h c v) with e|e
        · exact ⟨x,mem,h,right_mem_Icc.mpr lh.le,by
            rw [endp,endp] at e; exact (endp h).trans (max_eq_right e).symm⟩
        · exact ⟨x,mem,l,left_mem_Icc.mpr lh.le,by
            rw [endp,endp] at e; exact (endp l).trans (max_eq_left e).symm⟩
      · rintro _ ⟨m,hm,s,hs,rfl⟩; apply le_trans _ (largest s hs)
        have sq : (m-c)^2≤(a+|c|)^2 := sq_le_sq' (by linarith only [hm.1,le_abs_self c])
          (by linarith only [hm.2,neg_le_abs c])
        dsimp only [K]; rw [sub_zero]
        exact div_le_div_of_nonneg_right (sub_le_sub_right
          (add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right sq s) pv.le) _) _)
          (by norm_num)
    · intro e; by_cases vc : v=V
      · refine ⟨?_,vc⟩; by_contra ne; exact (sdiff ne).ne (by simpa [vc] using e)
      · exact False.elim ((compare v pv vc).not_ge (e ▸ strict))
    · rintro ⟨rfl,rfl⟩; rfl
    · change A V=B V ↔ _; rw [←sub_eq_zero]; have e := branch V pV; constructor
      · intro zero; rw [zero,zero_mul] at e
        have z := (mul_eq_zero.mp e.symm).resolve_right pd.ne'
        exact (le_max_right b (l+a^2)).trans_eq (sub_eq_zero.mp z)
      · intro le; rw [show V=b from max_eq_left le] at e ⊢; rw [sub_self,zero_mul] at e
        exact (mul_eq_zero.mp e).resolve_right (mul_pos (by norm_num) pb).ne'

end MathlibExt.Probability
