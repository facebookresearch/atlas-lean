/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A probability range has a unique two-cell split for variance-relative Brier regret.**
Write $x=\sqrt{p/(1-p)}$ for the positive square root of the odds. For forecast $q$,
the square root of excess Brier loss divided by Bernoulli variance is
$|q/x-(1-q)x|$. Given endpoint odds roots $l<h$, the optimal split $z$ satisfies
$(z-l)/(1+lz)=(h-z)/(1+zh)$: both cells have equal angular width. The two forecasts
are uniquely $lz/(1+lz)$ and $zh/(1+zh)$. The display supplies the cut explicitly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214, relates coordinate resampling to conditional
variance. Optimal two-cell quantization of Bernoulli forecasts for variance-normalized excess
squared loss is proved here. -/
theorem angular_binary_regret_quantizer (l h : ℝ) (pl : 0 < l) (lh : l < h) :
    let d := fun a b : ℝ => (b-a)/(1+a*b)
    let q := fun a b : ℝ => a*b/(1+a*b)
    let loss := fun p x : ℝ => |p/x-(1-p)*x|
    let z := (l*h-1+sqrt ((1+l^2)*(1+h^2)))/(l+h)
    let fit := fun c A B e : ℝ => (∀ x∈Icc l c,loss A x≤e) ∧ (∀ x∈Icc c h,loss B x≤e)
    z∈Ioo l h ∧ d l z=d z h ∧ (∀ c∈Icc l h,∀ A B : ℝ,fit c A B (d l z) ↔
      c=z ∧ A=q l z ∧ B=q z h) ∧ ∀ e<d l z,∀ c∈Icc l h,∀ A B : ℝ,¬fit c A B e := by
  intro d q loss z fit; have ph := pl.trans lh
  have cell a b (pa : 0<a) (ab : a≤b) :
      (∀ x∈Icc a b,loss (q a b) x≤d a b) ∧
      ∀ A e : ℝ,(∀ x∈Icc a b,loss A x≤e) → d a b≤e ∧ (e=d a b → A=q a b) := by
    have pb := pa.trans_le ab; have den : 0<1+a*b := by positivity
    let c := q a b; have eq : c*(1+a*b)=a*b := div_mul_cancel₀ _ den.ne'
    have mine : 0<c := div_pos (mul_pos pa pb) den
    have rest : c<1 := (div_lt_one den).mpr (by linarith)
    let f := fun A x : ℝ => A/x-(1-A)*x
    have mon : AntitoneOn (f c) (Ioi 0) := by
      intro x hx y _ le; dsimp only [f]; exact sub_le_sub (div_le_div_of_nonneg_left mine.le hx le)
        (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr rest.le))
    have ends : f c a=d a b ∧ f c b= -d a b := by
      dsimp only [f,c,q,d]; constructor <;> field_simp [den.ne',pa.ne',pb.ne'] <;> ring
    refine ⟨fun x hx => abs_le.mpr ⟨ends.2 ▸ mon (pa.trans_le hx.1) pb hx.2,
      ends.1 ▸ mon pa (pa.trans_le hx.1) hx.1⟩,fun A e ok => ?_⟩
    have L := (abs_le.mp (ok a ⟨le_rfl,ab⟩)).2; have H := (abs_le.mp (ok b ⟨ab,le_rfl⟩)).1
    change f A a≤e at L; change -e≤f A b at H
    have inc t (pt : 0<t) : StrictMono (fun A => f A t) := by
      intro u v h; dsimp only [f]; exact sub_lt_sub (div_lt_div_of_pos_right h pt)
        (mul_lt_mul_of_pos_right (sub_lt_sub_left h 1) pt)
    rcases lt_trichotomy A c with lt|rfl|gt
    · have v := inc b pb lt; change f A b<f c b at v; rw [ends.2] at v
      exact ⟨by linarith,fun eq => by linarith only [eq,H,v]⟩
    · exact ⟨ends.1 ▸ L,fun _ => rfl⟩
    · have v := inc a pa gt; change f c a<f A a at v; rw [ends.1] at v
      exact ⟨by linarith,fun eq => by linarith only [eq,L,v]⟩
  have up a (pa : 0<a) : StrictMonoOn (d a) (Ioi 0) := by
    intro x hx y hy lt; apply (div_lt_div_iff₀ (by change 0<x at hx; positivity : 0<1+a*x)
      (by change 0<y at hy; positivity : 0<1+a*y)).mpr
    nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+a^2 by positivity)]
  have down b (pb : 0<b) : StrictAntiOn (fun x => d x b) (Ioi 0) := by
    intro x hx y hy lt; apply (div_lt_div_iff₀ (by change 0<y at hy; positivity : 0<1+y*b)
      (by change 0<x at hx; positivity : 0<1+x*b)).mpr
    nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+b^2 by positivity)]
  have balance : ∃ t∈Ioo l h,d l t=d t h := by
    let f := fun t => d l t-d t h
    have cont : ContinuousOn f (Icc l h) := by
      dsimp only [f,d]; fun_prop (disch := intro x hx; have := pl.trans_le hx.1; positivity)
    have dh : 0<d l h := div_pos (sub_pos.mpr lh) (by positivity)
    have ll : d l l=0 := by simp [d]
    have hh : d h h=0 := by simp [d]
    obtain ⟨t,ht,k⟩ := intermediate_value_Icc lh.le cont (show 0∈Icc (f l) (f h) by
      dsimp only [f]; rw [ll,hh]; constructor <;> linarith only [dh])
    have eq := sub_eq_zero.mp k
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith only [eq,ll,dh]),
      lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [eq,hh,dh])⟩,eq⟩
  obtain ⟨t,ht,eq⟩ := balance; have pt := pl.trans ht.1
  have poly := (div_eq_div_iff (by positivity : 1+l*t≠0) (by positivity : 1+t*h≠0)).mp eq
  have pos : 0<(l+h)*t+1-l*h := by nlinarith only [mul_pos pl pt,mul_pos ph (sub_pos.mpr ht.1)]
  have sq : ((l+h)*t+1-l*h)^2=(1+l^2)*(1+h^2) := by linear_combination (l+h)*poly
  have tz : t=z := by
    dsimp only [z]; rw [←sq,sqrt_sq pos.le]; apply (eq_div_iff (add_pos pl ph).ne').mpr; ring
  subst t; refine ⟨ht,eq,fun c hc A B => ?_,fun e he c hc A B hit => ?_⟩
  · constructor
    · intro hit
      have e := (cell l c pl hc.1).2 A _ hit.1
      have t := (cell c h (pl.trans_le hc.1) hc.2).2 B _ hit.2
      have zz : c=z := by
        rcases lt_trichotomy c z with a|rfl|a
        · have u := down h ph (pl.trans_le hc.1) pt a; linarith only [u,t.1,eq]
        · rfl
        · exact False.elim ((up l pl pt (pl.trans_le hc.1) a).not_ge e.1)
      subst c; exact ⟨rfl,e.2 rfl,t.2 eq⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨(cell l _ pl ht.1.le).1,eq ▸ (cell _ h pt ht.2.le).1⟩
  · rcases le_total z c with a|a
    · have v := (up l pl).monotoneOn pt (pl.trans_le hc.1) a
      exact he.not_ge (v.trans ((cell l _ pl hc.1).2 A e hit.1).1)
    · have v := (down h ph).antitoneOn (pl.trans_le hc.1) pt a
      exact he.not_ge (eq ▸ v.trans ((cell _ h (pl.trans_le hc.1) hc.2).2 B e hit.2).1)

end MathlibExt.Probability
