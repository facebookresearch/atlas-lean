/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private noncomputable def mark (c t x : ℝ) := (1-x)*(t+(1-t)*(c/x))

private theorem rowOrder {c t : ℝ} (pc : 0 < c) (tt : t ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (mark c t) (Icc c 1) := by
  intro x hx y hy lt
  have px := pc.trans_le hx.1; have py := pc.trans_le hy.1
  have rate : c/y≤c/x := (div_le_div_iff_of_pos_left pc py px).mpr lt.le
  have pos : 0<t+(1-t)*(c/y) := by
    rcases lt_or_eq_of_le tt.1 with p|e
    · exact add_pos_of_pos_of_nonneg p (mul_nonneg (sub_nonneg.mpr tt.2) (div_pos pc py).le)
    · rw [←e]; simpa using div_pos pc py
  dsimp only [mark]; exact (mul_lt_mul_of_pos_right (sub_lt_sub_left lt 1) pos).trans_le
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr tt.2)) _)
      (sub_nonneg.mpr hx.2))

private theorem shareRise {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo c 1) :
    StrictMono fun t => mark c t x := by
  intro s t lt
  have pos := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr ((div_lt_one (hc.trans hx.1)).mpr hx.1))
  dsimp only [mark]; nlinarith only [mul_pos (sub_pos.mpr lt) pos]

-- Motivating model (not formalized here): two independent sources post discrete scores; the
-- winning score and source are recorded, except at the lowest score where the winner label is
-- lost, and a tie goes to source one with unknown probability `t`. With `c i` the ratio of
-- successive CDFs of the maximum and `s i` the source-one wins at grade `i` divided by the
-- current CDF, the successive ratios `x i`, `y i` of the two source CDFs satisfy
-- `x i * y i = c i` and `s i = (1 - x i) * (t + (1 - t) * y i)`. A product of the `x i` over a
-- suffix is then one source cutoff, and the last conjunct describes two homogeneous catalogues
-- with the same marked winner data and grade mass but different cutoffs.

/-- **Fits of the tie-policy equation are unique and strictly ordered in the policy.**
Let $I$ be any type and $c,s:I\to\mathbb R$ with $0<c_i$, $0<s_i$ and $s_i<1-c_i$ for every
$i$. For $t\in[0,1]$, call $x:I\to\mathbb R$ a fit for $t$ if $c_i<x_i<1$ and
$(1-x_i)\bigl(t+(1-t)c_i/x_i\bigr)=s_i$ for every $i$. Then:
- every $t\in[0,1]$ has exactly one fit;
- $x_i=c_i/(c_i+s_i)$ is the fit for $0$, and $x_i=1-s_i$ is the fit for $1$;
- if $0\le t<u\le1$ and $x,y$ fit $t,u$, then $\prod_{i\in S}x_i<\prod_{i\in S}y_i$ for every
  nonempty finite $S\subseteq I$;
- for every $m\in\mathbb N$, with $K=m+1$, $d=2^K$, $x=(d-1)/(2d-1)$, $y=2x$,
  $b=x(1-y)/(1-x)$ and $a=1-y$, we have $0<b<x<y<1$, $0<a<1-b$, $(1-x)(b/x)=a$, $1-y=a$,
  $x^K(1-x)=y^K(1-y)$ and $x^K<y^K$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies product distributions of independent
draws, which motivate the fit equation. The statement above is proved here. -/
theorem censored_tie_cutoff_calibration {I : Type*} (c s : I → ℝ)
    (pc : ∀ i, 0 < c i) (ps : ∀ i, 0 < s i) (room : ∀ i, s i < 1 - c i) :
    let fit := fun (t : ℝ) (x : I → ℝ) => ∀ i,x i∈Ioo (c i) 1 ∧
      (1-x i)*(t+(1-t)*(c i/x i))=s i
    (∀ t∈Icc (0:ℝ) 1,∃! x,fit t x) ∧
      (fit 0 (fun i => c i/(c i+s i)) ∧ fit 1 (fun i => 1-s i)) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ u∈Icc (0:ℝ) 1,t<u → ∀ x y,fit t x → fit u y →
        ∀ S : Finset I,S.Nonempty → (∏ i∈S,x i)<∏ i∈S,y i) ∧
      ∀ m : ℕ,let K := m+1; let d := (2:ℝ)^K; let x := (d-1)/(2*d-1); let y := 2*x
        let b := x*(1-y)/(1-x); let a := 1-y
        0<b ∧ b<x ∧ x<y ∧ y<1 ∧ 0<a ∧ a<1-b ∧
          (1-x)*(b/x)=a ∧ (1-y)=a ∧ x^K*(1-x)=y^K*(1-y) ∧ x^K<y^K := by
  classical
  intro fit
  have one i : c i<1 := by linarith [ps i,room i]
  have row i t (ht : t∈Icc (0:ℝ) 1) : ∃! x,x∈Ioo (c i) 1 ∧ mark (c i) t x=s i := by
    have cont : ContinuousOn (mark (c i) t) (Icc (c i) 1) := by
      intro x hx; change ContinuousWithinAt (fun z => (1-z)*(t+(1-t)*(c i/z))) _ _
      fun_prop (disch := exact (lt_of_lt_of_le (pc i) hx.1).ne')
    have lo : mark (c i) t (c i)=1-c i := by simp [mark,(pc i).ne']
    have hi : mark (c i) t 1=0 := by simp [mark]
    obtain ⟨x,bx,hit⟩ := intermediate_value_Icc' (one i).le cont
      (show s i∈Icc (mark (c i) t 1) (mark (c i) t (c i)) by
        rw [hi,lo]; exact ⟨(ps i).le,(room i).le⟩)
    refine ⟨x,⟨⟨lt_of_le_of_ne bx.1 (fun e => (room i).ne (hit ▸ e ▸ lo)),?_⟩,hit⟩,?_⟩
    · exact lt_of_le_of_ne bx.2 (fun e => (ps i).ne (by rw [←hit,e,hi]))
    · rintro y ⟨byy,h⟩; exact (rowOrder (pc i) ht).injOn ⟨byy.1.le,byy.2.le⟩ bx (h.trans hit.symm)
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro t ht; let x := fun i => (row i t ht).exists.choose
    have good i := (row i t ht).exists.choose_spec
    exact ⟨x,good,fun y fy => funext fun i => (row i t ht).unique (fy i) (good i)⟩
  · intro i; have den := add_pos (pc i) (ps i); have little : c i+s i<1 := by linarith [room i]
    have lo : c i<c i/(c i+s i) := (lt_div_iff₀ den).mpr (by
      nlinarith only [mul_pos (pc i) (sub_pos.mpr little)])
    refine ⟨⟨lo,(div_lt_one den).mpr (by linarith [ps i])⟩,?_⟩
    field_simp [(pc i).ne',den.ne']; ring
  · intro i; exact ⟨⟨by linarith [room i],by linarith [ps i]⟩,by ring⟩
  · intro t ht u hu tu x y fx fy S non
    have strict i : x i<y i := by
      by_contra! le; have ordered := (rowOrder (pc i) hu).antitoneOn
        (show y i∈Icc (c i) 1 from ⟨(fy i).1.1.le,(fy i).1.2.le⟩)
        (show x i∈Icc (c i) 1 from ⟨(fx i).1.1.le,(fx i).1.2.le⟩) le
      have rise := shareRise (pc i) (fx i).1 tu
      have l : mark (c i) t (x i)=s i := (fx i).2
      have r : mark (c i) u (y i)=s i := (fy i).2
      linarith only [ordered,rise,l,r]
    obtain ⟨i,hi⟩ := non
    have weak (T : Finset I) : (∏ j∈T,x j)≤∏ j∈T,y j := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih =>
        rw [prod_insert hj,prod_insert hj]
        exact mul_le_mul (strict j).le ih (prod_nonneg fun u _ => ((pc u).trans (fx u).1.1).le)
          ((pc j).trans (fy j).1.1).le
    rw [←S.prod_erase_mul x hi,←S.prod_erase_mul y hi]
    exact (mul_lt_mul_of_pos_left (strict i) (prod_pos fun j _ => (pc j).trans (fx j).1.1)).trans_le
      (mul_le_mul_of_nonneg_right (weak _) ((pc i).trans (fy i).1.1).le)
  · intro m K d x y b a
    have big : 1<d := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have den : 0<2*d-1 := by linarith
    have px : 0<x := div_pos (sub_pos.mpr big) den
    have xy : x<y := by dsimp only [y]; linarith
    have uy : y<1 := by dsimp only [y,x]; rw [mul_div_assoc',div_lt_one den]; linarith
    have ux := xy.trans uy; have pb : 0<b := div_pos (mul_pos px (sub_pos.mpr uy)) (sub_pos.mpr ux)
    have bx : b<x := by
      dsimp only [b]; apply (div_lt_iff₀ (sub_pos.mpr ux)).mpr
      nlinarith only [mul_pos px (sub_pos.mpr xy)]
    have xid : x*(2*d-1)=d-1 := div_mul_cancel₀ _ den.ne'
    have id : d*(1-y)=1-x := by dsimp only [y]; linarith only [xid]
    refine ⟨pb,bx,xy,uy,sub_pos.mpr uy,by dsimp only [a]; linarith,?_,rfl,?_,
      pow_lt_pow_left₀ xy px.le (Nat.succ_ne_zero m)⟩
    · dsimp only [a,b]; field_simp [px.ne',(sub_pos.mpr ux).ne']
    · dsimp only [y]; rw [mul_pow]; change _=d*x^K*(1-y); linear_combination -(x^K)*id

end MathlibExt.Probability
