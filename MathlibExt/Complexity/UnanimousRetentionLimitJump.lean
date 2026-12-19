/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Filter Topology

/-- **Keeping arbitrarily few unanimous panels changes the limiting plurality law.**
At each round draw three independent names from the current three-name law. Abstain when
all differ, retain a unanimous panel with chance $0\le t\le1$, and otherwise report the repeated
name. The distribution conditional on a report becomes the next round's law. Write the
initial masses in the strictly ordered ratio $a:1:b$, with $a>1$ and $0<b<1$. With
$t=0$ the difference of top and middle masses divided by the difference of middle and
bottom masses stays fixed. The limiting top share is
$(a-b)/(a+1-2b)$, strictly below one. For every positive retention chance, however
small, the top share tends to one. At any fixed finite round the top share is continuous
in $t$ even at zero. Here the two coordinates are always ratios to the middle name.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The limit comparison and the difference-ratio invariant are proved here. -/
theorem unanimous_retention_limit_jump (a b : ℝ) (pa : 1 < a) (pb : b ∈ Ioo (0 : ℝ) 1) :
    let step := fun (t : ℝ) (v : ℝ × ℝ) =>
      let x := v.1; let y := v.2; let d := 3*(x+y)+t
      (x^2*(3*(1+y)+t*x)/d,y^2*(3*(x+1)+t*y)/d)
    let P := fun (t : ℝ) (n : ℕ) => (step t)^[n] (a,b)
    let top := fun (t : ℝ) (n : ℕ) => (P t n).1/(1+(P t n).1+(P t n).2)
    (∀ n,( (P 0 n).1-1)*(1-b)=(a-1)*(1-(P 0 n).2)) ∧
      Tendsto (top 0) atTop (𝓝 ((a-b)/(a+1-2*b))) ∧ (a-b)/(a+1-2*b)<1 ∧
      (∀ t∈Ioc (0:ℝ) 1,Tendsto (top t) atTop (𝓝 1)) ∧
      (∀ n,ContinuousOn (fun t => top t n) (Icc 0 1)) := by
  intro step P top
  have stepEq t n : P t (n+1)=step t (P t n) := Function.iterate_succ_apply' _ _ _
  have start t : P t 0=(a,b) := rfl
  let q := 1-(1-b)*3/7
  have qp : 0<q := by dsimp only [q]; linarith only [pb.1]
  have qs : q<1 := by dsimp only [q]; linarith only [pb.2]
  let G := fun t : ℝ => 1+t*(a-1)/4
  have estimates t (tbox : t∈Icc (0:ℝ) 1) x y (xx : a≤x) (yy : 0<y ∧ y≤b) :
      x*G t≤(step t (x,y)).1 ∧ 0<(step t (x,y)).2 ∧ (step t (x,y)).2≤y*q := by
    let d := 3*(x+y)+t; have x1 := pa.trans_le xx; have xp : 0<x := by linarith only [x1]
    have dp : 0<d := by dsimp only [d]; linarith only [xp,yy.1,tbox.1]
    have yl := yy.2.trans_lt pb.2
    have cap : d≤4*(x+1) := by dsimp only [d]; linarith only [xp,yl,tbox.2]
    have cap2 : d≤7*x := by dsimp only [d]; linarith only [x1,yl,tbox.2]
    have extra : 0≤3*y+t*(x+1) := by positivity [yy.1,tbox.1]
    have order : (a-1)*(t*(x+1))≤(x-1)*(3*y+t*(x+1)) := by
      apply mul_le_mul (by linarith only [xx]) (by linarith only [yy.1]) (by positivity [tbox.1])
        (by linarith only [x1])
    have raw : t*(a-1)*d≤4*((x-1)*(3*y+t*(x+1))) := by
      nlinarith only [order,
        mul_le_mul_of_nonneg_left cap (mul_nonneg tbox.1 (sub_nonneg.mpr pa.le))]
    have second : 0≤t*(1+y) := by positivity [tbox.1,yy.1]
    have lower : (1-b)*3*x≤(1-y)*(3*x+t*(1+y)) := by
      have h := mul_le_mul_of_nonneg_left second (sub_nonneg.mpr yl.le)
      nlinarith only [h,mul_le_mul_of_nonneg_right yy.2 xp.le]
    have need : (1-b)*3*d≤7*((1-y)*(3*x+t*(1+y))) := by
      nlinarith only [lower,mul_le_mul_of_nonneg_left cap2 (sub_nonneg.mpr pb.2.le)]
    change x*G t≤x^2*(3*(1+y)+t*x)/d ∧ 0<y^2*(3*(x+1)+t*y)/d ∧ _
    refine ⟨(le_div_iff₀ dp).mpr ?_,div_pos (by positivity [yy.1,tbox.1]) dp,?_⟩
    · dsimp only [d,G] at raw ⊢; nlinarith only [mul_le_mul_of_nonneg_left raw xp.le]
    · apply (div_le_iff₀ dp).mpr; dsimp only [d,q] at need ⊢
      nlinarith only [mul_le_mul_of_nonneg_left need yy.1.le]
  have global t (h : t∈Icc (0:ℝ) 1) n :
      a*(G t)^n≤(P t n).1 ∧ 0<(P t n).2 ∧ (P t n).2≤b*q^n := by
    have gg : 1≤G t := by dsimp only [G]; nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr pa.le)]
    induction n with
    | zero => simp only [start,pow_zero,mul_one]; exact ⟨le_rfl,pb.1,le_rfl⟩
    | succ n ih =>
      have xx : a≤(P t n).1 :=
        (le_mul_of_one_le_right (by linarith : 0≤a) (one_le_pow₀ gg)).trans ih.1
      have yy := ih.2.2.trans (mul_le_of_le_one_right pb.1.le (pow_le_one₀ qp.le qs.le))
      have st := estimates t h _ _ xx ⟨ih.2.1,yy⟩; rw [stepEq,pow_succ,pow_succ]
      exact ⟨calc a*((G t)^n*G t)=(a*(G t)^n)*G t := by ring
                  _ ≤ _ := (mul_le_mul_of_nonneg_right ih.1 (by linarith)).trans st.1,
        st.2.1,st.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right ih.2.2 qp.le])⟩
  have axes t (h : t∈Icc (0:ℝ) 1) n : a≤(P t n).1 ∧ 0<(P t n).2 ∧ (P t n).2≤b := by
    have g := global t h n
    have gg : 1≤G t := by dsimp only [G]; nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr pa.le)]
    exact ⟨(le_mul_of_one_le_right (by linarith : 0≤a) (one_le_pow₀ gg)).trans g.1,g.2.1,
      g.2.2.trans (mul_le_of_le_one_right pb.1.le (pow_le_one₀ qp.le qs.le))⟩
  have botLim t (h : t∈Icc (0:ℝ) 1) : Tendsto (fun n => (P t n).2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (global t h n).2.1.le) (fun n => (global t h n).2.2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le qs).const_mul b
  have zero : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have inv n : ((P 0 n).1-1)*(1-b)=(a-1)*(1-(P 0 n).2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let x := (P 0 n).1; let y := (P 0 n).2
      have box := axes 0 zero n; have nz : 3*(x+y)≠0 := by
        have xp : 0<x := (by linarith : 0<a).trans_le box.1
        exact (mul_pos (by norm_num) (add_pos xp box.2.1)).ne'
      rw [stepEq]; change (x^2*(3*(1+y)+0*x)/(3*(x+y)+0)-1)*(1-b)=
        (a-1)*(1-y^2*(3*(x+1)+0*y)/(3*(x+y)+0))
      have xy : x+y≠0 := right_ne_zero_of_mul nz
      change (x-1)*(1-b)=(a-1)*(1-y) at ih
      simp only [zero_mul,add_zero]
      have first : x^2*(3*(1+y))/(3*(x+y))-1 = (x-1)*((x+y+x*y)/(x+y)) := by
        field_simp [xy]; ring
      have last : 1-y^2*(3*(x+1))/(3*(x+y)) = (1-y)*((x+y+x*y)/(x+y)) := by
        field_simp [xy]; ring
      rw [first,last]; linear_combination ((x+y+x*y)/(x+y))*ih
  let A := 1+(a-1)/(1-b)
  have ap : 0<A := by dsimp only [A]; positivity [sub_pos.mpr pa,sub_pos.mpr pb.2]
  have const1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have al : Tendsto (fun n => (P 0 n).1) atTop (𝓝 A) := by
    have rep n : (P 0 n).1=1+((a-1)/(1-b))*(1-(P 0 n).2) := by
      field_simp [(sub_pos.mpr pb.2).ne']; linear_combination inv n
    simp_rw [rep]; simpa [A] using const1.add
      ((const1.sub (botLim 0 zero)).const_mul ((a-1)/(1-b)))
  have lm := al.div ((tendsto_const_nhds.add al).add (botLim 0 zero))
    (show (1:ℝ)+A+0≠0 by positivity)
  have eq : A/(1+A+0)=(a-b)/(a+1-2*b) := by
    dsimp only [A]; have nz : 0<a+1-2*b := by linarith only [pa,pb.2]
    field_simp [(sub_pos.mpr pb.2).ne',nz.ne']; ring
  refine ⟨inv,eq ▸ lm,?_,?_,?_⟩
  · apply (div_lt_one (by linarith only [pa,pb.2])).mpr; linarith only [pb.2]
  · intro t ht; let box : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    have growth : 1<G t := by dsimp only [G]; nlinarith only [mul_pos ht.1 (sub_pos.mpr pa)]
    have large : Tendsto (fun n => (P t n).1) atTop atTop := by
      apply tendsto_atTop_mono (f:=fun n : ℕ => (G t)^n)
      · intro n
        exact (le_mul_of_one_le_left (pow_nonneg (by linarith) n) pa.le).trans (global t box n).1
      · exact tendsto_pow_atTop_atTop_of_one_lt growth
    have ix := large.inv_tendsto_atTop; have small := botLim t box
    have rep n : top t n=(1:ℝ)/(1+((P t n).1)⁻¹*(1+(P t n).2)) := by
      have z := axes t box n; have xp : 0<(P t n).1 := (by linarith : 0<a).trans_le z.1
      dsimp only [top]; field_simp [xp.ne']; ring
    change Tendsto (fun n => top t n) atTop (𝓝 1)
    simp_rw [rep]; simpa [Pi.div_def] using const1.div
      (const1.add (ix.mul (const1.add small))) (by norm_num : (1:ℝ)+0*(1+0)≠0)
  · have cont n : ContinuousOn (fun t : ℝ => P t n) (Icc 0 1) := by
      induction n with
      | zero => simpa only [start] using continuousOn_const
      | succ n ih =>
        have nz t (h : t∈Icc (0:ℝ) 1) : 3*((P t n).1+(P t n).2)+t≠0 := by
          have z := axes t h n; linarith only [z.1,z.2.1,h.1,pa]
        simp_rw [stepEq]; dsimp only [step]; fun_prop (disch := assumption)
    intro n; dsimp only [top]; have z := cont n
    have nz t (h : t∈Icc (0:ℝ) 1) : 1+(P t n).1+(P t n).2≠0 := by
      have m := axes t h n; linarith only [m.1,m.2.1,pa]
    fun_prop (disch := assumption)

end MathlibExt.Probability
