/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset
open scoped BigOperators

/-- **Log-loss projection of two-trial counts onto mixtures of coins.**
A strictly positive count law has mean $2p$ and probability $q$ of two successes. A
mixture of iid two-toss laws, with first two bias moments $a,b$, predicts the count law
$(1-2a+b,2(a-b),b)$. Its expected log score among strictly positive predictions is
maximal at the unique moment pair $(p,\max(q,p^2))$. This pair is realizable with at
most two biases. If $q<p^2$, every optimal mixing law assigns all its mass to bias $p$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes sampling independent bits given a
common random bias. The two-trial log-loss projection is proved here. -/
theorem two_trial_coin_mixture_projection (p q : ℝ) (hq : 0 < q) (h₁ : q < p)
    (h₀ : 0 < 1 - 2 * p + q) :
    let t := max q (p^2)
    let feasible := fun a b : ℝ => 0<b ∧ b<a ∧ 0<1-2*a+b ∧ a^2≤b
    let score := fun a b : ℝ => (1-2*p+q)*log (1-2*a+b)+2*(p-q)*log (2*(a-b))+q*log b
    feasible p t ∧ (∃ u v w : ℝ,u∈Set.Icc (0:ℝ) 1 ∧ v∈Set.Icc (0:ℝ) 1 ∧
      w∈Set.Icc (0:ℝ) 1 ∧ w*u+(1-w)*v=p ∧ w*u^2+(1-w)*v^2=t) ∧
      (∀ a b,feasible a b → score a b≤score p t ∧ (score a b=score p t ↔ a=p ∧ b=t)) ∧
      (q<p^2 → ∀ {I : Type} [Fintype I] (w u : I → ℝ), (∀ i,0≤w i) → (∑ i,w i)=1 →
        (∑ i,w i*u i)=p → (∑ i,w i*u i^2)=t → ∀ i,0<w i → u i=p) := by
  classical
  intro t feasible score
  have pp := hq.trans h₁
  have up : p<1 := by linarith
  have tb : t<p := max_lt h₁ (by nlinarith only [mul_pos pp (sub_pos.mpr up)])
  have pt : 0<t := hq.trans_le (le_max_left ..)
  have a0 : 0<1-2*p+t := by linarith only [h₀,le_max_left q (p^2)]
  have hfeas : feasible p t := ⟨pt,tb,a0,le_max_right ..⟩
  have upper {x y : ℝ} (px : 0<x) (py : 0<y) : log x-log y≤x/y-1 := by
    rw [←log_div px.ne' py.ne']; exact log_le_sub_one_of_pos (div_pos px py)
  have tight {x y : ℝ} (px : 0<x) (py : 0<y) (ne : x≠y) : log x-log y<x/y-1 := by
    rw [←log_div px.ne' py.ne']; exact log_lt_sub_one_of_pos (div_pos px py) (by
      simpa [div_eq_one_iff_eq py.ne'] using ne)
  refine ⟨hfeas,?_,?_,?_⟩
  · refine ⟨t/p,0,p^2/t,⟨(div_pos pt pp).le,(div_le_one pp).mpr tb.le⟩,by norm_num,
      ⟨div_nonneg (sq_nonneg _) pt.le,(div_le_one pt).mpr (le_max_right ..)⟩,?_,?_⟩ <;>
      field_simp [pp.ne',pt.ne'] <;> ring
  · intro a b h; obtain ⟨pb,ab,pc,mom⟩ := h
    let x := 1-2*a+b; let y := 2*(a-b); let X := 1-2*p+t; let Y := 2*(p-t)
    have py : 0<y := mul_pos two_pos (sub_pos.mpr ab)
    have pY : 0<Y := mul_pos two_pos (sub_pos.mpr tb)
    let A := 1-2*p+q; let B := 2*(p-q)
    have pB : 0<B := mul_pos two_pos (sub_pos.mpr h₁)
    have tangent : A*(x/X-1)+B*(y/Y-1)+q*(b/t-1)≤0 := by
      rcases le_total (p^2) q with h|h
      · dsimp only [A,B,x,y,X,Y,t]; rw [max_eq_left h]; field_simp; ring_nf; rfl
      · dsimp only [A,B,x,y,X,Y,t]; rw [max_eq_right h]
        have n0 : 1-2*p+p^2=(1-p)^2 := by ring
        have n1 : 2*(p-p^2)=2*p*(1-p) := by ring
        rw [n0,n1]; apply (mul_le_mul_iff_of_pos_right (mul_pos (sq_pos_of_pos pp)
          (sq_pos_of_pos (sub_pos.mpr up)))).mp
        field_simp [pp.ne',(sub_pos.mpr up).ne']; nlinarith only [mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr h) (show 0≤b-2*p*a+p^2 by nlinarith only [mom,sq_nonneg (a-p)])]
    have bound := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper pc a0) h₀.le)
      (mul_le_mul_of_nonneg_left (upper py pY) pB.le))
      (mul_le_mul_of_nonneg_left (upper pb pt) hq.le)
    have loss : score a b-score p t=A*(log x-log X)+B*(log y-log Y)+q*(log b-log t) := by
      dsimp only [score,A,B,x,y,X,Y]; ring
    refine ⟨by linarith only [loss,bound,tangent],⟨?_,fun ⟨e,f⟩ => e ▸ f ▸ rfl⟩⟩
    intro eq
    have bt : b=t := by
      by_contra ne; have strict := mul_lt_mul_of_pos_left (tight pb pt ne) hq
      linarith only [eq,loss,tangent,strict,mul_le_mul_of_nonneg_left (upper py pY) pB.le,
        mul_le_mul_of_nonneg_left (upper pc a0) h₀.le]
    have yy : y=Y := by
      by_contra ne; have strict := mul_lt_mul_of_pos_left (tight py pY ne) pB
      linarith only [eq,loss,tangent,strict,mul_le_mul_of_nonneg_left (upper pb pt) hq.le,
        mul_le_mul_of_nonneg_left (upper pc a0) h₀.le]
    exact ⟨by dsimp only [y,Y] at yy; linarith,bt⟩
  · intro low I _ w u nw sw mean sec i hi
    have avg : (∑ j,w j*(u j-p)^2)=0 := by
      have cell j : w j*(u j-p)^2=w j*u j^2-2*p*(w j*u j)+p^2*w j := by ring
      simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,mean,sec,sw];
      dsimp only [t]; rw [max_eq_right low.le]; ring
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (nw j) (sq_nonneg _))).mp avg i
      (mem_univ i)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp e).resolve_left hi.ne'))

end MathlibExt.Probability
