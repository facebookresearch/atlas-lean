/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import MathlibExt.Probability.Hypercontractivity.TwoPointLSI
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Set
open scoped Topology

/-- **A two-atom test witnesses the logarithmic Sobolev coefficient.**
For $0<p<1/2$ let $q=1-p$ and $R(p)=2(q-p)/(\ln q-\ln p)$. On the law with mass $p$ on one atom
and $q$ on the other, a test $g$ takes the value $a$ on the first atom and $b$ on the second.
Its squared entropy $\mathrm{Ent}(g^2)$ is `StatMech.Probability.tpl_ent p (b ^ 2) (a ^ 2)`,
and $\mathrm{Var}(g)=pq(a-b)^2$. For the test with $a=q$ and $b=p$,
$R(p)\,\mathrm{Ent}(g^2)=2\,\mathrm{Var}(g)$. Hence every real $c$ with
$c\,\mathrm{Ent}(g^2)\le2\,\mathrm{Var}(g)$ for all real $a,b$ satisfies $c\le R(p)$. As $p$
decreases to zero, $R(p)/(2/\ln(1/p))$ tends to one. As $p$ increases to $1/2$, $R(p)$ tends to
one (a one-sided limit: at $p=1/2$ the formula is $0/0$, which Lean evaluates to $0$).

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.27(a–b), p. 321, which gives the proposed general-product
log-Sobolev coefficient and asks for its small-atom asymptotic. The explicit two-atom equality
test, resulting necessity, and balanced-end limit are proved here; the product inequality itself
is not reproved. -/
theorem two_atom_entropy_witness :
    let R := fun p : ℝ => 2*(1-2*p)/(log (1-p)-log p)
    let V := fun p a b : ℝ => p*(1-p)*(a-b)^2
    (∀ p ∈ Ioo (0:ℝ) (1/2),
      R p * StatMech.Probability.tpl_ent p (p^2) ((1-p)^2) = 2*V p (1-p) p ∧
      ∀ c : ℝ, (∀ a b, c * StatMech.Probability.tpl_ent p (b^2) (a^2) ≤ 2*V p a b) →
        c ≤ R p) ∧
      Tendsto (fun p => R p/(2/log (1/p))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto R (𝓝[<] (1/2)) (𝓝 1) := by
  intro R V
  let ent := fun p a b : ℝ => p*a^2*log (a^2)+(1-p)*b^2*log (b^2)-
    (p*a^2+(1-p)*b^2)*log (p*a^2+(1-p)*b^2)
  have hent (p a b : ℝ) : StatMech.Probability.tpl_ent p (b^2) (a^2) = ent p a b := by
    simp only [StatMech.Probability.tpl_ent, ent]; ring_nf
  simp only [hent]
  refine ⟨?_,?_,?_⟩
  · intro p hp; let q := 1-p
    have pp := hp.1; have pq : p<q := by dsimp [q]; linarith [hp.2]
    have qp := pp.trans pq; have logpos := sub_pos.mpr (log_lt_log pp pq)
    have form : ent p q p=p*q*(q-p)*(log q-log p) := by
      change p*q^2*log (q^2)+q*p^2*log (p^2)-(p*q^2+q*p^2)*log (p*q^2+q*p^2)=_
      rw [show p*q^2+q*p^2=p*q by dsimp [q]; ring,log_mul pp.ne' qp.ne',log_pow,log_pow]
      dsimp only [q]; push_cast; ring
    have eq : R p*ent p q p=2*V p q p  := by
      rw [form]; dsimp only [R,V]
      change 2*(1-2*p)/(log q-log p)*_=2*(p*q*(q-p)^2)
      field_simp [logpos.ne']; dsimp [q]; ring
    refine ⟨eq,?_⟩; intro c bound; have h := bound q p; rw [← eq] at h
    exact (mul_le_mul_iff_left₀ (show 0<ent p q p by rw [form]; positivity [sub_pos.mpr pq])).mp h
  · have near : Tendsto (fun p : ℝ => log (1-p)) (𝓝[>] 0) (𝓝 0) := by
      have t := (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun p : ℝ => 1-p) (𝓝[>] 0) (𝓝 (1-0)))
      simpa using t.log (by norm_num)
    have L : Tendsto (fun p : ℝ => -log p) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
    have z := near.div_atTop L
    have num : Tendsto (fun p : ℝ => 1-2*p) (𝓝[>] 0) (𝓝 1) := by
      have cont : Continuous (fun p : ℝ => 1-2*p) := by fun_prop
      simpa using (cont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have h := num.div (tendsto_const_nhds.add z) (by norm_num : (1:ℝ)+0≠0)
    rw [show (1:ℝ)/(1+0)=1 by norm_num] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with p pp pl
    have l : log p≠0 := (log_neg pp (by linarith)).ne
    have s : log (1-p)-log p≠0 := (sub_pos.mpr (log_lt_log pp (by linarith))).ne'
    change (1-2*p)/(1+log (1-p)/ -log p)=R p/(2/log (1/p))
    dsimp only [R]; rw [one_div p,log_inv,one_add_div (neg_ne_zero.mpr l),div_div_eq_mul_div]
    rw [show -log p+log (1-p)=log (1-p)-log p by ring]; ring_nf; rw [inv_inv]; ring
  · let F p := log (1-p)-log p
    have d : HasDerivAt F (-4) (1/2) := by
      have h := (((hasDerivAt_id (1/2:ℝ)).const_sub 1).log (by norm_num)).sub
        (hasDerivAt_log (by norm_num : (1/2:ℝ)≠0))
      convert h using 1
      · rfl
      · norm_num
    have L := d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1/2:ℝ))
    have h := tendsto_const_nhds.div L (by norm_num : (-4:ℝ)≠0) (a := (-4:ℝ))
    norm_num at h; apply h.congr'; filter_upwards [self_mem_nhdsWithin] with p hp
    change -4/(slope F (1/2) p)=_
    rw [slope_def_field,div_div_eq_mul_div]; dsimp only [F,R]
    rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_self,sub_zero]; ring

end MathlibExt.Complexity
