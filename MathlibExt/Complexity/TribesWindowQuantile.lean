/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Real Filter Set
open scoped Topology

/-- **The critical window and quantiles of the disjoint-tribe response.**
At width $w\ge1$, take $2^w$ disjoint conjunctions of independent bits of common bias
$p$ and accept if any conjunction is true. In the coordinate $t=w\log(2p)$, the
acceptance chance converges to $1-\exp(-\exp t)$. At each fixed interior acceptance
level $y$ the exact quantile bias is unique in $(0,1)$, and its coordinate converges
to $\log(-\log(1-y))$. Thus the statement locates each end of a threshold window,
not just the response at fair bias.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.13, p. 62, uses 2^w disjoint tribes of width w and asks for
fair-input statistics. The biased threshold curve and its rescaled quantiles are proved here. -/
theorem tribes_window_quantile :
    let w := fun j : ℕ => j+1
    let N := fun j => 2^(w j)
    let F := fun j (p : ℝ) => 1-(1-p^(w j))^(N j : ℕ)
    let P := fun j t => exp (t/(w j:ℝ))/2
    let Q := fun j y => exp (log (1-exp (log (1-y)/(N j:ℝ)))/(w j:ℝ))
    (∀ t : ℝ,Tendsto (fun j => P j t) atTop (𝓝 (1/2)) ∧
      Tendsto (fun j => F j (P j t)) atTop (𝓝 (1-exp (-exp t)))) ∧
      ∀ y∈Ioo (0:ℝ) 1, (∀ j,Q j y∈Ioo (0:ℝ) 1 ∧ F j (Q j y)=y ∧
        (∀ p∈Ioo (0:ℝ) 1,F j p=y → p=Q j y)) ∧
        Tendsto (fun j => (w j:ℝ)*log (2*Q j y)) atTop (𝓝 (log (-log (1-y)))) := by
  intro w N F P Q
  have pw j : 0<w j := Nat.succ_pos _
  have wr j : 0<(w j:ℝ) := Nat.cast_pos.mpr (pw j)
  have pn j : 0<N j := pow_pos (by decide) _
  have nr j : 0<(N j:ℝ) := Nat.cast_pos.mpr (pn j)
  have big : Tendsto N atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp
    (tendsto_add_atTop_nat 1)
  have br : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp big
  have ep z j : (exp (z/(w j:ℝ)))^(w j)=exp z := by
    rw [←exp_nat_mul]; congr 1; field_simp [(wr j).ne']
  constructor
  · intro t; constructor
    · dsimp only [P]; have h := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1) : Tendsto (fun j => (w j:ℝ)) atTop atTop) (a := t)
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp h).div_const 2
    · have e := (tendsto_one_add_div_pow_exp (-exp t)).comp big
      have eq j : (P j t)^(w j)=exp t/(N j:ℝ) := by dsimp only [P,N]; rw [div_pow,ep]; norm_cast
      have h := (tendsto_const_nhds (x := (1:ℝ))).sub e
      simpa only [F,eq,Function.comp_apply,neg_div,sub_eq_add_neg] using h
  · intro y hy; let c := log (1-y)
    have pc : c<0 := log_neg (sub_pos.mpr hy.2) (by linarith only [hy.1])
    let b := fun j => 1-exp (c/(N j:ℝ))
    have range j : b j∈Ioo (0:ℝ) 1 :=
      ⟨sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos pc (nr j))),
      by dsimp only [b]; linarith only [exp_pos (c/(N j:ℝ))]⟩
    have quant j : Q j y∈Ioo (0:ℝ) 1 ∧ F j (Q j y)=y := by
      change exp (log (b j)/(w j:ℝ))∈Ioo (0:ℝ) 1 ∧ _
      refine ⟨⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (log_neg (range j).1
        (range j).2) (wr j))⟩,?_⟩
      change 1-(1-(exp (log (b j)/(w j:ℝ)))^(w j))^(N j)=y
      rw [ep,exp_log (range j).1]; dsimp only [b]; rw [sub_sub_cancel,←exp_nat_mul,
        show (N j:ℝ)*(c/(N j:ℝ))=c by field_simp [(nr j).ne'],
        exp_log (sub_pos.mpr hy.2),sub_sub_cancel]
    refine ⟨fun j => ⟨(quant j).1,(quant j).2,?_⟩,?_⟩
    · intro p hp h; have strict : StrictMonoOn (F j) (Ioo (0:ℝ) 1) := by
        intro x hx z hz lt; apply sub_lt_sub_left
        exact pow_lt_pow_left₀ (sub_lt_sub_left (pow_lt_pow_left₀ lt hx.1.le (pw j).ne') _)
          (sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)) (pn j).ne'
      exact strict.injOn hp (quant j).1 (h.trans (quant j).2.symm)
    · have t0 : Tendsto (fun j => c/(N j:ℝ)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop br,
          Eventually.of_forall fun j => div_ne_zero pc.ne (nr j).ne'⟩
      have slope := (hasDerivAt_exp (0:ℝ)).tendsto_slope_zero.comp t0
      have lim : Tendsto (fun j => (N j:ℝ)*b j) atTop (𝓝 (-c)) := by
        have e := slope.const_mul (-c)
        convert e using 1
        · funext j; dsimp only [b,Function.comp_def]
          simp only [zero_add,exp_zero,smul_eq_mul]; field_simp [(nr j).ne',pc.ne]; ring
        · simp
      have h := lim.log (by linarith : -c≠0)
      convert h using 1; funext j
      change (w j:ℝ)*log (2*exp (log (b j)/(w j:ℝ)))=log ((N j:ℝ)*b j)
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,log_mul (nr j).ne' (range j).1.ne']
      dsimp only [N]; push_cast; rw [log_pow]; field_simp [(wr j).ne']

end BooleanCube
