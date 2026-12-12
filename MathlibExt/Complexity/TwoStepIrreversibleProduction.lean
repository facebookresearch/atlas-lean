/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

/-- **Arbitrary one-step entropy production is invisible after two ternary transitions.**
For each prescribed positive number $b$ there is a strictly positive three-state
transition table with uniform stationary law. Starting anywhere, exactly two steps
give the uniform law. Nevertheless the relative entropy between the stationary edge
law and its time reversal is exactly $b$ (using natural logarithms). In particular,
the common two-step table gives no finite upper bound on this one-step asymmetry.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.12(c), p. 236, asks for symmetry of the two-time law under
uniform alphabet noise. Realization of arbitrarily prescribed positive one-step entropy
production under exact two-step forgetting is proved here. -/
theorem two_step_irreversible_production (b : ℝ) (pb : 0 < b) :
    ∃ K : Fin 3 → Fin 3 → ℝ, (∀ i j,0<K i j) ∧ (∀ i,(∑ j,K i j)=1) ∧
      (∀ j,(∑ i,K i j)=1) ∧ (∀ i j,(∑ k,K i k*K k j)=1/3) ∧
      (∑ i,∑ j,(K i j/3)*log (K i j/K j i))=b := by
  let s := fun x : ℝ => (x-1)/(2*(x+1))
  let F := fun x : ℝ => 2*s x/9*(log ((1+s x)/(1-s x))+log x)
  have bounds x (hx : 1≤x) : 0≤s x ∧ s x<1/2 := by
    have d : 0<2*(x+1) := by linarith
    exact ⟨div_nonneg (by linarith) d.le,(div_lt_iff₀ d).mpr (by linarith)⟩
  let H := 3*exp (18*b); have eh : 1≤exp (18*b) := one_le_exp (by positivity)
  have hi : 3≤H := by dsimp only [H]; linarith only [eh]
  have hs : 1/4≤s H := (le_div_iff₀ (by linarith : 0<2*(H+1))).mpr (by linarith)
  have bh := bounds H (by linarith); have more : 1≤(1+s H)/(1-s H) :=
    (one_le_div (by linarith : 0<1-s H)).mpr (by linarith only [bh.1])
  have huge : 18*b≤log H := by
    dsimp only [H]; rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [log_nonneg (by norm_num : (1:ℝ)≤3)]
  have cap : b≤F H := by
    dsimp only [F]
    have g : 18*b≤log ((1+s H)/(1-s H))+log H := by linarith only [huge,log_nonneg more]
    nlinarith only [mul_le_mul_of_nonneg_left g (show 0≤2*s H/9 by linarith only [bh.1]),
      mul_nonneg (sub_nonneg.mpr hs) pb.le]
  have sc : ContinuousOn s (Icc 1 H) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop); intro x hx; linarith only [hx.1]
  have fc : ContinuousOn F (Icc 1 H) := by
    apply ContinuousOn.mul (sc.const_mul 2 |>.div_const 9); apply ContinuousOn.add
    · apply ContinuousOn.log
      · apply ContinuousOn.div (continuousOn_const.add sc) (continuousOn_const.sub sc)
        intro x hx; have eq := (bounds x hx.1).2; dsimp; linarith
      · intro x hx; have hh := bounds x hx.1
        exact (div_pos (by linarith only [hh.1] : 0<1+s x) (by linarith only [hh.2])).ne'
    · exact continuousOn_id.log (fun x hx => by dsimp; linarith only [hx.1])
  have f1 : F 1=0 := by simp [F,s]
  obtain ⟨x,hx,goal⟩ := intermediate_value_Icc (by linarith : (1:ℝ)≤H) fc ⟨f1.trans_le pb.le,cap⟩
  let t := s x; have h := bounds x hx.1
  have pA : 0<1+t := by linarith only [h.1]
  have pB : 0<1-t := by linarith only [h.2]
  have pC : 0<1+2*t := by linarith only [h.1]
  have pD : 0<1-2*t := by linarith only [h.2]
  let L : Fin 3 → Fin 3 → ℝ := ![![1+t,1+t,1-2*t],![1-t,1-t,1+2*t],![1,1,1]]
  let K := fun i j => L i j/3
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [K,L] <;> linarith only [pA,pB,pC,pD]
  · intro i; fin_cases i <;> norm_num [K,L,Fin.sum_univ_succ] <;> ring
  · intro j; fin_cases j <;> norm_num [K,L,Fin.sum_univ_succ] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [K,L,Fin.sum_univ_succ] <;> ring
  · have rat : (1+2*t)/(1-2*t)=x := by
      apply (div_eq_iff pD.ne').mpr; dsimp only [t,s]
      field_simp [show x+1≠0 by linarith only [hx.1]]; ring
    have val : log x=log (1+2*t)-log (1-2*t) := by rw [←rat,log_div pC.ne' pD.ne']
    have ratio i j : K i j/K j i=L i j/L j i := by dsimp only [K]; ring
    change 2*t/9*(log ((1+t)/(1-t))+log x)=b at goal; rw [val,log_div pA.ne' pB.ne'] at goal
    simp_rw [ratio]; dsimp only [K]; simp [L,Fin.sum_univ_succ,log_div,pA.ne',pB.ne']
    linear_combination goal

end MathlibExt.Probability
