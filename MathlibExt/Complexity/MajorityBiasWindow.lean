/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators

/-- **Bias window for the majority of independent Bernoulli votes.**
For any positive error tolerance $e$, take $C=\sqrt{\max(1,\ln(1/e))}$. For $n>0$
independent votes of common true probability $p$, majority means strictly more than half
are true, so ties return false. If $p\le1/2-C/\sqrt n$, majority is true with probability
at most $e$. If $p\ge1/2+C/\sqrt n$, it is true with probability at least $1-e$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 8.49, p. 225, and Exercise 8.23, p. 237. The example states the
window at the two biases $1/2\pm C/\sqrt n$, and the exercise asks for its proof. The extension
to every $p$ beyond those biases follows from Remark 8.48, p. 225 (not read; unverified):
$\Pr_{\pi_p}[f=\mathrm{True}]$ increases with $p$ for a nonconstant monotone $f$. The text before
Figure 8.1, p. 224 (not read; unverified), adds that this probability goes from 0 to 1 as $p$ goes
from 0 to 1, which covers $p=0$ and $p=1$. For even $n$, counting ties as false gives one of the
majority functions that Definition 2.1, p. 43 (not read; unverified), allows. The explicit
constant is derived here. -/
theorem majority_bias_window (e : ℝ) (he : 0 < e) (n : ℕ) (hn : 0 < n)
    (p : Set.Icc (0 : ℝ) 1) :
    let μ := Measure.pi (fun _ : Fin n => bernoulliMeasure true false p)
    let C := sqrt (max 1 (log (1/e)))
    let A := {x : Fin n → Bool | (n:ℝ)/2 < ∑ i, if x i then (1:ℝ) else 0}
    ((p:ℝ) ≤ 1/2-C/sqrt n → μ.real A ≤ e) ∧
      (1/2+C/sqrt n ≤ (p:ℝ) → 1-e ≤ μ.real A) := by
  classical
  intro μ C A
  let _ : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let ν := bernoulliMeasure true false p
  let f (b : Bool) : ℝ := if b then 1 else 0
  have expf : (∫ b, f b ∂ν)=(p:ℝ) := by simp [ν,integral_bernoulliMeasure,f]
  have sg : HasSubgaussianMGF (fun b => f b-(p:ℝ)) ((1/2:ℝ≥0)^2) ν := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := f) (a := 0) (b := 1)
      (measurable_of_finite f).aemeasurable (.of_forall (by intro b; cases b <;> simp [f]))
    simpa only [expf,sub_zero,nnNorm_one] using h
  have get (s : ℝ) (hs : s=1 ∨ s= -1) :
      μ.real {x : Fin n → Bool | C*sqrt n ≤ ∑ i, s*(f (x i)-p)} ≤ e := by
    let Y := fun b => s*(f b-(p:ℝ))
    have m := (measurable_of_finite Y).aemeasurable (μ := ν)
    have sub : HasSubgaussianMGF Y ((1/2:ℝ≥0)^2) ν := by
      rcases hs with rfl|rfl
      · simpa [Y] using sg
      · rw [show Y= -(fun b => f b-(p:ℝ)) by funext b; simp [Y]]; exact sg.neg
    have prodsg i : HasSubgaussianMGF (fun x : Fin n → Bool => Y (x i)) ((1/2:ℝ≥0)^2) μ := by
      change HasSubgaussianMGF (Y ∘ Function.eval i) _ (Measure.pi fun _ : Fin n => ν)
      apply HasSubgaussianMGF.of_map (X := Y)
        (measurePreserving_eval (fun _ : Fin n => ν) i).aemeasurable
      rw [(measurePreserving_eval (fun _ : Fin n => ν) i).map_eq]; exact sub
    have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => Y) (fun _ => m))
      (s := univ) (ε := C*sqrt n) (fun i _ => prodsg i)
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg (n:ℝ)))
    apply H.trans; rw [← exp_log he]; apply exp_le_exp.mpr
    have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have cc := sq_sqrt (le_trans zero_le_one (le_max_left 1 (log (1/e))))
    change C^2=max 1 (log (1/e)) at cc
    have L := le_max_right (1:ℝ) (log (1/e)); rw [one_div,log_inv] at L cc
    simp [mul_pow,sq_sqrt nn.le,cc]; field_simp; nlinarith
  have mean (x : Fin n → Bool) : (∑ i, (f (x i)-(p:ℝ)))=(∑ i,f (x i))-n*p := by
    simp [sum_sub_distrib]
  have nn : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have sp := sqrt_pos.2 nn; have ns := sq_sqrt nn.le
  have eq : (C/sqrt n)*(n:ℝ)=C*sqrt n := by field_simp; rw [ns]
  have Am : MeasurableSet A := Set.toFinite A |>.measurableSet
  constructor
  · intro lo; apply le_trans _ (get 1 (Or.inl rfl)); apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx; change C*sqrt n ≤ ∑ i,1*(f (x i)-(p:ℝ)); simp only [one_mul,mean]
    change (n:ℝ)/2 < ∑ i,f (x i) at hx
    nlinarith only [hx,mul_le_mul_of_nonneg_right lo nn.le,eq]
  · intro hi; have bound : μ.real Aᶜ ≤ e := by
      apply le_trans _ (get (-1) (Or.inr rfl))
      apply measureReal_mono _ (measure_ne_top _ _); intro x hx
      change C*sqrt n ≤ ∑ i,(-1)*(f (x i)-(p:ℝ)); simp only [neg_one_mul,sum_neg_distrib,mean]
      have le : (∑ i,f (x i)) ≤ (n:ℝ)/2 := le_of_not_gt hx
      nlinarith only [le,mul_le_mul_of_nonneg_right hi nn.le,eq]
    rw [measureReal_compl Am,probReal_univ] at bound; linarith

end MathlibExt.Complexity
