/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **An expected Hamming-weight budget fixes the maximum Boolean-word entropy.**
Let a word have $n$ Boolean coordinates, and fix $0<a\le 1/2$ (the source's endpoint $a=0$ is
left out here). Among all word laws with
mean number of ones at most $na$, the largest entropy is $n[-a\log a-(1-a)\log(1-a)]$
nats. Independent Bernoulli coordinates of bias $a$ attain it, even though competing laws
can have arbitrary dependence and can vanish on some words. An empty word is permitted.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.7, displayed entropy maximum, pp. 175–176. The exercise
states, without a proof, that for $0\le\alpha\le 1/2$ and word length $d\ge 1$ the
maximum is $d\,h(\alpha)$ and that the product law $\mathrm{Ber}(\alpha)^{\otimes d}$ attains it.
The case $n=0$, the exact mean $na$ of the optimizer and its normalization are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hamming_budget_entropy (n : ℕ) (a : ℝ) (ha : 0 < a) (hb : a ≤ 1 / 2) :
    let bit := fun b : Bool => if b then a else 1 - a
    let q := fun x : Fin n → Bool => ∏ i, bit (x i)
    let w := fun x : Fin n → Bool => ∑ i, if x i then (1:ℝ) else 0
    let H := fun p : (Fin n → Bool) → ℝ => ∑ x, -p x * log (p x)
    let mean := fun p : (Fin n → Bool) → ℝ => ∑ x, p x * w x
    (∑ x, q x) = 1 ∧ mean q = n * a ∧ H q = n * binEntropy a ∧
      IsGreatest {h | ∃ p, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ mean p ≤ n * a ∧ h = H p}
        (n * binEntropy a) := by
  classical
  intro bit q w H mean
  have b0 : 0<1-a := by linarith
  have bp b : 0<bit b := by cases b <;> assumption
  have qp x : 0<q x := prod_pos fun i _ => bp (x i)
  have bn : ∑ b, bit b=1 := by simp [bit]
  have qn : ∑ x, q x=1 := by dsimp [q]; rw [← Fintype.prod_sum]; simp_rw [bn]; simp
  have coord i : (∑ x : Fin n → Bool, q x*(if x i then (1:ℝ) else 0))=a := by
    let f := fun (j : Fin n) (b : Bool) => bit b*(if j=i then (if b then (1:ℝ) else 0) else 1)
    have prod x : (∏ j, f j (x j)) = q x*(if x i then 1 else 0) := by
      dsimp only [f,q]; rw [prod_mul_distrib]; simp
    have br j : ∑ b, f j b=if j=i then a else 1 := by by_cases e : j=i <;> simp [f,bit,e]
    simp_rw [← prod]; rw [← Fintype.prod_sum]; simp_rw [br]; simp
  have qm : mean q=n*a := by
    dsimp only [mean,w]
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [coord]
    simp
  let slope := log a-log (1-a)
  have sl : slope≤0 := sub_nonpos.mpr (log_le_log ha (by linarith))
  have logq x : log (q x)=w x*slope+n*log (1-a) := by
    rw [show q x=∏ i, bit (x i) from rfl,log_prod (fun i _ => (bp _).ne')]
    have e b : log (bit b)=(if b then 1 else 0)*slope+log (1-a) := by cases b <;> simp [bit,slope]
    simp_rw [e,sum_add_distrib,← sum_mul]; simp [w]
  have cross p (pn : ∑ x,p x=1) : (∑ x, p x*log (q x))=mean p*slope+n*log (1-a) := by
    simp_rw [logq,mul_add,← mul_assoc,sum_add_distrib,← sum_mul,pn,one_mul]; rfl
  have calcH : -(n*a*slope+n*log (1-a))=n*binEntropy a := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [negMulLog_def,slope]
    ring
  have hq : H q=n*binEntropy a := by
    dsimp only [H]
    simp_rw [neg_mul,sum_neg_distrib,cross q qn,qm,calcH]
  refine ⟨qn,qm,hq,⟨⟨q,fun x => (qp x).le,qn,qm.le,hq.symm⟩,?_⟩⟩
  rintro _ ⟨p,p0,pn,pm,rfl⟩
  have kl := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ p q (fun x _ => p0 x) (fun x _ => qp x)
  have e x : p x*log (p x/q x)=p x*log (p x)-p x*log (q x) := by
    rcases (p0 x).eq_or_lt with h|h
    · simp [← h]
    · rw [log_div h.ne' (qp x).ne',mul_sub]
  simp only [pn,qn,div_one,log_one,mul_zero,e,sum_sub_distrib,cross p pn] at kl
  dsimp only [H]; simp_rw [neg_mul,sum_neg_distrib]; linarith [mul_le_mul_of_nonpos_right pm sl]

end InformationTheory
