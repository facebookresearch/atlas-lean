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
open Finset Set
open scoped BigOperators

/-- **One interior absolute-risk reading per gap leaves exactly one possible alias direction.**
For grid atoms $0,\ldots,n$, encode a normalized law by the CDF levels $F_i$ for $i<n$.
At integer $k$ its absolute risk starts at $\sum_{i<n}(1-F_i)$ and has successive
increments $2F_i-1$. Probe gap $i$ at fraction $t_i\in(0,1)$. Let $P_k$ be the product
of $-(1-t_i)/t_i$ through the first $k$ gaps. Two candidate profiles agree at all probes
exactly when their difference is $c(P_{i+1}-P_i)/2$ with $c(P_n+1)=0$. Thus even $n$
always identifies the profile; odd $n$ does too unless the product of the odds is one.
The algebraic equivalence also holds for normalized signed profiles.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks about absolute deviations of a sign-valued
reading. A parity and product criterion for determining a finite law from interior absolute-risk
readings is proved here. -/
theorem interior_absolute_risk_probes (n : ℕ) (t : ℕ → ℝ) (ht : ∀ i < n, t i ∈ Ioo (0 : ℝ) 1) :
    let P := fun k => ∏ i∈range k,(-(1-t i)/t i)
    let node := fun (F : ℕ → ℝ) k => (∑ i∈range n,(1-F i))+(∑ i∈range k,(2*F i-1))
    let read := fun F i => (1-t i)*node F i+t i*node F (i+1)
    (∀ F G,(∀ i<n,read F i=read G i) ↔ ∃ c,c*(P n+1)=0 ∧ ∀ i<n,
      F i-G i=c*(P (i+1)-P i)/2) ∧
      (P n= -1 ↔ Odd n ∧ (∏ i∈range n,(1-t i)/t i)=1) := by
  classical
  intro P node read
  have step k : P (k+1)=P k*(-(1-t k)/t k) := prod_range_succ ..
  have diff F i : node F (i+1)=node F i+2*F i-1 := by dsimp only [node]; rw [sum_range_succ]; ring
  have endpt F G : node F n-node G n= -(node F 0-node G 0) := by
    dsimp only [node]; simp_rw [sum_sub_distrib,←mul_sum]; simp; ring
  constructor
  · intro F G; constructor
    · intro obs; let c := node F 0-node G 0
      have val k (hk : k≤n) : node F k-node G k=c*P k := by
        induction k with
        | zero => simp [P,c]
        | succ k ih =>
          have lt : k<n := by omega
          have e := obs k lt; dsimp only [read] at e
          rw [step]; field_simp [(ht k lt).1.ne']; have h := ih lt.le
          linear_combination e+(t k-1)*h
      have eq := val n le_rfl; rw [endpt] at eq; change -c=c*P n at eq
      refine ⟨c,by linarith only [eq],fun i hi => ?_⟩
      have u := val i hi.le; have v := val (i+1) (by omega); rw [diff,diff] at v
      linarith only [u,v]
    · rintro ⟨c,close,changeF⟩
      have constant k (hk : k≤n) : node F k-node G k-c*P k=node F 0-node G 0-c := by
        induction k with
        | zero => simp [P]
        | succ k ih => rw [diff,diff]; linarith only [ih (by omega),changeF k (by omega)]
      have z := constant n le_rfl; rw [endpt] at z
      have start : node F 0-node G 0=c := by linarith only [z,close]
      have eq k (hk : k≤n) : node F k-node G k=c*P k := by linarith only [start,constant k hk]
      intro i hi; have u := eq i hi.le; have v := eq (i+1) (by omega); rw [step] at v
      field_simp [(ht i hi).1.ne'] at v; dsimp only [read]; linear_combination (1-t i)*u+v
  · let B := ∏ i∈range n,(1-t i)/t i
    have pos : 0<B := prod_pos (fun i hi => div_pos (sub_pos.mpr (ht i (mem_range.mp hi)).2)
      (ht i (mem_range.mp hi)).1)
    have e : P n=(-1:ℝ)^n*B := by dsimp only [P,B]; simp_rw [neg_div]; simp [prod_neg]
    rcases Nat.even_or_odd n with ev|od
    · rw [ev.neg_one_pow,one_mul] at e
      constructor
      · intro h; exfalso; linarith only [h,e,pos]
      · rintro ⟨odd,_⟩; obtain ⟨a,ha⟩ := ev; obtain ⟨b,hb⟩ := odd; omega
    · rw [od.neg_one_pow] at e; constructor
      · intro h; exact ⟨od,by change B=1; linarith only [e,h]⟩
      · rintro ⟨_,b⟩; change B=1 at b; linarith only [b,e]

end MathlibExt.Probability
