/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **A downward shift from fixing a monotone block is limited by its nonempty probability.**
Let $I$ be a finite block of bits and let bit $i$ be true with probability $p_i\in[0,1]$,
independently; endpoint biases $0$ and $1$ are allowed. A set $S\subseteq I$ of true bits then
has probability $w(S)=\prod_{i\in S}p_i\prod_{i\notin S}(1-p_i)$. Let $F(S)\in[0,1]$ be
monotone in $S$, let $\mu=\sum_S w(S)F(S)$ be its unconditional mean under this product law,
and let $d=1-\prod_i(1-p_i)$. Then:
* $\mu-F(S)\le d$ for every $S$;
* for every $S$ with $|F(S)-\mu|>d$, $|F(S)-\mu|\le F(I)-\mu$;
* $d\le\sum_i p_i$ (the union bound);
* the indicator of a nonempty set has mean exactly $d$, so forcing the block all false attains
  the downward bound for that indicator.

Here $F(S)$ is the value with the block forced to $S$, not a conditional mean: the statements
hold even for an $S$ of probability zero, where conditioning on $S$ is undefined.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.40, pp. 322–323, which asks for an all-true restriction
boosting a monotone function in the sparse-bias regime. Starting from a restriction with known
absolute boost, the exact finite bound that excludes a downward shift is proved here for
possibly unequal block biases; the Bourgain existence theorem is not reproved. -/
theorem sparse_bias_booster_direction {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (F : Finset I → ℝ)
    (rangeF : ∀ s, F s ∈ Set.Icc (0 : ℝ) 1)
    (mon : Monotone F) :
    let w := fun s : Finset I => (∏ i∈s,p i)*∏ i∈sᶜ,(1-p i)
    let avg := ∑ s,w s*F s
    let d := 1-∏ i,(1-p i)
    (∀ s, avg-F s≤d) ∧ (∀ s, d < |F s-avg| → |F s-avg|≤F univ-avg) ∧
      d≤∑ i,p i ∧ (∑ s,w s*(if s=∅ then 0 else 1))=d := by
  classical
  intro w avg d
  have mass : ∑ s,w s=1 := by rw [← Fintype.prod_add]; simp
  have pos s : 0≤w s := mul_nonneg (prod_nonneg fun i _ => (hp i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)
  have empty : w ∅=∏ i,(1-p i) := by simp [w]
  have hit : (∑ s,w s*(if s=∅ then 0 else 1))=d := by
    have split (s : Finset I) : w s*(if s=∅ then 0 else 1)=w s-(if s=∅ then w s else 0) := by
      split_ifs <;> ring
    simp_rw [split,sum_sub_distrib,mass,sum_ite_eq',empty]; simp [d]
  have lower s : avg-F s≤d := by
    have shift : avg-F s=∑ t,w t*(F t-F s) := by
      dsimp only [avg]; simp_rw [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul]
    rw [shift,← hit]; apply sum_le_sum; intro t _; apply mul_le_mul_of_nonneg_left _ (pos t)
    split_ifs with h
    · subst t; exact sub_nonpos.mpr (mon (empty_subset _))
    · linarith [(rangeF t).2,(rangeF s).1]
  have union (s : Finset I) : 1-(∏ i∈s,(1-p i))≤∑ i∈s,p i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]; have h : (∏ j∈s,(1-p j))≤1 :=
        prod_le_one₀ (fun j _ => sub_nonneg.mpr (hp j).2) (fun j _ => by linarith [(hp j).1])
      nlinarith only [ih,mul_le_mul_of_nonneg_left h (hp i).1]
  refine ⟨lower,?_,union univ,hit⟩; intro s h
  rcases le_total (F s) avg with neg|positive
  · rw [abs_of_nonpos (sub_nonpos.mpr neg)] at h; linarith [lower s]
  · rw [abs_of_nonneg (sub_nonneg.mpr positive)]; exact sub_le_sub_right (mon (subset_univ _)) _

end MathlibExt.Complexity
