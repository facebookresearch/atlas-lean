/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Two draws without replacement: exact Pearson and variation gaps after coloring.**
For an urn of size $N>1$, let $p_i$ be the fraction of balls of color $i$, omitting empty
colors. Compare the observed ordered color pair without replacement to two independent
colors of law $p$. The Pearson divergence is $(q-1)/(N-1)^2$ for $q$ occupied colors:
only their number matters. The total variation is instead $(1-\sum_i p_i^2)/(N-1)$.
The identity uses the actual finite-population correction on the diagonal; the algebra
also holds for positive weights without an integrality assumption.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.51, p. 186, compares samples of colors from an urn with iid
samples via relative entropy. The two exact distances for a pair are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_draw_urn_divergences {C : Type*} [Fintype C] [DecidableEq C]
    (N : ℝ) (hN : 1 < N) (p : C → ℝ) (hp : ∀ i, 0 < p i) (one : ∑ i, p i = 1) :
    let P := fun i j => p i * (N * p j - if j = i then 1 else 0) / (N - 1)
    let Q := fun i j => p i * p j
    (∑ i, ∑ j, (P i j - Q i j)^2 / Q i j) = ((Fintype.card C : ℝ) - 1) / (N - 1)^2 ∧
      (∑ i, ∑ j, |P i j - Q i j|) / 2 = (1 - ∑ i, (p i)^2) / (N - 1) := by
  intro P Q
  let t := N - 1
  have ht : 0 < t := sub_pos.mpr hN
  have e i j : P i j - Q i j = p i * (p j - if j=i then 1 else 0)/t := by
    dsimp [P,Q,t]; field_simp [sub_ne_zero.mpr hN.ne']; ring
  have bound i : p i ≤ 1 := one ▸ single_le_sum (s := univ) (fun j _ => (hp j).le) (mem_univ i)
  have cell i j : (P i j-Q i j)^2 / Q i j =
      (p i * p j + if j=i then 1-2*p i else 0)/t^2 := by
    rw [e]; by_cases h : j=i
    · subst j; simp only [ite_true,Q]; field_simp [(hp i).ne',ht.ne']; ring
    · simp only [ite_eq_right h,Q,sub_zero,add_zero]; field_simp [(hp i).ne',(hp j).ne',ht.ne']
  have dist i j : |P i j-Q i j| =
      (p i * p j + if j=i then p i*(1-2*p i) else 0)/t := by
    rw [e,abs_div,abs_mul,abs_of_pos (hp i),abs_of_pos ht]; by_cases h : j=i
    · subst j; simp only [ite_true,abs_of_nonpos (sub_nonpos.mpr (bound i))]; ring
    · simp [h,abs_of_pos (hp j)]
  have row i : (∑ j, (P i j-Q i j)^2/Q i j) = (1-p i)/t^2 := by
    simp_rw [cell]; rw [←sum_div,sum_add_distrib,←mul_sum,one]; simp; ring
  have row' i : (∑ j, |P i j-Q i j|) = (2*p i-2*(p i)^2)/t := by
    simp_rw [dist]; rw [←sum_div,sum_add_distrib,←mul_sum,one]; simp; ring
  constructor
  · simp_rw [row]; rw [←sum_div,sum_sub_distrib,one]; simp [t]
  · simp_rw [row']; rw [←sum_div,sum_sub_distrib,←mul_sum,←mul_sum,one]; change _ = _ / t; ring

end InformationTheory
