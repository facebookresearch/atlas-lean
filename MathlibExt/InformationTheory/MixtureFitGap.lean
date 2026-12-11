/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Set

/-- **A component score bounds the remaining error in a mixture fit.**
On finite nonempty observation and component spaces, let $p$ be a positive target law and
let each component $K_j$ be a positive law. Given any current mixture $m$ with probability
weights $w$, compute $s_j=\sum_x p(x)K_j(x)/m(x)$. The best KL divergence over all mixing
weights lies between $D(p\Vert m)-\log(\max_j s_j)$ and $D(p\Vert m)$, in nats. The current
weights average the scores to one, so a largest score of one certifies global optimality.
Components may have zero mixing weight.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §5, (5.31)–(5.32), pp. 103–104. The book gives a sandwich estimate for a
mixture-fitting iterate using the logarithm of an essential supremum. The finite
positive-component version in nats for any current mixing weights and the score-averaging
identity are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixture_fit_gap {X J : Type*} [Fintype X] [Fintype J] [Nonempty J]
    (p : X → ℝ) (K : J → X → ℝ) (hp : ∀ x, 0 < p x) (pn : ∑ x, p x = 1)
    (hk : ∀ j x, 0 < K j x) (kn : ∀ j, ∑ x, K j x = 1) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (wn : ∑ j, w j = 1) :
    let m := fun (u : J → ℝ) x => ∑ j, u j * K j x
    let D := fun u => ∑ x, p x * log (p x / m u x)
    let score := fun j => ∑ x, p x * (K j x / m w x)
    let top := univ.sup' univ_nonempty score
    let costs := {v | ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ (∑ j, u j) = 1 ∧ v = D u}
    (∑ x, m w x) = 1 ∧ (∑ j, w j * score j) = 1 ∧
      D w - log top ≤ sInf costs ∧ sInf costs ≤ D w := by
  classical
  intro m D score top costs
  have mixpos u (hu : ∀ j, 0 ≤ u j) (un : ∑ j, u j = 1) x : 0 < m u x := by
    have ex : ∃ j, 0 < u j := by
      by_contra! h; have := sum_nonpos (s := univ) fun j _ => h j; linarith
    obtain ⟨j,hj⟩ := ex
    exact sum_pos' (fun j _ => mul_nonneg (hu _) (hk _ _).le) ⟨j, mem_univ _, mul_pos hj (hk _ _)⟩
  have avg (u : J → ℝ) : (∑ j, u j * score j) = ∑ x, p x * (m u x / m w x) := by
    dsimp only [score,m]; simp_rw [mul_sum,sum_div,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro j _; ring
  have mp := mixpos w hw wn
  have wavg : (∑ j, w j * score j) = 1 := by simp_rw [avg, div_self (mp _).ne', mul_one, pn]
  have bound (u : J → ℝ) (hu : ∀ j, 0 ≤ u j) (un : ∑ j, u j = 1) : (∑ j, u j * score j) ≤ top := by
    calc _ ≤ ∑ j, u j * top := sum_le_sum fun j _ =>
           mul_le_mul_of_nonneg_left (le_sup' score (mem_univ j)) (hu j)
         _ = top := by rw [← sum_mul,un,one_mul]
  have tp : 0 < top := lt_of_lt_of_le zero_lt_one (wavg ▸ bound w hw wn)
  have lower : ∀ v ∈ costs, D w - log top ≤ v := by
    rintro _ ⟨u,hu,un,rfl⟩
    have up := mixpos u hu un
    have pt x : p x * log (p x/m w x) - p x * log (p x/m u x) - p x * log top ≤
        p x * ((m u x/m w x)/top - 1) := by
      have le := log_le_sub_one_of_pos (div_pos (div_pos (up x) (mp x)) tp)
      rw [log_div (div_pos (up x) (mp x)).ne' tp.ne',log_div (up x).ne' (mp x).ne'] at le
      rw [log_div (hp x).ne' (mp x).ne',log_div (hp x).ne' (up x).ne']
      nlinarith [mul_le_mul_of_nonneg_left le (hp x).le]
    have z := sum_le_sum (s := univ) fun x _ => pt x
    simp only [mul_sub,mul_one,← mul_div_assoc,sum_sub_distrib,← sum_mul,pn,one_mul,← sum_div] at z
    have av := bound u hu un; rw [avg] at av; simp_rw [← mul_div_assoc] at av
    dsimp only [D]; linarith [(div_le_one tp).mpr av]
  have ne : D w ∈ costs := ⟨w,hw,wn,rfl⟩
  refine ⟨?_,wavg,le_csInf ⟨_,ne⟩ lower,csInf_le ⟨_,lower⟩ ne⟩
  dsimp only [m]; rw [sum_comm]; simp_rw [← mul_sum,kn,mul_one,wn]

end InformationTheory
