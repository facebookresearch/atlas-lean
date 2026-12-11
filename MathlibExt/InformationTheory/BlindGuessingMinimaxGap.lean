/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace InformationTheory

open Finset Filter
open scoped ENNReal Topology

/-- **Blind guessing separates minimax risk from worst Bayes risk.**
A player chooses a natural number without data and incurs unit loss exactly when the guess
is strictly below the unknown natural number. Even with randomized guesses the infimum of
the worst risk is one. For each probability law on the unknown number, however, the infimum
of average risk is zero, so taking the supremum over priors still gives zero. The prior and
the randomized guess are independent; no bound on either number is imposed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.3, Example 28.3, p. 565. Indexing starts at zero rather than one.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_guessing_minimax_gap :
    let loss := fun (d : PMF ℕ) (t : ℕ) => ∑ k ∈ range t, d k
    let avg := fun (p d : PMF ℕ) => ∑' t, p t * loss d t
    (⨅ d : PMF ℕ, ⨆ t, loss d t) = 1 ∧ (∀ p : PMF ℕ, (⨅ d : PMF ℕ, avg p d) = 0) ∧
      (⨆ p : PMF ℕ, ⨅ d : PMF ℕ, avg p d) = 0 := by
  classical
  intro loss avg
  have bound (d : PMF ℕ) : (⨆ t, loss d t) = 1 := by
    change (⨆ t, ∑ k ∈ range t, d k) = 1
    rw [← ENNReal.tsum_eq_iSup_nat,d.tsum_coe]
  have zero (p : PMF ℕ) : (⨅ d : PMF ℕ, avg p d) = 0 := by
    have tail k : avg p (PMF.pure k) = 1 - ∑ t ∈ range (k+1), p t := by
      have e t : loss (PMF.pure k) t = if k<t then 1 else 0 := by simp [loss,PMF.pure_apply,eq_comm]
      have small : (∑' t, if t≤k then p t else 0) = ∑ t ∈ range (k+1), p t := by
        rw [tsum_eq_sum (s := range (k+1)) (fun i hi => ite_eq_right (by simpa using hi))]
        exact sum_congr rfl fun i hi => ite_eq_left (by simpa using hi)
      have fin : (∑ t ∈ range (k+1), p t) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
        (by rw [← bound p]; exact le_iSup (fun t : ℕ => loss p t) (k+1))
      apply ENNReal.eq_sub_of_add_eq fin; dsimp only [avg]; simp_rw [e,mul_ite,mul_one,mul_zero]
      rw [← small,← tsum_add,← p.tsum_coe]; apply tsum_congr; intro i; by_cases h : i≤k
      · simp [h,not_lt.mpr h]
      · simp [h,lt_of_not_ge h]
    have le k : (⨅ d : PMF ℕ, avg p d) ≤ 1 - ∑ t ∈ range (k+1), p t :=
      tail k ▸ iInf_le _ (PMF.pure k)
    apply le_antisymm _ bot_le
    have lim := (ENNReal.tendsto_nat_tsum p).comp (tendsto_add_atTop_nat 1)
    rw [p.tsum_coe] at lim
    have l := (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp lim
    change (⨅ d : PMF ℕ, avg p d) ≤ 0
    have lim0 : Tendsto (fun k => 1 - ∑ t ∈ range (k+1), p t) atTop (𝓝 0) := by
      simpa only [Function.comp_def,tsub_self] using l
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds lim0 le
  simp [bound,zero]

end InformationTheory
