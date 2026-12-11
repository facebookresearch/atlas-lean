/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.PooledLocalIndexOfSignificance

/-!
# Tests for the pooled local-index-of-significance procedure

* With indices of significance $1/2$ and $0$ for two hypotheses and level $1/10$, the ranking is
  $H_2, H_1$, the running means are $0$ and $1/4$, and the procedure rejects $H_2$ only.
* When every index of significance is $0$, the procedure rejects every hypothesis at every level
  $\alpha \ge 0$.
* When the set of true nulls is a fixed set $S$, its indicator is the conditional probability given
  any data, and the false discovery rate theorem applies with these indices of significance.
-/

open MeasureTheory MathlibExt.Probability.Statistics.MultipleTesting
open Domains.Biology.StatisticalGenetics.AssociationTests.PooledLocalIndexOfSignificance

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.PooledLocalIndexOfSignificance

-- Two hypotheses with indices `1/2` and `0` at level `1/10`: only the second is rejected.
example : pooledLISRejections ![(1 : ℝ) / 2, 0] (1 / 10) = {1} := by
  have hσ : Tuple.sort ![(1 : ℝ) / 2, 0] = Equiv.swap 0 1 := by
    refine (Tuple.eq_sort_iff.2 ⟨fun i j hij => ?_, fun i j hij hv => ?_⟩).symm
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all
  have hk : bayesFDRCount (fun i => 1 - ![(1 : ℝ) / 2, 0] (Equiv.swap 0 1 i)) (1 / 10) = 1 := by
    rw [bayesFDRCount, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ => ?_, fun n hn hn2 => ?_⟩
    · have : firstCalls 2 1 = {0} := by decide
      simp [posteriorExpectedFDR, this]
    · obtain rfl : n = 2 := by omega
      have : firstCalls 2 2 = Finset.univ := by decide
      simp [posteriorExpectedFDR, this, Fin.sum_univ_two]
      norm_num
  rw [pooledLISRejections, hσ, hk]
  decide

-- When every index of significance is `0`, every hypothesis is rejected.
example (L : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    pooledLISRejections (fun _ : Fin L => (0 : ℝ)) α = Finset.univ := by
  have hk : bayesFDRCount
      (fun i => 1 - (fun _ : Fin L => (0 : ℝ)) (Tuple.sort (fun _ : Fin L => (0 : ℝ)) i)) α = L :=
    Nat.findGreatest_eq (by simp [posteriorExpectedFDR, hα])
  rw [pooledLISRejections, hk]
  have : firstCalls L L = Finset.univ := by
    ext i
    simp [firstCalls]
  rw [this, Finset.map_univ_equiv]

-- A fixed set of true nulls: its indicator is the conditional probability given any data.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (L : ℕ)
    (S : Finset (Fin L)) {α : ℝ} (hα : 0 ≤ α) :
    ∫ _, falseDiscoveryProportion S
      (pooledLISRejections (fun j : Fin L => if j ∈ S then (1 : ℝ) else 0) α) ∂μ ≤ α := by
  have h := integral_falseDiscoveryProportion_pooledLISRejections_le (μ := μ) (L := L)
    (fun _ => ()) measurable_const (fun _ => S) (fun _ => MeasurableSet.const _)
    (fun _ j => if j ∈ S then (1 : ℝ) else 0) measurable_const (fun j => ?_) hα
  · simpa using h
  · have hconst : {ω : Ω | j ∈ S}.indicator (fun _ => (1 : ℝ)) =
        fun _ => if j ∈ S then (1 : ℝ) else 0 := by
      funext _
      by_cases hj : j ∈ S <;> simp [hj]
    rw [hconst, condExp_const (measurable_const.comap_le)]

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.PooledLocalIndexOfSignificance
