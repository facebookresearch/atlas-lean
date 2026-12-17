/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CensoredClusterLikelihood

/-! # Tests for the censored cluster likelihood -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.GaltonWatson
open MathlibExt.Biology.Epidemiology.Superspreading
open WantedExt.Biology.CensoredClusterLikelihoodWanted

-- No cluster is smaller than its number of founders, even when the mean exceeds one.
example : nbClusterPmf 3 (1 / 2) 2 1 = 0 := by norm_num [nbClusterPmf]

-- At zero mean there are no secondary cases. Test a nonintegral dispersion.
example : nbClusterPmf 0 (1 / 2) 2 2 = 1 ∧ nbClusterPmf 0 (1 / 2) 2 3 = 0 := by
  norm_num [nbClusterPmf, Ring.choose_zero_right]

-- One completed cluster of size two and one censored at three. For geometric offspring
-- the two factors are 1/8 and 1 - (0 + 1/2 + 1/8), respectively.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Bool → ℕ → Ω → ℕ) (X : Bool → Ω → ℕ∞)
    (hlaw : ∀ i n, HasLaw (ξ i n) (nbOffspring 1 1) P)
    (hi : iIndepFun (fun j : Bool × ℕ => ξ j.1 j.2) P)
    (hm : ∀ i, AEMeasurable (X i) P)
    (ht : ∀ i, ∀ᵐ ω ∂P, ∀ n : ℕ, X i ω = (n : ℕ∞) ↔
      (∑ j : Fin n, ξ i j ω) + 1 = n ∧ IsFirstPassage 1 n (fun j => ξ i j ω)) :
    P.real {ω | X true ω = 2 ∧ 3 ≤ X false ω} = 3 / 64 := by
  have h := (censored_cluster_likelihood P 1 1 zero_le_one one_pos (fun _ => 1)
    (fun i => if i then 2 else 3) (fun _ => le_rfl) {true} {false} (by decide) (by decide)
    ξ X hlaw hi hm ht).2.2.1
  norm_num [Finset.sum_range_succ, nbClusterPmf, Ring.choose_zero_right, Ring.choose_one_right,
    Real.rpow_natCast] at h ⊢
  exact h
