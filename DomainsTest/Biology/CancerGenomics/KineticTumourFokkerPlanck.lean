/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck
import Mathlib.Tactic.NormNum

/-! Tests for the equilibrium statement at `μ = σ = x_L = 1`: Gompertz uniqueness and thin
tails, von Bertalanffy uniqueness and fat tails at `δ = -1` (shape `k = 2`), and the Gompertz
limit. -/

@[expose] public section

open Domains.Biology.CancerGenomics.KineticTumourGrowth
open Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck
open Real MeasureTheory Filter Topology Set

namespace DomainsTest.Biology.CancerGenomics.KineticTumourFokkerPlanck

theorem amorosoShape_one_one_neg_one : amorosoShape 1 1 (-1) = 2 := by
  norm_num [amorosoShape]

-- Gompertz growth: the equilibrium is the lognormal law, which has a finite fifth moment.
example (f : ℝ → ℝ) (hf : IsNoFluxEquilibrium 1 1 1 0 f) :
    f 3 = lognormalEquilibrium 1 1 1 3 ∧
      IntegrableOn (fun x => x ^ (5 : ℝ) * lognormalEquilibrium 1 1 1 x) (Ioi 0) := by
  obtain ⟨⟨-, huniq, hmom⟩, -, -⟩ :=
    fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos
  exact ⟨huniq f hf (show (3 : ℝ) ∈ Ioi 0 by norm_num), hmom 5⟩

-- von Bertalanffy growth at `δ = -1`: the equilibrium is the Amoroso law with shape `2`, whose
-- first moment is finite and whose second moment is infinite.
example (f : ℝ → ℝ) (hf : IsNoFluxEquilibrium 1 1 1 (-1) f) :
    f 3 = amorosoEquilibrium 1 1 1 (-1) 3 ∧
      IntegrableOn (fun x => x ^ (1 : ℝ) * amorosoEquilibrium 1 1 1 (-1) x) (Ioi 0) ∧
      ¬ IntegrableOn (fun x => x ^ (2 : ℝ) * amorosoEquilibrium 1 1 1 (-1) x) (Ioi 0) := by
  obtain ⟨-, hvb, -⟩ :=
    fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos
  obtain ⟨-, huniq, htail⟩ := hvb (-1) (by norm_num)
  refine ⟨huniq f hf (show (3 : ℝ) ∈ Ioi 0 by norm_num), (htail 1).mpr ?_, fun h => ?_⟩
  · rw [amorosoShape_one_one_neg_one]; norm_num
  · have := (htail 2).mp h
    rw [amorosoShape_one_one_neg_one] at this
    exact lt_irrefl _ this

-- The closed-form equilibria are equilibria.
example : IsNoFluxEquilibrium 1 1 1 (-1) (amorosoEquilibrium 1 1 1 (-1)) :=
  ((fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos).2.1
    (-1) (by norm_num)).1

-- The Gompertz limit at `x = 2`.
example : Tendsto (fun δ => amorosoEquilibrium 1 1 1 δ 2) (𝓝[<] 0)
    (𝓝 (lognormalEquilibrium 1 1 1 2)) :=
  (fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos).2.2 2
    (by norm_num)

end DomainsTest.Biology.CancerGenomics.KineticTumourFokkerPlanck
