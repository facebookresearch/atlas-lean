/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.TwoDoseMeaslesEndemic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the two-dose measles endemic equilibrium

The examples in `DomainsTest.Biology.Epidemiology.TwoDoseMeaslesEndemic` test transmission
rates below, at and above the threshold, the explicit endemic state, uniqueness, feasibility,
the quartic coefficients and the decoupled eigenvalue. All demographic and transition rates
are strictly positive.
-/

namespace DomainsTest.Biology.Epidemiology.TwoDoseMeaslesEndemic

open WantedExt.Biology.TwoDoseMeaslesThresholdWanted
open WantedExt.Biology.TwoDoseMeaslesEndemicWanted

private def params (β : ℝ) : Params where
  N := 10
  μ := 1
  η := 1
  ρ := 1
  σ := 1
  ω := 1
  β := β
  α := 1
  γ := 1
  δ := 1

private theorem admissible (β : ℝ) (hβ : 0 < β) : (params β).Admissible := by
  constructor <;> norm_num [params, hβ]

private theorem reproduction_value (β : ℝ) (hβ : 0 < β) : (params β).R0 = β := by
  have h := (endemic_equilibrium (params β) (admissible β hβ) (by norm_num [params])).2.1
  norm_num [params, Params.diseaseFree, Params.D] at h
  exact h

public theorem no_endemic_below_threshold :
    ¬ ∃ e : State,
      ({ N := 10, μ := 1, η := 1, ρ := 1, σ := 1, ω := 1, β := 1 / 2,
         α := 1, γ := 1, δ := 1 } : Params).field e = 0 ∧ 0 < e 4 := by
  change ¬ ∃ e : State, (params (1 / 2)).field e = 0 ∧ 0 < e 4
  rw [(endemic_equilibrium _ (admissible _ (by norm_num)) (by norm_num [params])).2.2.1,
    reproduction_value _ (by norm_num)]
  norm_num

example : ¬ ∃ e : State, (params 1).field e = 0 ∧ 0 < e 4 := by
  rw [(endemic_equilibrium _ (admissible _ (by norm_num)) (by norm_num [params])).2.2.1,
    reproduction_value _ (by norm_num)]
  norm_num

example : (params 2).field (endemicState (params 2)) = 0 ∧
    0 < endemicState (params 2) 4 ∧ endemicState (params 2) ∈ (params 2).feasible := by
  have hR : 1 < (params 2).R0 := by rw [reproduction_value _ (by norm_num)]; norm_num
  have h := (endemic_equilibrium _ (admissible _ (by norm_num))
    (by norm_num [params])).2.2.2.2 hR
  exact ⟨h.1, h.2.1, h.2.2.1⟩

example (e : State) (he : (params 2).field e = 0) (hi : 0 < e 4) :
    e = ![3, 1, 1 / 2, 5 / 2, 5 / 6] := by
  rw [(endemic_equilibrium _ (admissible _ (by norm_num))
    (by norm_num [params])).2.2.2.1 e he hi]
  have hR := reproduction_value 2 (by norm_num)
  funext i
  fin_cases i <;> simp only [endemicState, hR] <;> norm_num [params, Params.D]

example : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧
    (jacobian (params 2) (endemicState (params 2))).charpoly =
      (Polynomial.X + Polynomial.C 2) * endemicQuartic 30 a₁ a₂ (35 / 3) := by
  have hR := reproduction_value 2 (by norm_num)
  have hRgt : 1 < (params 2).R0 := by rw [hR]; norm_num
  obtain ⟨a₀, a₁, a₂, a₃, _, h₁, h₂, _, hp, h₀, h₃, _⟩ :=
    ((endemic_equilibrium _ (admissible _ (by norm_num))
      (by norm_num [params])).2.2.2.2 hRgt).2.2.2.2
  have hI : endemicState (params 2) 4 = 5 / 6 := by
    simp only [endemicState, hR]
    norm_num [params, Params.D]
  have h₀' : a₀ = 30 := by rw [h₀, hI]; norm_num [params]
  have h₃' : a₃ = 35 / 3 := by rw [h₃, hI]; norm_num [params]
  refine ⟨a₁, a₂, h₁, h₂, ?_⟩
  rw [h₀', h₃'] at hp
  convert hp using 1
  norm_num [params]

example : (-2 : ℂ) ∈ spectrum ℂ
    ((jacobian (params 2) (endemicState (params 2))).map (algebraMap ℝ ℂ)) := by
  have hR : 1 < (params 2).R0 := by rw [reproduction_value _ (by norm_num)]; norm_num
  obtain ⟨a₀, a₁, a₂, a₃, _, _, _, _, _, _, _, hs⟩ :=
    ((endemic_equilibrium _ (admissible _ (by norm_num))
      (by norm_num [params])).2.2.2.2 hR).2.2.2.2
  rw [hs]
  apply Set.mem_union_left
  norm_num [params]

end DomainsTest.Biology.Epidemiology.TwoDoseMeaslesEndemic
