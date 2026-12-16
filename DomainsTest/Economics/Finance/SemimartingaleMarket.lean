/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.SemimartingaleMarket

open MeasureTheory ProbabilityTheory SemimartingaleMarket
open scoped NNReal ENNReal

local instance : MeasurableSpace Unit := ⊤
local instance : MeasurableSingletonClass Unit := ⟨fun _ => trivial⟩

private def fullFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
  Filtration.const ℝ≥0 inferInstance le_rfl

private noncomputable def cashMarket : Market Unit where
  measure := Measure.dirac ()
  probability := inferInstance
  filtration := fullFiltration
  rightContinuous := ⟨fun t => fullFiltration.rightCont.le t⟩
  initialTrivial E _ := by
    by_cases h : () ∈ E
    · right
      have hE : E = Set.univ := by ext u; cases u; simp [h]
      simp [hE]
    · left
      have hE : E = ∅ := by ext u; cases u; simp [h]
      simp [hE]
  horizon := fun _ => (1 : ℝ≥0)
  horizonStopping := isStoppingTime_const _ (1 : ℝ≥0)
  horizonFinite := ae_of_all _ fun _ => by simp
  horizonFull := IsStoppingTime.measurableSpace_const _ _
  price := fun _ _ => 2
  priceStopped := ae_of_all _ fun _ _ => rfl
  integration := IntegrationModel.constantPrice _ _ _ 2

example : cashMarket.IsAdmissible 1 (fun _ _ => 0) :=
  cashMarket.cash_admissible zero_le_one

-- Unit cash is a deflator for the constant-price market: every allowed wealth path is constant.
example : cashMarket.IsEquivalentLocalMartingaleDeflator 1 := by
  refine ⟨ae_of_all _ fun _ _ => rfl, ae_of_all _ fun _ => by simp [stoppedValue], ?_⟩
  intro X hX
  obtain ⟨_, x, θ, _, hEq⟩ := hX
  change ∀ᵐ ω ∂Measure.dirac (), ∀ t, X t ω = cashMarket.wealth x θ t ω at hEq
  rw [ae_dirac_eq, Filter.eventually_pure] at hEq
  have hx : X = fun _ _ => x := by
    funext t ω
    cases ω
    have h := hEq t
    change X t () = x + 0 at h
    simpa using h
  rw [hx, one_mul]
  have : IsProbabilityMeasure cashMarket.measure := cashMarket.probability
  refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top _ _, ?_⟩
  intro n
  simpa using martingale_const cashMarket.filtration cashMarket.measure x

-- A positive payoff could be hedged from enough cash, but cannot be hedged from every capital.
example : cashMarket.NA1 := by
  rintro ⟨ξ, hξ⟩
  have hpos : 0 < ξ () := by
    by_contra! h
    have hz : {ω : Unit | 0 < ξ ω} = ∅ := by
      ext u
      cases u
      simp [not_lt_of_ge h]
    simpa [hz] using hξ.2.2.1
  obtain ⟨θ, _, h⟩ := hξ.2.2.2 (ξ () / 2) (by positivity)
  change ∀ᵐ ω ∂Measure.dirac (),
    ξ ω ≤ stoppedValue (cashMarket.wealth (ξ () / 2) θ) cashMarket.horizon ω at h
  rw [ae_dirac_eq, Filter.eventually_pure] at h
  change ξ () ≤ ξ () / 2 + 0 at h
  linarith
