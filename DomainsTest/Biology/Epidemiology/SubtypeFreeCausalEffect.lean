/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SubtypeFreeCausalEffect
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for subtype-free average causal effect definitions -/

namespace DomainsTest.Biology.Epidemiology.SubtypeFreeCausalEffect

open MeasureTheory
open Domains.Biology.Epidemiology.SubtypeFreeCausalEffect

example : subtypeIndicator (.subtype true) true = 1 := by simp [subtypeIndicator]
example : subtypeIndicator (.subtype false) true = 0 := by simp [subtypeIndicator]
example : subtypeIndicator .diseaseFree false = 0 := by simp [subtypeIndicator]
example : diseaseIndicator (.subtype false) = 1 := by simp [diseaseIndicator]
example : diseaseIndicator .diseaseFree = 0 := by simp [diseaseIndicator]

private def unexposed : Fin 4 → DiseaseStatus :=
  ![.diseaseFree, .subtype false, .diseaseFree, .diseaseFree]
private def exposed : Fin 4 → DiseaseStatus :=
  ![.subtype false, .subtype false, .subtype true, .diseaseFree]
private def potential : Bool → Fin 4 → DiseaseStatus
  | false => unexposed
  | true => exposed

/-- In this four-outcome example exposure creates one case of each subtype and prevents neither
subtype, so S-monotonicity holds for both subtypes. -/
example (k : Bool) : SMonotone potential k := by
  intro i
  fin_cases i <;> cases k <;> simp [potential, unexposed, exposed, subtypeIndicator]

/-- For target subtype `true`, precisely outcomes `2` and `3` are free of subtype `false` under
both exposure levels. -/
example : subtypeFreeStratum potential true = {2, 3} := by
  ext i
  fin_cases i <;> simp [subtypeFreeStratum, potential, unexposed, exposed]

/-- This concrete example also satisfies disease monotonicity for both subtypes. -/
example (k : Bool) : DMonotone potential k := by
  intro i
  fin_cases i <;> cases k <;>
    simp [potential, unexposed, exposed, subtypeIndicator, diseaseIndicator]

private def assigned : Fin 4 → Bool := ![true, false, true, false]

example : observedStatus assigned potential 0 = .subtype false := by
  simp [observedStatus, assigned, potential, exposed]

example : observedStatus assigned potential 1 = .subtype false := by
  simp [observedStatus, assigned, potential, unexposed]

section ZeroMeasure

local instance : MeasurableSpace (Fin 4) := ⊤
local instance : MeasurableSpace Unit := ⊤

private def noCovariates : Fin 4 → Unit := fun _ => ()
private noncomputable def halfPropensity : Unit → ℝ := fun _ => 1 / 2

/-- The subtype-free effect is totalized at a null principal stratum by real zero division. -/
example : subtypeFreeAverageCausalEffect (0 : Measure (Fin 4)) potential true = 0 := by
  simp [subtypeFreeAverageCausalEffect]

/-- Standardization against the zero measure gives zero. -/
example :
    standardizedSubtypeRisk (0 : Measure (Fin 4)) assigned noCovariates
      potential true true = 0 := by
  simp [standardizedSubtypeRisk]

/-- The IPTW expression against the zero measure gives zero. -/
example : iptwSubtypeRisk (0 : Measure (Fin 4)) assigned noCovariates potential halfPropensity
    true true = 0 := by
  simp [iptwSubtypeRisk]

end ZeroMeasure

end DomainsTest.Biology.Epidemiology.SubtypeFreeCausalEffect
