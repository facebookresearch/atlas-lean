/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HistoryMatchingNullspace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.FlowsheetObservability
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Map

/-!
# Tests for nullspace ambiguity in history matching

The concrete three-cell linear maps exercise the kernel and inventory obstruction,
strictly positive ambiguous fields, a nonzero identifiable contrast, and failure of
inventory identification from noisy observation laws.

The coordinate map `MathlibExtTest.Probability.HistoryMatchingNullspace.cell` defines
`MathlibExtTest.Probability.HistoryMatchingNullspace.readings`,
`MathlibExtTest.Probability.HistoryMatchingNullspace.inventory`, and
`MathlibExtTest.Probability.HistoryMatchingNullspace.contrast`. The specialization
`MathlibExtTest.Probability.HistoryMatchingNullspace.model` supplies the conclusions
used by the examples.

## Main results

* `MathlibExtTest.Probability.HistoryMatchingNullspace.positiveInventoryAmbiguity`
  derives strictly positive fields with equal well observations and unequal inventories.

The examples specialize
`MathlibExt.Probability.HistoryMatchingNullspace.historyMatchingNullspaceAmbiguity`
in `MathlibExtTest.Probability.HistoryMatchingNullspace` and derive failures of
inventory identification on both a noiseless fiber and an observation-law fiber.

## References

* J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6
  (version 6.11), Appendix A.4.2, the kernel of a matrix, https://www.jirka.org/diffyqs/.
-/

open MeasureTheory
open scoped Matrix

namespace MathlibExtTest.Probability.HistoryMatchingNullspace

private abbrev cell (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i

private abbrev readings : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![cell 0 + cell 1, cell 1 + cell 2]

private abbrev inventory : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := cell 0 + cell 1 + cell 2

private abbrev contrast : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := cell 0 - cell 2

private abbrev model :=
  MathlibExt.Probability.HistoryMatchingNullspace.historyMatchingNullspaceAmbiguity
    readings inventory contrast
    (fun x => by ext i; fin_cases i <;> rfl) (fun _ => rfl) (fun _ => rfl)

example : LinearMap.ker readings = Submodule.span ℝ {![1, -1, 1]} ∧
    inventory ![1, -1, 1] ≠ 0 ∧
    ¬ LinearMap.ker readings ≤ LinearMap.ker inventory ∧
    LinearMap.ker readings ≤ LinearMap.ker contrast := by
  obtain ⟨hk, hv, hn, _, _, _, _, _, _, _, hd, _⟩ := model
  exact ⟨hk, hv, hn, hd⟩

example : ∃ x y : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
    readings x = ![2, 2] ∧ readings y = ![2, 2] ∧
    inventory x = 3 ∧ inventory y = 7/2 ∧ inventory x ≠ inventory y := by
  obtain ⟨_, _, _, hx, hy, hlx, hly, hpx, hpy, _⟩ := model
  refine ⟨![1, 1, 1], ![3/2, 1/2, 3/2], hpx, hpy, hx, hy, hlx, hly, ?_⟩
  rw [hlx, hly]
  norm_num

example : ¬ ∀ x, readings x = ![2, 2] → inventory x = 3 := by
  obtain ⟨_, _, _, _, hy, _, hly, _⟩ := model
  intro h
  have heq := h ![3/2, 1/2, 3/2] hy
  rw [hly] at heq
  norm_num at heq

/-- `MathlibExtTest.Probability.HistoryMatchingNullspace.positiveInventoryAmbiguity`
derives strictly positive fields with equal well observations and unequal inventories
in the concrete three-cell model. -/
public theorem positiveInventoryAmbiguity :
    ∃ x y : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      x 0 + x 1 = y 0 + y 1 ∧ x 1 + x 2 = y 1 + y 2 ∧
      x 0 + x 1 + x 2 ≠ y 0 + y 1 + y 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := model
  obtain ⟨x, y, hx, hy, hxy, htotal⟩ := h
  exact ⟨x, y, hx, hy, congrArg (fun z => z 0) hxy,
    congrArg (fun z => z 1) hxy, htotal⟩

example : (∀ x, contrast x = (readings x) 0 - (readings x) 1) ∧
    readings ![4, 2, 1] = readings ![9/2, 3/2, 3/2] ∧
    contrast ![4, 2, 1] = contrast ![9/2, 3/2, 3/2] ∧
    contrast ![4, 2, 1] = 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hreconstruct, hcontrast, _⟩ := model
  have hxy : readings ![4, 2, 1] = readings ![9/2, 3/2, 3/2] := by
    ext i
    fin_cases i <;> norm_num [readings, cell, LinearMap.pi_apply]
  refine ⟨hreconstruct, hxy, hcontrast _ _ hxy, ?_⟩
  norm_num [contrast, cell]

example (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] :
    Measure.map (fun e => readings ![1, 1, 1] + e) μ =
      Measure.map (fun e => readings ![3/2, 1/2, 3/2] + e) μ ∧
    ¬ ∀ x y, Measure.map (fun e => readings x + e) μ =
      Measure.map (fun e => readings y + e) μ → inventory x = inventory y := by
  obtain ⟨_, _, _, _, _, hlx, hly, _, _, _, _, _, _, hnoise⟩ := model
  refine ⟨hnoise μ, ?_⟩
  intro h
  have heq := h ![1, 1, 1] ![3/2, 1/2, 3/2] (hnoise μ)
  rw [hlx, hly] at heq
  norm_num at heq

end MathlibExtTest.Probability.HistoryMatchingNullspace
