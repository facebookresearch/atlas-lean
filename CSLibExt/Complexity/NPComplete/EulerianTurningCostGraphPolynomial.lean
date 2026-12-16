/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphBudget
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# A polynomial witness for the exact graph-machine bound

Normalize the three arithmetic expressions separately: preparation steps, generated data
sizes, and graph-emission steps. Their coefficients are all nonnegative and the identities
are checked by semiring normalization. Composing their polynomials gives the bound used by
the canonical tokenizer and its continuation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

-- The prepared formula uses at most 1200 times the canonical framed input length.
def graphPreparedLimit (n : ℕ) : ℕ := 1200 * (12 * n)

-- Charge marker processing, formula preparation, and the verified complete graph emitter.
def graphPipelineBound (n : ℕ) : ℕ :=
  1 + prepareWithNamesBound (12 * n) (graphPreparedLimit n) +
    emitGraphBound (graphSizeMajorant (graphPreparedLimit n))

private structure BudgetPolynomial (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  exact_eval : ∃ P : Polynomial ℕ, ∀ n : ℕ, P.eval n = f n

private theorem budget_id : BudgetPolynomial (fun n => n) :=
  ⟨fun _ _ h => h, ⟨Polynomial.X, fun _ => Polynomial.eval_X⟩⟩

private theorem budget_const (c : ℕ) : BudgetPolynomial (fun _ => c) :=
  ⟨fun _ _ _ => le_rfl, ⟨Polynomial.C c, fun _ => Polynomial.eval_C⟩⟩

private theorem budget_add {f g : ℕ → ℕ} (hf : BudgetPolynomial f) (hg : BudgetPolynomial g) :
    BudgetPolynomial (fun n => f n + g n) := by
  obtain ⟨p, hp⟩ := hf.exact_eval
  obtain ⟨q, hq⟩ := hg.exact_eval
  refine ⟨fun _ _ h => Nat.add_le_add (hf.mono h) (hg.mono h), p + q, fun n => ?_⟩
  rw [Polynomial.eval_add, hp, hq]

private theorem budget_mul {f g : ℕ → ℕ} (hf : BudgetPolynomial f) (hg : BudgetPolynomial g) :
    BudgetPolynomial (fun n => f n * g n) := by
  obtain ⟨p, hp⟩ := hf.exact_eval
  obtain ⟨q, hq⟩ := hg.exact_eval
  refine ⟨fun _ _ h => Nat.mul_le_mul (hf.mono h) (hg.mono h), p * q, fun n => ?_⟩
  rw [Polynomial.eval_mul, hp, hq]

private theorem budget_comp {f g : ℕ → ℕ} (hf : BudgetPolynomial f) (hg : BudgetPolynomial g) :
    BudgetPolynomial (fun n => f (g n)) := by
  obtain ⟨p, hp⟩ := hf.exact_eval
  obtain ⟨q, hq⟩ := hg.exact_eval
  refine ⟨fun _ _ h => hf.mono (hg.mono h), p.comp q, fun n => ?_⟩
  rw [Polynomial.eval_comp, hq, hp]

private def horner : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, n => c + n * horner cs n

private theorem budget_horner (cs : List ℕ) : BudgetPolynomial (horner cs) := by
  induction cs with
  | nil => exact budget_const 0
  | cons c cs ih => exact budget_add (budget_const c) (budget_mul budget_id ih)

private def sizeCoeffs : List ℕ :=
  [10, 1976, 23250, 110040, 235544, 19656, 282888, 1848960, 6144576,
    10223424, 7105536, 2322432, 8709120, 20901888, 31352832, 26873856, 10077696]

private def emitCoeffs : List ℕ := [535, 14393, 53739, 67440, 34614, 13536, 10800, 4320]
private def prepCoeffs : List ℕ := [7059, 1581684, 13063852944, 35831808000000]

private theorem graphSizeMajorant_polynomial : BudgetPolynomial graphSizeMajorant := by
  have he : graphSizeMajorant = horner sizeCoeffs := by
    funext n
    simp only [graphSizeMajorant, graphIndexLimit, graphLayerLimit, graphWidthLimit,
      graphJunctionLimit, sizeCoeffs, horner]
    ring
  rw [he]
  exact budget_horner _

private theorem emitGraphBound_polynomial : BudgetPolynomial emitGraphBound := by
  have he : emitGraphBound = fun n => budgetTail.length + horner emitCoeffs n := by
    funext n
    simp only [emitGraphBound, graphNonemptyBound, graphFrontBound, ringPrefixBound,
      ringListStepBound, countedRingBound, graphLabelsBound, labelLiteralStepBound,
      labelOccurrenceBound, variableRecordBound, clauseBlockBound, graphWiresBound,
      graphScheduleBound, switchScheduleBound, allWireRowsBound, interiorGapBound,
      loadedGapBound, gapWireBound, graphSpokesBound, spokeListStepBound, countedSpokesBound,
      spokePairBound, spokeSlotBound, availableSpokeBound, graphCapsBound, graphCostsBound,
      costListStepBound, countedRingCostsBound, costPositionBound, geometryCostsBound,
      costCandidateBound, finishCostPairBound, graphPackingBound, emitCoeffs, horner]
    ring
  rw [he]
  exact budget_add (budget_const _) (budget_horner _)

private theorem graphPreparedLimit_polynomial : BudgetPolynomial graphPreparedLimit :=
  budget_mul (budget_const 1200) (budget_mul (budget_const 12) budget_id)

private theorem graphPipelineBound_polynomial : BudgetPolynomial graphPipelineBound := by
  have he : (fun n => 1 + prepareWithNamesBound (12 * n) (graphPreparedLimit n)) =
      horner prepCoeffs := by
    funext n
    simp only [prepareWithNamesBound, graphPreparedLimit, prepCoeffs, horner]
    ring
  have hp : BudgetPolynomial (fun n => 1 + prepareWithNamesBound (12 * n) (graphPreparedLimit n)) :=
    he.symm ▸ budget_horner _
  exact budget_add hp (budget_comp emitGraphBound_polynomial
    (budget_comp graphSizeMajorant_polynomial graphPreparedLimit_polynomial))

-- Bounding the downstream tokenizer continuation needs both properties of this one bound.
theorem graphPipelineBound_certificate : Monotone graphPipelineBound ∧
    ∃ P : Polynomial ℕ, ∀ n : ℕ, graphPipelineBound n ≤ P.eval n := by
  obtain ⟨hm, P, hP⟩ := graphPipelineBound_polynomial
  exact ⟨hm, P, fun n => (hP n).ge⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
