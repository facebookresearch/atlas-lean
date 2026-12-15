/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRFVerifier
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgramVerifierHost

/-!
# Canonical polynomial-time verifier for the original MUL-tree RF language

The checked stack program has a uniform arithmetic budget in the raw word
length. Construct a natural-coefficient polynomial for that exact budget
and install the program in the canonical verifier host. The existing exact
certificate acceptance and witness-length theorems then imply NP membership.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram

private def HasBudgetPolynomial (f : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, p.eval n = f n

private theorem polynomial_budget_arg : HasBudgetPolynomial id := by
  exact ⟨Polynomial.X, fun n => Polynomial.eval_X⟩

private theorem polynomial_budget_const (c : ℕ) : HasBudgetPolynomial (fun _ => c) := by
  exact ⟨Polynomial.C c, fun n => Polynomial.eval_C⟩

private theorem polynomial_budget_add {f g : ℕ → ℕ}
    (hf : HasBudgetPolynomial f) (hg : HasBudgetPolynomial g) :
    HasBudgetPolynomial (fun n => f n + g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun n => by rw [Polynomial.eval_add, hp, hq]⟩

private theorem polynomial_budget_mul {f g : ℕ → ℕ}
    (hf : HasBudgetPolynomial f) (hg : HasBudgetPolynomial g) :
    HasBudgetPolynomial (fun n => f n * g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun n => by rw [Polynomial.eval_mul, hp, hq]⟩

private theorem polynomial_budget_comp {f g : ℕ → ℕ}
    (hf : HasBudgetPolynomial f) (hg : HasBudgetPolynomial g) :
    HasBudgetPolynomial (fun n => f (g n)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p.comp q, fun n => by rw [Polynomial.eval_comp, hp, hq]⟩

macro "rfBudgetArithmetic" : tactic =>
  `(tactic| repeat' first
    | apply polynomial_budget_add
    | apply polynomial_budget_mul
    | exact polynomial_budget_arg
    | apply polynomial_budget_const)

private theorem preparedTreeWordBound_polynomial : HasBudgetPolynomial preparedTreeWordBound := by
  unfold preparedTreeWordBound
  rfBudgetArithmetic

private theorem prepareTreeCost_polynomial : HasBudgetPolynomial prepareTreeCost := by
  change HasBudgetPolynomial (fun n => prepareTreeCost n)
  simp only [prepareTreeCost, prepareAuditCost, auditMaskPreparationCost, prepareEdgesCost,
    simpleEdgeScanCost, edgeKeyScanCost, prepareNatListCountsCost]
  rfBudgetArithmetic

private theorem preparedAuditCost_polynomial : HasBudgetPolynomial (fun n =>
    keepAuditCheckCost n n n n) := by
  simp only [keepAuditCheckCost, preparedMasksCost, scanFamilyCost, maskAgreementCost,
    maskBoundaryCost, maskAdjacencyCost, maskAtCost, preparedShapeCost, rawRankRowCost]
  rfBudgetArithmetic

private theorem checkedTreeCost_polynomial : HasBudgetPolynomial checkedTreeCost := by
  let keep n := keepAuditCheckCost n n n n
  have h := polynomial_budget_comp (f := keep) (g := preparedTreeWordBound)
    preparedAuditCost_polynomial preparedTreeWordBound_polynomial
  exact polynomial_budget_add (f := prepareTreeCost) (g := fun n => keep (preparedTreeWordBound n))
    prepareTreeCost_polynomial h

private theorem preparedLeafMatchCost_polynomial : HasBudgetPolynomial preparedLeafMatchCost := by
  change HasBudgetPolynomial (fun n => preparedLeafMatchCost n)
  simp only [preparedLeafMatchCost, leafCoverageCost, targetMultiplicityCost, leafRowCost,
    targetLeafCost, indexedLabelReadCost, stackFramedOnceCost, natTableLengthCheckCost]
  rfBudgetArithmetic

private theorem rfProjectedDistanceCost_polynomial :
    HasBudgetPolynomial rfProjectedDistanceCost := by
  change HasBudgetPolynomial (fun n => rfProjectedDistanceCost n)
  simp only [rfProjectedDistanceCost, projectedComparisonCost, projectedTableBound,
    wordDisagreementCost, missingWordStepCost, rightEdgeFrameCost, rightProjectedWordCost,
    mappedMaskBitCost, maskAtCost, indexedLabelReadCost, stackFramedOnceCost, outputFoldCost,
    maskAdjacencyCost, leftEdgeFrameCost, leftProjectedWordCost]
  rfBudgetArithmetic

private theorem rfLocalVerifierCost_polynomial : HasBudgetPolynomial rfLocalVerifierCost := by
  unfold rfLocalVerifierCost
  exact polynomial_budget_add (polynomial_budget_add checkedTreeCost_polynomial
    checkedTreeCost_polynomial) (polynomial_budget_add
      (polynomial_budget_comp preparedLeafMatchCost_polynomial preparedTreeWordBound_polynomial)
      (polynomial_budget_comp rfProjectedDistanceCost_polynomial preparedTreeWordBound_polynomial))

/-- **The full machine budget is an actual natural-coefficient polynomial.**

Source: derived here. -/
theorem rawAuditVerifierCost_polynomial :
    ∃ p : Polynomial ℕ, ∀ n, p.eval n = rawAuditVerifierCost n := by
  change HasBudgetPolynomial rawAuditVerifierCost
  unfold rawAuditVerifierCost
  apply polynomial_budget_add
  · rfBudgetArithmetic
  · apply polynomial_budget_comp rfLocalVerifierCost_polynomial
    rfBudgetArithmetic

/-- **The exact original RF certificate checker is canonical polynomial time.**

Source: derived here. -/
theorem isPolyTime_rawAuditCheck : MetaMathlibExt.ComplexityTheory.IsPolyTime
    (fun p : List Bool × List Bool => rawAuditCheck p.1 p.2) := by
  obtain ⟨p, hp⟩ := rawAuditVerifierCost_polynomial
  let k : Fin 171 ↪ Fin 171 := Function.Embedding.refl _
  apply isPolyTime_of_testRuns (stackRawAuditVerifier k) (List.finRange 171)
    (List.nodup_finRange 171) List.mem_finRange 0 1 (by decide) p rawAuditCheck
  intro x w
  rw [hp]
  exact stackRawAuditVerifier_run k x w

/-- **The original unrestricted encoded MUL-tree RF decision problem belongs to NP.**

Source: derived here. -/
theorem mulTreeRFDec_mem_NP : mulTreeRFDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_rawAuditCheck_polytime isPolyTime_rawAuditCheck

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
