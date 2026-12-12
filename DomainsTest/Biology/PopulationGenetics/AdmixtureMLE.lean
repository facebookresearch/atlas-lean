/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Admixture.AdmixtureExperiment
import Domains.Biology.PopulationGenetics.Admixture.TwoPopulationAnchors
import Domains.Biology.PopulationGenetics.Admixture.MarkerRigidity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! Regressions for diploid probabilities, the two-anchor correction, and padding. -/

open Matrix Set
open scoped ENNReal

namespace DomainsTest.Biology.PopulationGenetics.AdmixtureMLE

open Domains.Biology.PopulationGenetics.AdmixtureMLE

private noncomputable def fit : Factors (Fin 1) (Fin 2) (Fin 2) :=
  ⟨!![1 / 4, 3 / 4], !![0, 1; 1, 1 / 3]⟩

private def sample : Fin 1 → Fin 2 → Fin 3 := fun _ j => if j = 0 then 1 else 2

-- Each cell gets a different mixed probability; the heterozygote multiplier
-- contributes exactly once, and the cells combine by a product.
example : success fit 0 0 = 3 / 4 ∧ success fit 0 1 = 1 / 2 ∧
    likelihood fit sample = 3 / 32 := by
  norm_num [success, fit, likelihood, sample, genotypeMass, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.prod_univ_two, Fin.prod_univ_succ]

private def pureZero : Factors (Fin 1) (Fin 1) (Fin 1) := ⟨fun _ _ => 1, fun _ _ => 0⟩

example : logLikelihood pureZero (fun _ _ => 1) = ⊥ ∧
    likelihood pureZero (fun _ _ => 0) = 1 := by
  have hc : success pureZero 0 0 = 0 := by
    unfold success
    rw [Matrix.mul_apply]
    simp [pureZero]
  norm_num [logLikelihood, likelihood, genotypeMass, Fin.prod_univ_succ, hc]

example : diploidKL 1 0 = ∞ ∧ diploidKL 0 0 = 0 ∧ diploidKL 1 1 = 0 := by
  norm_num [diploidKL]

-- A true all-reference genotype has finite KL against a mixed candidate;
-- reversing the laws assigns zero probability to some true outcomes.
example : diploidKL 1 (1 / 2) = ENNReal.ofReal (2 * Real.log 2) ∧
    diploidKL (1 / 2) 1 = ∞ := by
  norm_num [diploidKL]

private def pureQ (i : Fin 2) : ℝ := if i = 0 then 1 else 0
private noncomputable def firstOnly (j : Fin 2) : ℝ := if j = 0 then 1 else 0

-- The printed two population-one anchors do not force the identity: a positive
-- lower off-diagonal coordinate is feasible under the actual inverse constraints.
example : OrientedAdmissible pureQ firstOnly (fun _ => 1 / 2) 0 (1 / 4) ∧
    Anchor (firstOnly 0) (1 / 2) ∧ Anchor (firstOnly 1) (1 / 2) := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [pureQ, shiftedAncestry]
  · intro j
    fin_cases j <;> norm_num [firstOnly, inverseMarker]
  · norm_num [Anchor, firstOnly]
  · norm_num [Anchor, firstOnly]

-- The admissible non-permutation moves the second pure ancestry to 1/4;
-- it still reproduces the original success probability at an anchored marker.
example : shiftedAncestry 0 (1 / 4) 0 = 1 / 4 ∧
    shiftedAncestry 0 (1 / 4) 0 * (inverseMarker 0 (1 / 4) 1 (1 / 2)).1 +
      (1 - shiftedAncestry 0 (1 / 4) 0) * (inverseMarker 0 (1 / 4) 1 (1 / 2)).2 = 1 / 2 := by
  norm_num [shiftedAncestry, inverseMarker]

private noncomputable def dualAnchor (j : Fin 2) : ℝ := if j = 0 then 1 else 1 / 2

-- Conversely no population-one marker needs to be zero: one anchor for each
-- population suffices, including when both anchors are one.
example : (∀ j, dualAnchor j ≠ 0) ∧
    ∀ a b, OrientedAdmissible pureQ dualAnchor (fun j => dualAnchor (1 - j)) a b →
      a = 0 ∧ b = 0 := by
  refine ⟨?_, fun a b h => ?_⟩
  · intro j
    fin_cases j <;> norm_num [dualAnchor]
  · apply pure_anchored_rigid _ _ _ ⟨1, by norm_num [pureQ]⟩ ⟨0, by norm_num [pureQ]⟩
      ⟨0, by norm_num [Anchor, dualAnchor]⟩ ⟨1, by norm_num [Anchor, dualAnchor]⟩ h

private def truth : Factors ℕ ℕ (Fin 1) := ⟨fun _ _ => 1, fun _ _ => 1⟩
private def zeroFit : Factors (Fin 1) (Fin 1) (Fin 1) := pureZero

-- The one-cell fitted discrepancy is one and the fitted factor distance to the
-- truth is 1/2; after padding, the same fitted prefix has near-set distance zero.
example : rectangleError zeroFit (restrictRectangle truth 1 1) = 1 ∧
    prefixDistance zeroFit (restrictRectangle truth 1 1) = 1 / 2 := by
  have hz : success zeroFit 0 0 = 0 := by
    unfold success
    rw [Matrix.mul_apply]
    simp [zeroFit, pureZero]
  have ht : success (restrictRectangle truth 1 1) 0 0 = 1 := by
    unfold success
    rw [Matrix.mul_apply]
    simp [restrictRectangle, truth]
  constructor
  · norm_num [rectangleError, Fin.sum_univ_succ, hz, ht]
  · norm_num [prefixDistance, restrictRectangle, truth, zeroFit, pureZero, Fin.sum_univ_succ]

example : ∃ v, NearEquivalence truth v (1 / 8) ∧
    prefixDistance zeroFit (restrictRectangle v 1 1) = 0 := by
  have hq : Valid zeroFit := by norm_num [Valid, zeroFit, pureZero, Fin.sum_univ_succ]
  have ht : Valid truth := by norm_num [Valid, truth, Fin.sum_univ_succ]
  exact prefix_near_zero hq ht (by norm_num)

private noncomputable def twoTruth : Factors ℕ ℕ (Fin 2) :=
  ⟨fun _ k => if k = 0 then 1 else 0, fun k _ => if k = 0 then 0 else 1 / 2⟩

private noncomputable def twoFit : Factors (Fin 1) (Fin 1) (Fin 2) :=
  ⟨!![0, 1], !![1; 1 / 4]⟩

-- The top right changes using the fitted ancestry and the bottom left using
-- the fitted marker. Only the bottom right is outside both changed strips.
example : success (restrictRectangle (pad twoFit twoTruth) 2 2) = !![1 / 4, 1 / 2; 1, 0] ∧
    rectangleError (restrictRectangle (pad twoFit twoTruth) 2 2)
      (restrictRectangle twoTruth 2 2) = 7 / 16 := by
  have hPad : success (restrictRectangle (pad twoFit twoTruth) 2 2) =
      !![1 / 4, 1 / 2; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [success, Matrix.mul_apply] <;>
      norm_num [restrictRectangle, pad, twoFit, twoTruth, Fin.sum_univ_two]
  have hTruth : success (restrictRectangle twoTruth 2 2) = !![0, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [success, Matrix.mul_apply] <;>
      norm_num [restrictRectangle, twoTruth, Fin.sum_univ_two]
  exact ⟨hPad, by norm_num [rectangleError, hPad, hTruth, Fin.sum_univ_two]⟩

end DomainsTest.Biology.PopulationGenetics.AdmixtureMLE
