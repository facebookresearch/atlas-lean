/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LDPrunedLogisticEnrichment
import Mathlib.Tactic.NormNum

/-! Boundary cases for GARFIELD's two LD filters, tied quantiles, and odds contrast. -/

@[expose] public section

open StatisticalGenetics.Garfield

private def panel (gap : ℕ) : Study Bool where
  panel := Finset.univ
  chr := fun _ => 1
  pos := fun v => if v then gap else 0
  tssDistance := fun _ => 30
  p := fun v => if v then 1 else 0
  r2 := fun _ _ => 1
  r2_comm := fun _ _ => rfl
  r2_self := fun _ => rfl

-- A variant at 750 kb distinguishes a 1 Mb total window from a 1 Mb radius.
example : ¬ (panel 750000).Linked 500000 0.01 false true ∧
    (panel 750000).Linked 1000000 0.01 false true := by
  norm_num [Study.Linked, panel, Nat.dist]

-- Exactly 500 kb counts for proxy annotation even though the lead itself is unannotated.
example : (panel 500000).overlaps {true} false := by
  right
  refine ⟨true, ?_, rfl⟩
  norm_num [Study.proxies, Study.Linked, panel, Nat.dist]

example : ¬ (panel 500001).overlaps {true} false := by
  norm_num [Study.overlaps, Study.proxies, Study.Linked, panel, Nat.dist]

-- Tied proxy counts never split; the next quantile is taken on the remaining observations.
example : (quantileBin 2 [0, 0, 0, 1, 2, 3] 0).val = 0 ∧
    (quantileBin 2 [0, 0, 0, 1, 2, 3] 2).val = 1 ∧
    (quantileBin 2 [0, 0, 0, 1, 2, 3] 3).val = 2 := by
  simp (disch := decide) [quantileBin, List.mergeSort_of_pairwise]

-- With seven ordered distances, 4 is in the third full-sample quintile but the second
-- stepwise bin. The second internal full-sample break is 3.4, not 4.
example : (tssQuintile [1, 2, 3, 4, 5, 6, 7] 4).val = 2 ∧
    (quantileBin 4 [1, 2, 3, 4, 5, 6, 7] 4).val = 1 := by
  simp (disch := decide) [tssQuintile, quantileBin, List.mergeSort_of_pairwise]

-- Reversing the marginal order would seed the wrong model: conditional tests all fail.
example : selectAnnotations [true, false] (fun j => if j then 0.02 else 0.01)
    (fun _ _ => 1) 0.03 0.05 = {false} := by
  norm_num [selectAnnotations]

-- Screen equality is excluded, even if the subsequent conditional test would pass.
example : selectAnnotations [true, false] (fun j => if j then 0.03 else 0.01)
    (fun _ _ => 0) 0.03 0.05 = {false} := by
  norm_num [selectAnnotations]

-- In contrast, an eligible second hit at the conditional cutoff is kept.
example : selectAnnotations [true, false] (fun j => if j then 0.02 else 0.01)
    (fun _ _ => 0.05) 0.03 0.05 = {true, false} := by
  norm_num [selectAnnotations]

-- Both annotations are constant. The completed correlation matrix is the identity, not zero.
example {V : Type*} (d : Study V) (sample : Finset V) :
    (d.annotationCorrelation sample (fun _ : Bool => ∅)).1 = 1 := by
  ext i j
  simp [Study.annotationCorrelation, Study.overlaps, Matrix.one_apply, Matrix.diagonal_apply]
  let Z : Matrix sample Bool ℝ := 0
  change (Z.conjTranspose * Z) i j + (if i = j then 1 - (Z.conjTranspose * Z) i i else 0) = _
  simp [Z]

-- Putting the less significant variant first in the input must not give it priority.
example : (panel 500000).leads 500000 [true, false] = [false] := by
  norm_num [Study.leads, panel, List.pwFilter, Study.Linked, Nat.dist]

-- With one lead and T equal to its p-value, the label is false, not true.
example (β : Column Unit → ℝ) :
    let d := panel 0
    d.logLikelihood 500000 [false] 0 (fun _ : Unit => ∅) ∅ β =
      -Cslib.MachineLearning.LogisticRegression.logLoss false
        (β ⬝ᵥ d.design [false] (fun _ : Unit => ∅) ∅ 0) := by
  have hl : (panel 0).leads 500000 [false] = [false] := by simp [Study.leads, panel, List.pwFilter]
  let obj := fun l : List Bool => -(Cslib.MachineLearning.LogisticRegression.risk
    ((panel 0).design l (fun _ : Unit => ∅) ∅) (fun i => decide ((panel 0).p (l.get i) < 0)) β)
  change obj ((panel 0).leads 500000 [false]) = _
  rw [hl]
  simp [obj, Cslib.MachineLearning.LogisticRegression.risk, panel]

-- At a zero annotation coefficient the adjusted odds are equal, at any baseline odds.
example (t : Fin 5) (c : Fin 15) (β : Column Unit → ℝ)
    (h : β (.inr (.inr (.inr ()))) = 0) :
    let μ := fun s : Finset Unit => Real.sigmoid (β ⬝ᵥ row t c s)
    (μ {()} / (1 - μ {()})) / (μ ∅ / (1 - μ ∅)) = 1 := by
  simpa only [h, Real.exp_zero] using conditional_odds_ratio t c () β
