/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PrediXcan

/-!
# Tests for the PrediXcan analysis

These tests apply `WantedExt.Biology.StatisticalGenetics.PrediXcan.prediXcan`: the elastic-net fit
of a gene on a training fold has an objective value at most that of the zero weights, and the
cross-validated penalty has the smallest held-out mean squared error among the candidate
penalties.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.StatisticalGenetics.PrediXcan

open WantedExt.Biology.StatisticalGenetics.PrediXcan

/-- In the analysis built by `prediXcan`, the elastic-net fit of a gene on a training fold has an
objective value at most that of the zero weights: the sum of squared expressions of the fold
divided by twice its size. -/
theorem elasticNet_foldWeights_le (N M G F L W : ℕ) (hN : 0 < N) (hL : 0 < L)
    (X : Fin N → Fin M → Fin 3) (Y : Fin G → Fin N → ℝ) (fold : Fin N → Fin F)
    (hTrain : ∀ f, (Finset.univ.filter fun i => fold i ≠ f).Nonempty)
    (penalty : Fin L → ℝ) (hPenalty : ∀ l, 0 ≤ penalty l)
    (XGWAS : Fin W → Fin M → Fin 3) (phenotype : Fin W → ℝ)
    (event : Fin W → Bool) (method : Fin G → AssociationMethod)
    (hBinary : ∀ g, method g = .logistic → ∀ i, phenotype i = 0 ∨ phenotype i = 1)
    (g : Fin G) (l : Fin L) (f : Fin F) :
    elasticNet N M (Finset.univ.filter fun i => fold i ≠ f) X (Y g) (1 / 2) (penalty l)
        ((prediXcan N M G F L W hN hL X Y fold hTrain penalty hPenalty XGWAS phenotype event
          method hBinary).foldWeights g l f) ≤
      (∑ i ∈ Finset.univ.filter fun i => fold i ≠ f, Y g i ^ 2) /
        (2 * ((Finset.univ.filter fun i => fold i ≠ f).card : ℝ)) := by
  have h := (prediXcan N M G F L W hN hL X Y fold hTrain penalty hPenalty XGWAS phenotype event
    method hBinary).foldFits g l f (Set.mem_univ 0)
  simpa [elasticNet, grex] using h

/-- In the analysis built by `prediXcan`, the cross-validated penalty of a gene has a held-out
mean squared error at most that of every candidate penalty. -/
theorem heldOutError_selected_le (N M G F L W : ℕ) (hN : 0 < N) (hL : 0 < L)
    (X : Fin N → Fin M → Fin 3) (Y : Fin G → Fin N → ℝ) (fold : Fin N → Fin F)
    (hTrain : ∀ f, (Finset.univ.filter fun i => fold i ≠ f).Nonempty)
    (penalty : Fin L → ℝ) (hPenalty : ∀ l, 0 ≤ penalty l)
    (XGWAS : Fin W → Fin M → Fin 3) (phenotype : Fin W → ℝ)
    (event : Fin W → Bool) (method : Fin G → AssociationMethod)
    (hBinary : ∀ g, method g = .logistic → ∀ i, phenotype i = 0 ∨ phenotype i = 1)
    (g : Fin G) (l : Fin L) :
    let A := prediXcan N M G F L W hN hL X Y fold hTrain penalty hPenalty XGWAS phenotype event
      method hBinary
    (∑ i, (Y g i - grex M (A.foldWeights g (A.selected g) (fold i)) (X i)) ^ 2) / N ≤
      (∑ i, (Y g i - grex M (A.foldWeights g l (fold i)) (X i)) ^ 2) / N :=
  (prediXcan N M G F L W hN hL X Y fold hTrain penalty hPenalty XGWAS phenotype event method
    hBinary).crossValidated g (Set.mem_univ l)

end DomainsTest.Biology.StatisticalGenetics.PrediXcan
