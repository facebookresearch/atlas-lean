/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.SplitSumWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

/-- Splits with positive length in at least one observation, using the stored side excluding
leaf `0`. Sample indices preserve repeated observations. -/
noncomputable def sampleSplits {n r : ℕ} (sample : Fin r → TreeSpace n) :
    Finset (Finset (Fin (n + 1))) := by
  classical
  exact Finset.univ.filter (fun s => ∃ i, 0 < (sample i).1 s)

/-- Total sample length of `s` minus the total lengths of all incompatible sample splits.
Each incompatible split is counted once, with its lengths summed over all observations. -/
noncomputable def splitSum {n r : ℕ} (sample : Fin r → TreeSpace n)
    (s : Finset (Fin (n + 1))) : ℝ := by
  classical
  exact (∑ i, (sample i).1 s) -
    ∑ x ∈ (sampleSplits sample).filter (fun x => ¬ Compatible s x), ∑ i, (sample i).1 x

/-- For a finite nonempty sample of BHV trees and a Fréchet mean `μ`, a sample split with
positive split sum occurs in `μ`. More precisely, a sample split incompatible with a split of
`μ` has strictly negative split sum; a sample split compatible with every split of `μ` but
absent from `μ` has nonpositive split sum. The sample has `r + 1` indexed observations, and
`hμ` expresses minimization of the sum of squared BHV distances.

Source: M. Anaya et al., "Properties for the Fréchet mean in Billera-Holmes-Vogtmann treespace",
arXiv:1907.05937 (2019), Definition 8 and Corollary 1 with the preceding results,
https://doi.org/10.48550/arXiv.1907.05937. -/
public theorem_wanted splitSum_frechetMean (n r : ℕ) (sample : Fin (r + 1) → TreeSpace n)
    (μ : TreeSpace n)
    (hμ : IsMinOn (fun T : TreeSpace n => ∑ i, bhvDist T (sample i) ^ 2) Set.univ μ)
    (s : Finset (Fin (n + 1))) (hs : s ∈ sampleSplits sample) :
    (0 < splitSum sample s → 0 < μ.1 s) ∧
      ((∃ x : Finset (Fin (n + 1)), 0 < μ.1 x ∧ ¬ Compatible s x) →
        splitSum sample s < 0) ∧
      ((∀ x : Finset (Fin (n + 1)), 0 < μ.1 x → Compatible s x) →
        μ.1 s = 0 → splitSum sample s ≤ 0)

end WantedExt.Biology.SplitSumWanted
