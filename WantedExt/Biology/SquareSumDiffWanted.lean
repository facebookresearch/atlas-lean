/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
public import WantedExt.Biology.SplitSumWanted
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.SquareSumDiffWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open WantedExt.Biology.SplitSumWanted

/-- Splits with positive length in `μ`: the interior edges of the mean tree. -/
noncomputable def meanSplits {n : ℕ} (μ : TreeSpace n) :
    Finset (Finset (Fin (n + 1))) := by
  classical
  exact Finset.univ.filter (fun s => 0 < μ.1 s)

/-- Sample splits incompatible with at least one split of `S`: `E(𝒯) ∩ X(S)`. -/
noncomputable def incompatSplits {n r : ℕ} (sample : Fin r → TreeSpace n)
    (S : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin (n + 1))) := by
  classical
  exact (sampleSplits sample).filter (fun x => ∃ s ∈ S, ¬ Compatible s x)

/-- Square-sum difference of a split set `S` for a sample: the sum over `S` of squared
total lengths, minus the sum over the sample splits incompatible with `S` of the summed
squared lengths. -/
noncomputable def squareSumDiff {n r : ℕ} (sample : Fin r → TreeSpace n)
    (S : Finset (Finset (Fin (n + 1)))) : ℝ := by
  classical
  exact (∑ s ∈ S, (∑ i, (sample i).1 s) ^ 2) -
    ∑ x ∈ incompatSplits sample S, ∑ i, ((sample i).1 x) ^ 2

/-- For a finite nonempty sample of BHV trees with `r + 1` indexed observations and a
Fréchet mean `μ` that is not the star tree, write `S` for the mean's positive-weight splits,
`X` for the sample splits incompatible with at least one split of `S`, and `ℓᵢ` for the
length function of observation `i`. Then the square-sum difference of `S` is positive,
`(r + 1) * ∑ s ∈ S, ∑ i, ℓᵢ s ^ 2 > ∑ x ∈ X, ∑ i, ℓᵢ x ^ 2`, and
`(r + 1) * ∑ s ∈ S, (∑ i, ℓᵢ s) ^ 2 > ∑ x ∈ X, (∑ i, ℓᵢ x) ^ 2`.
`hμ` expresses minimization of the sum of squared BHV distances.

The source states Theorem 6, Corollary 2 and Corollary 3 without the hypothesis `hm`.

Source: M. Anaya et al., "Properties for the Fréchet mean in Billera-Holmes-Vogtmann treespace",
arXiv:1907.05937 (2019), Section 3.2 (Theorem 6, Corollary 2, Definition 9, Corollary 3),
https://doi.org/10.48550/arXiv.1907.05937. -/
public theorem_wanted squareSumDiff_frechetMean (n r : ℕ)
    (sample : Fin (r + 1) → TreeSpace n) (μ : TreeSpace n)
    (hμ : IsMinOn (fun T : TreeSpace n => ∑ i, bhvDist T (sample i) ^ 2) Set.univ μ)
    (hm : (meanSplits μ).Nonempty) :
    0 < squareSumDiff sample (meanSplits μ) ∧
      (((r + 1 : ℕ) : ℝ) * ∑ s ∈ meanSplits μ, ∑ i, ((sample i).1 s) ^ 2 >
        ∑ x ∈ incompatSplits sample (meanSplits μ), ∑ i, ((sample i).1 x) ^ 2) ∧
      (((r + 1 : ℕ) : ℝ) * ∑ s ∈ meanSplits μ, (∑ i, (sample i).1 s) ^ 2 >
        ∑ x ∈ incompatSplits sample (meanSplits μ), (∑ i, (sample i).1 x) ^ 2)

end WantedExt.Biology.SquareSumDiffWanted
