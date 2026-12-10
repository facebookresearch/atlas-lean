/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.JointReferenceSimilarity

@[expose] public section

namespace WantedExt.Chemistry.JointReferenceSimilarityWanted

open Domains.Chemistry.Cheminformatics.JointReferenceSimilarity

/-- Joint similarity to a nonempty finite reference set is the mean supplied similarity
minus its maximum–minimum spread. A singleton has zero spread and returns its similarity;
a constant profile returns its common value. For supplied similarities in `[0, 1]`, the
joint score is at most the mean, which is at most `1`, and is at least `-1`. Equality with
the mean holds exactly when all reference similarities coincide. Negative scores are
intended: the profile `(1, 0)` scores `-1/2`, below a uniformly mediocre profile.

A median molecule is a maximizing member of the finite candidate set, with ties allowed.
The candidate set is required to be nonempty, ensuring that a maximizer exists. The score
uses abstract supplied similarities; the cited computations choose Tanimoto similarity of
circular (Morgan) fingerprints. The geometric mean also penalizes a zero-containing profile,
but bottoms out at zero rather than distinguishing its degrees of one-sidedness.

Sources: A. K. Nigam, R. Pollice, M. Krenn, G. dos Passos Gomes and A. Aspuru-Guzik,
“Beyond generative models: superfast traversal, optimization, novelty, exploration and
discovery (STONED) algorithm for molecules using SELFIES”, Chemical Science 12 (2021),
7079–7090, “Measuring joint molecular similarity”, Eq. (1),
https://doi.org/10.1039/d1sc00231g; A. K. Nigam, R. Pollice and A. Aspuru-Guzik,
“Parallel tempered genetic algorithm guided by deep neural networks for inverse molecular
design”, Digital Discovery 1 (2022), 390–404, Methods, Eq. (2),
https://doi.org/10.1039/d2dd00003b. -/
theorem_wanted jointSimilarity_spec (α β : Type*) (M : Finset α) (hM : M.Nonempty)
    (sim : α → β → ℝ) (C : Finset β) (hC : C.Nonempty)
    (hsim : ∀ r ∈ M, ∀ m ∈ C, sim r m ∈ Set.Icc 0 1) :
    let F : β → ℝ := fun m => jointSimilarity M hM (fun r => sim r m)
    (∀ m ∈ C,
      F m = (∑ r ∈ M, sim r m) / (M.card : ℝ) -
        (M.sup' hM (fun r => sim r m) - M.inf' hM (fun r => sim r m)) ∧
      (∀ r : α, M = {r} →
        M.sup' hM (fun i => sim i m) - M.inf' hM (fun i => sim i m) = 0 ∧
          F m = sim r m) ∧
      F m ≤ (∑ r ∈ M, sim r m) / (M.card : ℝ) ∧
      (∑ r ∈ M, sim r m) / (M.card : ℝ) ≤ 1 ∧
      (F m = (∑ r ∈ M, sim r m) / (M.card : ℝ) ↔
        ∀ i ∈ M, ∀ j ∈ M, sim i m = sim j m) ∧
      -1 ≤ F m ∧
      (∀ c : ℝ, (∀ r ∈ M, sim r m = c) → F m = c)) ∧
    (∀ m : β, IsMedianMolecule M hM sim C m ↔
      m ∈ C ∧ ∀ m' ∈ C, F m' ≤ F m) ∧
    ∃ m : β, IsMedianMolecule M hM sim C m

end WantedExt.Chemistry.JointReferenceSimilarityWanted
