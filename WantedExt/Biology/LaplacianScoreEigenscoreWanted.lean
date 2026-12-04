/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.LaplacianScore

/-!
# Laplacian score and eigenscore decomposition of gene signals

Rayleigh-quotient identities, the Laplacian-score formula and the eigenscore
decomposition for a gene signal on a weighted cell graph.
-/

@[expose] public section

namespace WantedExt.Biology.LaplacianScoreEigenscoreWanted

open WeightedGraphSignal Matrix

/-- Laplacian score and eigenscore decomposition of a gene signal on a weighted cell graph.

For a finite nonempty vertex set `V` with symmetric adjacency `A`, nonnegative weights and
positive degrees, and a nonzero gene signal `g`: the normalized Rayleigh quotient at `D^(1/2) g`
equals both the combinatorial quotient `⟨g, Lg⟩ / ⟨g, Dg⟩` and the edge energy over
`∑ v, dᵥ * (g v)²`; the Rayleigh quotient vanishes on nonzero constant signals; every
normalized-Laplacian eigenvalue lies in `[0, 2]`; some permutation of the eigen-indices puts
the eigenvalues in nondecreasing order with the first one zero (the page's ordered display
`0 = λ₁ ≤ λ₂ ≤ ⋯ ≤ 2`); the Rayleigh quotient is the `λ`-weighted average of the squared
eigenscores with respect to the reindexed eigenvectors, with weights summing to one; and when
the signal has positive degree-weighted variance, the Laplacian score is defined and equals
both the edge energy over the variance and that `λ`-weighted average for the degree-centered
signal, again with weights summing to one.

Reuses `WeightedGraphSignal` (`degree`, `laplacian`, `edgeEnergy`, `rayleigh`, `centered`,
`variance`, `laplacianScore`, `eigenscore`). Finiteness, nonemptiness, symmetry, nonnegative
weights and positive degrees are the source's standing hypotheses; the unordered-pair sum is the
`edgeEnergy` half ordered sum. The Rayleigh identities hold for every nonzero signal, as in the
source; positive variance is required only for the Laplacian-score claims, which are undefined
for constant signals.

Source: R. S. Hoekzema, L. Marsh, O. Sumray, T. M. Carroll, X. Lu, H. M. Byrne and
H. A. Harrington, "Multiscale Methods for Signal Selection in Single-Cell Data", Entropy
24(8) (2022), 1116, Definitions 1-4 and Equations (1)-(10),
https://doi.org/10.3390/e24081116. -/
public theorem_wanted laplacianScore_eigenscore_decomposition
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (hA : A.IsSymm)
    (hw : ∀ u v, 0 ≤ A u v) (hd : ∀ v, 0 < degree A v)
    (g : V → ℝ) (hg0 : g ≠ 0) :
    (rayleigh A g = (g ⬝ᵥ (laplacian A *ᵥ g)) / (g ⬝ᵥ (diagonal (degree A) *ᵥ g))
        ∧ rayleigh A g = edgeEnergy A g / ∑ v, degree A v * g v ^ 2)
      ∧ (∀ c : ℝ, c ≠ 0 → rayleigh A (fun _ => c) = 0)
      ∧ (∀ i : Fin (Fintype.card V),
          (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace i ∈ Set.Icc (0 : ℝ) 2)
      ∧ ∃ σ : Equiv.Perm (Fin (Fintype.card V)),
        ∃ hpos : 0 < Fintype.card V,
          (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace (σ ⟨0, hpos⟩) = 0
          ∧ Monotone (fun i : Fin (Fintype.card V) =>
              (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace (σ i))
          ∧ rayleigh A g = ∑ i,
              (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace (σ i)
                * eigenscore A hA g (σ i) ^ 2
          ∧ (∑ i, eigenscore A hA g (σ i) ^ 2) = 1
          ∧ (0 < variance A g →
              laplacianScore A g = some (edgeEnergy A g / variance A g)
              ∧ laplacianScore A g = some (∑ i,
                  (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace (σ i)
                    * eigenscore A hA (centered A g) (σ i) ^ 2)
              ∧ (∑ i, eigenscore A hA (centered A g) (σ i) ^ 2) = 1)

end WantedExt.Biology.LaplacianScoreEigenscoreWanted
