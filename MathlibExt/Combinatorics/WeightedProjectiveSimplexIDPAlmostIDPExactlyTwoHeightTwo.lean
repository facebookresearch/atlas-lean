/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHilbertBasis
import Mathlib.Tactic.FinCases

/-!
# Hilbert basis elements of height greater than one

This module derives the two height-two Hilbert basis elements for the weights
`(1^{2n-1}, 3n, 10n, 15n)` when `n ≥ 2` from the description of the whole Hilbert basis,
`almostIDP_hilbertBasis` in
`MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHilbertBasis`.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 13.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Exactly two Hilbert basis elements of height two.** Let $n \ge 2$ and let
$q(n) = (1^{2n-1}, 3n, 10n, 15n)$, that is, $2n - 1$ ones followed by $3n$, $10n$, $15n$. Write the
elements of the Hilbert basis of the cone over the weighted projective simplex $\Delta_{(1,q(n))}$
as pairs $(k, w)$ with height $k \in \mathbb{N}$ and $w \in \mathbb{Z}^{2n+2}$. Exactly two elements
of this Hilbert basis have height $k > 1$, and every element of height $k > 1$ has height $k = 2$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public theorem almostIDP_exactly_two_height_two (n : ℕ) (hn : 2 ≤ n) :
    Set.ncard {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n)) | 1 < a.1} = 2 ∧
    ∀ a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n)), 1 < a.1 → a.1 = 2 := by
  rw [almostIDP_hilbertBasis n hn]
  have hv : ∀ a ∈ homogenizedWeightedVertices (almostIDPWeights n), a.1 = 1 := by
    rintro a (h | ⟨i, rfl⟩)
    · rw [Set.mem_singleton_iff] at h
      subst h
      rfl
    · rfl
  have hset : {a ∈ homogenizedWeightedVertices (almostIDPWeights n) ∪
      Set.range (exceptionalHilbertColumn n) | 1 < a.1} =
      {exceptionalHilbertColumn n 7, exceptionalHilbertColumn n 8} := by
    ext a
    constructor
    · rintro ⟨h | ⟨j, rfl⟩, hk⟩
      · rw [hv a h] at hk
        exact absurd hk (lt_irrefl 1)
      · fin_cases j
        all_goals first
          | exact Or.inl rfl
          | exact Or.inr rfl
          | exact absurd (show (1 : ℕ) < 1 from hk) (lt_irrefl 1)
    · rintro (rfl | h)
      · exact ⟨Or.inr ⟨7, rfl⟩, show (1 : ℕ) < 2 by decide⟩
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact ⟨Or.inr ⟨8, rfl⟩, show (1 : ℕ) < 2 by decide⟩
  have hne : exceptionalHilbertColumn n 7 ≠ exceptionalHilbertColumn n 8 := by
    intro h
    have h' := congrArg (fun a => a.2 ⟨2 * n - 1, by omega⟩) h
    simp [exceptionalHilbertColumn] at h'
  refine ⟨by rw [hset]; exact Set.ncard_pair hne, ?_⟩
  intro a ha hk
  have hmem : a ∈ ({exceptionalHilbertColumn n 7, exceptionalHilbertColumn n 8} : Set _) :=
    hset ▸ ⟨ha, hk⟩
  rcases hmem with rfl | h
  · rfl
  · rw [Set.mem_singleton_iff] at h
    subst h
    rfl

end

end MetaMathlibExt
