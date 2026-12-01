/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallis

/-!
# Computing the size and rank sum of a Kruskal–Wallis sample

An explicit set of zero-based ranks for a sample determines its size and its sum of one-based
ranks, for any assignment of positions to samples and any permutation of those positions.
-/

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted

variable {C N : ℕ}

/-- **Size and rank sum from the ranks in a sample.** If a set `s` consists of exactly the
zero-based ranks whose positions belong to sample `i`, the sample size is `s.card` and the
rank sum is the sum of the corresponding one-based ranks. -/
public theorem sampleSize_rankSum_eq_of_ranks (g : Fin N → Fin C) (σ : Equiv.Perm (Fin N))
    (i : Fin C) (s : Finset (Fin N)) (hs : ∀ r, r ∈ s ↔ g (σ.symm r) = i) :
    sampleSize g i = s.card ∧ rankSum g σ i = ∑ r ∈ s, ((r : ℕ) + 1) := by
  have hmap : (Finset.univ.filter (fun k => g k = i)).map σ.toEmbedding = s := by
    ext r
    rw [hs, Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa using (Finset.mem_filter.mp hk).2
    · intro hr
      exact ⟨σ.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, σ.apply_symm_apply r⟩
  rw [← hmap, Finset.card_map, Finset.sum_map]
  exact ⟨rfl, rfl⟩

end MathlibExt.Probability.Statistics.KruskalWallis
