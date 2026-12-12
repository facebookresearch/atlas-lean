/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-! # Sensitivity of fragment seeding for long local alignments

A query is cut into consecutive non-overlapping fragments of length `l₀ / 2`, and each fragment
is mapped end to end. The combinatorial content of the seeding guarantee is a count: a window of
length at least `l₀` placed anywhere on the fragment grid fully contains at least
`(L + 1 - l₀ / 2) / (l₀ / 2)` fragments, so if each contained fragment is reported independently
with probability `p`, the chance that some seed is reported is at least `1 - (1 - p) ^ m` for that
`m`. Fragment grid positions are measured from the start of the query, and the window is given by
its start `s` and its length `L`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, *A fast adaptive algorithm for
computing whole-genome homology maps*, Bioinformatics 34 (2018), i748–i756, Section 2.1.1 and
Fig. 2, <https://doi.org/10.1093/bioinformatics/bty597>.
-/

@[expose] public section

namespace WantedExt.Biology.FragmentSeedingSensitivityWanted

/-- The fragments that the window `[s, s + L)` of the query fully contains, where the query is cut
into consecutive non-overlapping fragments of length `f` and fragment `t` occupies the positions
`[t * f, (t + 1) * f)`. Positions are counted from the start of the query. -/
def containedFragments (f s L : ℕ) : Finset ℕ :=
  (Finset.range (s + L + 1)).filter fun t => s ≤ t * f ∧ (t + 1) * f ≤ s + L

/-- **Fragment-seeding sensitivity for long local alignments.** Cut the query into consecutive
non-overlapping fragments of length `l₀ / 2`, with `l₀` even and positive, and let the window
`[s, s + L)` be a substring of the query of length `L ≥ l₀`. Write `N` for the number of fragments
the window fully contains and `m = (L + 1 - l₀ / 2) / (l₀ / 2)` for the source's bound, both
natural-number divisions. Then `1 ≤ m ≤ N`, and for a reporting probability `p ∈ [0, 1]`, under the
source's assumption that each contained fragment is reported at its correct target independently
with probability `p`, the probability `1 - (1 - p) ^ N` that at least one seed is reported is at
least `1 - (1 - p) ^ m`. The bound `m` need not be attained: a window of length `l₀` starting at a
fragment boundary contains `m + 1` fragments.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for
computing whole-genome homology maps", Bioinformatics 34 (2018), i748–i756, Section 2.1.1
("Proposed algorithm") and Fig. 2, <https://doi.org/10.1093/bioinformatics/bty597>. -/
public theorem_wanted fragmentSeeding_sensitivity_bound :
    ∀ l₀ s L : ℕ, ∀ p : ℝ, 0 < l₀ → Even l₀ → l₀ ≤ L → 0 ≤ p → p ≤ 1 →
      1 ≤ (L + 1 - l₀ / 2) / (l₀ / 2) ∧
        (L + 1 - l₀ / 2) / (l₀ / 2) ≤ (containedFragments (l₀ / 2) s L).card ∧
        1 - (1 - p) ^ ((L + 1 - l₀ / 2) / (l₀ / 2)) ≤
          1 - (1 - p) ^ (containedFragments (l₀ / 2) s L).card

end WantedExt.Biology.FragmentSeedingSensitivityWanted
