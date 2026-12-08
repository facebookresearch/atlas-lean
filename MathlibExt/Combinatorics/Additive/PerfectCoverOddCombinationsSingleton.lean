/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover

/-!
# Odd combinations of a singleton

For a singleton in an abelian group, its odd combinations are zero and the odd integer
multiples of its element.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, §2 (p. 8), definition of `𝒯`.
-/

namespace MetaMathlibExt.PerfectSubsetSumCover

/-- **Odd combinations of a singleton.** In an abelian group, a value is an odd combination of
`{x}` if and only if it is zero or an odd integer multiple of `x`. -/
public theorem mem_oddCombinations_singleton_iff {G : Type*} [AddCommGroup G] (x g : G) :
    g ∈ oddCombinations {x} ↔ g = 0 ∨ ∃ c : ℤ, Odd c ∧ g = c • x := by
  constructor
  · rintro ⟨c, hc, hg⟩
    rw [Finset.sum_singleton] at hg
    rcases hc x (Finset.mem_singleton_self x) with hzero | hodd
    · exact Or.inl (by simpa only [hzero, zero_zsmul] using hg)
    · exact Or.inr ⟨c x, hodd, hg⟩
  · rintro (rfl | ⟨c, hc, hg⟩)
    · exact zero_mem_oddCombinations _
    · exact ⟨fun _ => c, fun _ _ => Or.inr hc, by simpa only [Finset.sum_singleton] using hg⟩

end MetaMathlibExt.PerfectSubsetSumCover
