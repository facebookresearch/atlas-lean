/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover

/-!
# Unique subset-sum representations

A finite indexed family in an abelian group has cover count one at an element precisely when
that element is the sum over a unique finite set of indices.
-/

namespace MetaMathlibExt.PerfectSubsetSumCover

/-- **Cover count one and unique representations.** For a family in an abelian group indexed
by a finite type, an element has cover count one if and only if it is the sum of the family
entries over exactly one set of indices. -/
public theorem coverCount_eq_one_iff {ι G : Type*} [Fintype ι] [AddCommGroup G] [DecidableEq G]
    (s : ι → G) (g : G) : coverCount s g = 1 ↔ ∃! I : Finset ι, ∑ i ∈ I, s i = g := by
  simp [coverCount, Finset.card_eq_one_iff_existsUnique]

end MetaMathlibExt.PerfectSubsetSumCover
