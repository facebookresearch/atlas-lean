/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Countable
public import MathlibExt.GroupTheory.GroupETiling

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise

/-- **Existence of E-tilings in countable groups.** For a finite nonempty subset `E` of a
countable group `G`, there is an `E`-tiling with centers `T` such that the left translates `tE`
for `t ∈ T` are pairwise disjoint and the translates `tEE⁻¹` cover `G`.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
[arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.3, existence argument following
Example 5.14. The source's maximal-family argument applies to arbitrary groups; the countable
case includes finite groups. -/
theorem_wanted exists_isETiling_countable {G : Type*} [Group G] [Countable G]
    (E : Finset G) (_hE : E.Nonempty) :
    ∃ T : Set G, IsETiling E T ∧ T * ((E : Set G) * (E : Set G)⁻¹) = Set.univ

end

end MetaMathlibExt
