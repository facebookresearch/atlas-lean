/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.ExistsUnique

@[expose] public section

namespace StableSubmonoidsWanted

/-- A submonoid of a free monoid has a basis of nonempty words giving unique finite
factorizations if and only if it is stable: membership of `U`, `V * W`, `U * V`, and
`W` implies membership of `V`. The empty factorization is allowed, and neither the
alphabet nor the basis is required to be finite or nonempty.

Source: Aleksi Saarela, "Hardness Results for Constant-Free Pattern Languages and
Word Equations", ICALP 2020, LIPIcs 168, Article 140, Theorem 2 (Section 2) and the
preceding definitions of free monoid and basis.
https://doi.org/10.4230/LIPIcs.ICALP.2020.140 -/
public theorem_wanted free_iff_stable {α : Type*} (M : Submonoid (FreeMonoid α)) :
    (∃ B : Set (FreeMonoid α),
      B ⊆ (M : Set (FreeMonoid α)) ∧ (1 : FreeMonoid α) ∉ B ∧
        ∀ m : FreeMonoid α, m ∈ M →
          ∃! bs : List B, (bs.map Subtype.val).prod = m) ↔
      ∀ U V W : FreeMonoid α,
        U ∈ M → V * W ∈ M → U * V ∈ M → W ∈ M → V ∈ M

end StableSubmonoidsWanted
