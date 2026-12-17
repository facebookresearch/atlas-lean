/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.Expanders

import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for Cayley expander families of every large even degree

`exists_symmGen_isExpander` at `λ = 1 / 2`, and the round trip between labelled symmetric
generating families and symmetric families.
-/

open MathlibExt.Combinatorics.GoodLTC MathlibExt.Combinatorics.CayleyExpander

namespace MathlibExtTest.Combinatorics.Coding.GoodLTC.Expanders

/-- Non-vacuity: `exists_symmGen_isExpander` at `λ = 1 / 2`. -/
example : ∃ R₀ : ℕ, ∀ r ≥ R₀, Even r → ∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    N ≤ Fintype.card G ∧ ∃ S : SymmGen G r, S.IsExpander (1 / 2) :=
  exists_symmGen_isExpander (1 / 2) (by norm_num)

/-- Converting a symmetric family without identity labels to a labelled symmetric generating
family and back gives the same family. -/
example {G : Type} [Group G] {r : ℕ} (S : SymmFamily G (Fin r)) (hS : S.NeOne) :
    (S.toSymmGen hS).toSymmFamily = S :=
  rfl

end MathlibExtTest.Combinatorics.Coding.GoodLTC.Expanders

end
