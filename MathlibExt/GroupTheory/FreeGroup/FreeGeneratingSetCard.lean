/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# All free generating sets of a free group have the same cardinality

A subset `S` of a group `F` is a free generating set if every map from `S` to a group `G`
extends to exactly one homomorphism `F →* G`. Any two free generating sets of `F` have the same
cardinality, finite or infinite.

A free generating set `S` gives an isomorphism `F ≃* FreeGroup S`
(`FreeGroupBasis.ofUniqueLift`), so two of them give `FreeGroup S ≃* FreeGroup S'`, and
isomorphic free groups have equivalent bases (`Equiv.ofFreeGroupEquiv`, via abelianization and
the rank of free abelian groups).

## Main results

* `FreeGroupBasis.mk_eq_of_uniqueLift`

## References

* C. Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022
  (version of July 29, 2022), Definition 1.2.4, p. 19, and Proposition 1.2.9, part 2, p. 23,
  https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf.
-/

@[expose] public section

universe u

namespace FreeGroupBasis

/-- **All free generating sets of a free group have the same cardinality.** Let `F` be a group and
`S`, `S'` subsets of `F` such that every map from `S` (respectively `S'`) to a group `G` extends to
exactly one homomorphism `F →* G`. Then `S` and `S'` have the same cardinality.

Source: C. Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
2022 (version of July 29, 2022), Definition 1.2.4, p. 19, and Proposition 1.2.9, part 2, p. 23,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf; the proof is derived here
from Mathlib's free group bases. -/
theorem mk_eq_of_uniqueLift {F : Type u} [Group F] (S S' : Set F)
    (hS : ∀ (G : Type u) [Group G] (f : S → G), ∃! φ : F →* G, ∀ s : S, φ s = f s)
    (hS' : ∀ (G : Type u) [Group G] (f : S' → G), ∃! φ : F →* G, ∀ s : S', φ s = f s) :
    Cardinal.mk S = Cardinal.mk S' := by
  let b := ofUniqueLift S ((↑) : S → F) fun f => hS _ f
  let b' := ofUniqueLift S' ((↑) : S' → F) fun f => hS' _ f
  exact Cardinal.mk_congr (Equiv.ofFreeGroupEquiv (b.repr.symm.trans b'.repr))

end FreeGroupBasis
