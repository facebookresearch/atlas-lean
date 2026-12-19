/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

namespace MathlibExt.GroupTheory.ParadoxicalGroupActionWanted

open scoped Pointwise

/-- **Paradoxical group action.** Let a group `G` act on a nonempty type `X`
(`MulAction G X`, `Nonempty X`). The action is *paradoxical* (or `X` is
`G`-paradoxical) if there exist `m n : ℕ` with `1 ≤ m` and `1 ≤ n`, families
`A : Fin m → Set X` and `B : Fin n → Set X`, and elements `g : Fin m → G` and
`h : Fin n → G`, such that the `m + n` sets `A i`, `B j` are pairwise disjoint
(`Set.PairwiseDisjoint` over `Fin m ⊕ Fin n`) and
`⋃ i, g i • A i = Set.univ = ⋃ j, h j • B j`.
A group `G` is *paradoxical* if its left-translation action on itself satisfies this
predicate, that is, the instance `IsParadoxical G G` with `X := G`,
`MulAction G G := Monoid.toMulAction` and `Nonempty G := ⟨1⟩`.

Source: S. Wagon, *The Banach–Tarski Paradox*, Cambridge Univ. Press, 1993,
<https://doi.org/10.1017/CBO9780511609596>, Ch. 1, Def. 1.1.

Source: T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*,
Springer, 2010, <https://doi.org/10.1007/978-3-642-14034-1>, Ch. 4, §4.8. -/
public def IsParadoxical (G X : Type*) [Group G] [MulAction G X] [Nonempty X] :
    { p : Prop // p ↔ ∃ (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧
      ∃ (A : Fin m → Set X) (B : Fin n → Set X) (g : Fin m → G) (h : Fin n → G),
        (Set.univ : Set (Fin m ⊕ Fin n)).PairwiseDisjoint (Sum.elim A B) ∧
        (⋃ i, g i • A i) = Set.univ ∧ (⋃ j, h j • B j) = Set.univ } :=
  ⟨_, have _ : Nonempty X := inferInstance; Iff.rfl⟩

end MathlibExt.GroupTheory.ParadoxicalGroupActionWanted
