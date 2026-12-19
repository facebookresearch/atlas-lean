/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ParadoxicalGroupAction

/-!
# Tests for paradoxical group actions

* The predicate unfolds to its characterization by `Iff.rfl`, and its value is that
  characterization by `rfl`.
* No action on a one-point type is paradoxical: every piece that meets the space is the whole
  space, so an `A`-piece and a `B`-piece would meet.
-/

namespace MathlibExt.GroupTheory.ParadoxicalGroupActionWanted

open scoped Pointwise

-- The predicate is its characterization, definitionally.
example (G X : Type*) [Group G] [MulAction G X] [Nonempty X] :
    (IsParadoxical G X).1 = ∃ (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧
      ∃ (A : Fin m → Set X) (B : Fin n → Set X) (g : Fin m → G) (h : Fin n → G),
        (Set.univ : Set (Fin m ⊕ Fin n)).PairwiseDisjoint (Sum.elim A B) ∧
        (⋃ i, g i • A i) = Set.univ ∧ (⋃ j, h j • B j) = Set.univ :=
  rfl

-- No action on a one-point type is paradoxical.
example (G : Type*) [Group G] [MulAction G Unit] : ¬ (IsParadoxical G Unit).1 := by
  rintro ⟨m, n, -, -, A, B, g, h, hdisj, hA, hB⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hA ▸ Set.mem_univ () : () ∈ ⋃ i, g i • A i)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hB ▸ Set.mem_univ () : () ∈ ⋃ j, h j • B j)
  obtain ⟨a, ha, -⟩ := Set.mem_smul_set.1 hi
  obtain ⟨b, hb, -⟩ := Set.mem_smul_set.1 hj
  have hne : (Sum.inl i : Fin m ⊕ Fin n) ≠ Sum.inr j := Sum.inl_ne_inr
  have hd := hdisj (Set.mem_univ _) (Set.mem_univ _) hne
  exact Set.disjoint_left.1 hd (show () ∈ A i from ha) (show () ∈ B j from hb)

end MathlibExt.GroupTheory.ParadoxicalGroupActionWanted
