/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicCentreTwoGroupAbelianRankKourovka3Problem28

/-!
# A nonnormal abelian subgroup violating the three-generator bound

The refutation yields a finite `2`-group with cyclic centre and two-generated abelian normal
subgroups, together with a nonnormal abelian subgroup requiring more than three generators.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.28 (V. D.
Mazurov); resolution: Ya. G. Berkovich, Algebra and Logic 9 (1970), 75.
-/

namespace MathlibExtTest.GroupTheory.CyclicCentreTwoGroupAbelianRankKourovka3Problem28

open MathlibExt.GroupTheory.CyclicCentreTwoGroupAbelianRankKourovka3Problem28Wanted

example : ∃ (G : Type) (_ : Group G) (_ : Finite G),
    IsPGroup 2 G ∧ IsCyclic (Subgroup.center G) ∧
    (∀ A : Subgroup G, A.Normal → (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
      ∃ s : Finset G, s.card ≤ 2 ∧ Subgroup.closure (s : Set G) = A) ∧
    ∃ B : Subgroup G, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ ¬ B.Normal ∧
      ∀ s : Finset G, s.card ≤ 3 → Subgroup.closure (s : Set G) ≠ B := by
  classical
  by_contra h
  apply cyclicCentreTwoGroupAbelianThreeGenerated_refuted
  intro G _ _ hp hc hnormal B hB
  by_contra! hgen
  have hn : ¬ B.Normal := by
    intro hn
    obtain ⟨s, hs, hg⟩ := hnormal B hn hB
    exact hgen s (hs.trans (by decide)) hg
  exact h ⟨G, inferInstance, inferInstance, hp, hc, hnormal, B, hB, hn, hgen⟩

end MathlibExtTest.GroupTheory.CyclicCentreTwoGroupAbelianRankKourovka3Problem28
