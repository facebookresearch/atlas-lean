/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordCoverFiniteSupport
public import Mathlib.Data.Finset.Powerset

/-!
# Counting bound for higher-tuple word covers

Every `(k+1)`-element support is contained in at least one block. Counting these supports in
all blocks, with an incidence for each containing block, gives a lower bound on the number
of blocks of bounded image size.
-/

public section

namespace CategoryTheory.higherInfinitesimalsTuple

open scoped BigOperators

/-- The binomial covering bound for the native word-cover hypothesis. The size bound is on
each selector image, so repeated local labels do not increase its contribution. -/
theorem choose_le_card_mul_choose_of_coversWords {I : Type*} [Fintype I]
    {arity : I → ℕ} {n k r : ℕ} (label : ∀ i, Fin (arity i) → Fin n)
    (cover : CoversWords k label) (size : ∀ i, (Finset.univ.image (label i)).card ≤ r) :
    n.choose (k + 1) ≤ Fintype.card I * r.choose (k + 1) := by
  classical
  let supports := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
  let localSupports (i : I) := (Finset.univ.image (label i)).powersetCard (k + 1)
  have seen : supports ⊆ Finset.univ.biUnion localSupports := by
    intro s hs
    obtain ⟨_, hc⟩ := Finset.mem_powersetCard.mp hs
    have hn : s.Nonempty := Finset.card_pos.mp (hc ▸ Nat.zero_lt_succ k)
    obtain ⟨i, hi⟩ := (coversWords_iff_finset_support label).mp cover s hn hc.le
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, hc⟩⟩
    intro j hj
    obtain ⟨a, ha⟩ := hi hj
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  calc
    n.choose (k + 1) = supports.card := by simp [supports, Finset.card_powersetCard]
    _ ≤ (Finset.univ.biUnion localSupports).card := Finset.card_le_card seen
    _ ≤ ∑ i, (localSupports i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : I, r.choose (k + 1) := Finset.sum_le_sum fun i _ ↦ by
      change ((Finset.univ.image (label i)).powersetCard (k + 1)).card ≤ r.choose (k + 1)
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose _ (size i)
    _ = Fintype.card I * r.choose (k + 1) := by simp [Finset.sum_const]

end CategoryTheory.higherInfinitesimalsTuple
