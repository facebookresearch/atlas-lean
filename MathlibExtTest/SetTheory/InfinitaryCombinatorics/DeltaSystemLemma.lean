/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.SetTheory.Cardinal.Basic
import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystemLemma

open MetaMathlibExt

private noncomputable def petal (c : Cardinal.{0}) : Finset (Option Cardinal.{0}) :=
  {none, some c}

private theorem petal_injective : Function.Injective petal := by
  intro c d h
  have hm : some c ∈ petal d := h ▸ (by simp [petal] : some c ∈ petal c)
  simpa [petal] using hm

private theorem petal_range_uncountable : ¬ (Set.range petal).Countable := by
  intro h
  exact Set.not_countable_univ (by simpa using h.preimage_of_injOn petal_injective.injOn)

private theorem uncountable_petal_subfamily :
    ∃ T ⊆ Set.range petal, ¬ T.Countable ∧
    ∃ r : Finset (Option Cardinal.{0}),
      IsDeltaSystem ((fun s : Finset (Option Cardinal.{0}) => (s : Set (Option Cardinal.{0}))) '' T) ↑r :=
  Set.exists_uncountable_isDeltaSystem petal_range_uncountable

private theorem uncountable_bounded_petal_subfamily :
    ∃ T ⊆ Set.range petal, ¬ T.Countable ∧
    ∃ r : Finset (Option Cardinal.{0}),
      IsDeltaSystem ((fun s : Finset (Option Cardinal.{0}) => (s : Set (Option Cardinal.{0}))) '' T) ↑r :=
  Set.exists_uncountable_isDeltaSystem_of_card_le petal_range_uncountable (n := 2) (by
    rintro _ ⟨c, rfl⟩
    simp [petal])

-- The index type lives in Type 1 and the common singleton lives in Type 0.
private theorem uncountable_constant_index_subfamily :
    ∃ T : Set Cardinal.{0}, ¬ T.Countable ∧
      ∃ r : Finset ℕ, r = {1} ∧
        T.Pairwise (fun (_ _ : Cardinal.{0}) => ({1} : Set ℕ) ∩ {1} = ↑r) := by
  obtain ⟨T, _, hT, r, hr⟩ :=
    Set.exists_uncountable_isDeltaSystem_indexed
      (fun _ : Cardinal.{0} => ({1} : Finset ℕ)) (S := Set.univ) Set.not_countable_univ
  have hnontrivial : T.Nontrivial := Set.not_subsingleton_iff.mp (fun h => hT h.countable)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnontrivial
  have hroot : (↑({1} : Finset ℕ) : Set ℕ) = ↑r := by
    simpa using hr hx hy hxy
  exact ⟨T, hT, r, (Finset.coe_injective hroot).symm, by simpa using hr⟩

-- Each fiber is a singleton, so the indexed result must thin distinct finsets.
private theorem uncountable_injective_index_subfamily :
    ∃ T : Set Cardinal.{0}, ¬ T.Countable ∧
    ∃ r : Finset (Option Cardinal.{0}),
      T.Pairwise (fun c d => (petal c : Set (Option Cardinal.{0})) ∩ ↑(petal d) = ↑r) := by
  obtain ⟨T, _, hT, r, hr⟩ :=
    Set.exists_uncountable_isDeltaSystem_indexed petal (S := Set.univ) Set.not_countable_univ
  exact ⟨T, hT, r, hr⟩

-- The zero bound admits only the empty member.
private theorem card_zero_family_countable (S : Set (Finset Bool)) (h : ∀ s ∈ S, s.card ≤ 0) : S.Countable :=
  (Set.countable_singleton ∅).mono fun s hs =>
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h s hs))

-- Collapsing repeated values to the image loses the pairwise condition on indices.
private theorem image_can_hide_repeated_indices :
    IsDeltaSystem ({({true} : Set Bool)} : Set (Set Bool)) ∅ ∧
    ¬ (Set.univ : Set Bool).Pairwise (fun _ _ => ({true} : Set Bool) ∩ {true} = ∅) := by
  refine ⟨(Set.subsingleton_singleton (a := ({true} : Set Bool))).pairwise _, ?_⟩
  intro h
  have hroot := h (Set.mem_univ false) (Set.mem_univ true) Bool.false_ne_true
  simp at hroot
