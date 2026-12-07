/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Nominal.PartitionBound

namespace Cslib.Nominal.Tests

open scoped Pointwise

-- Bridge check: `permSupp` agrees with `Cslib.Nominal.supp` on equality atoms `ℕ`.
example (a : ℕ) : permSupp (Atom := ℕ) a = {a} := by
  ext b
  simp only [Finset.mem_singleton]
  constructor
  · intro hb
    by_contra hne
    have hsub : permSupp (Atom := ℕ) a ⊆ {a} :=
      permSupp_subset (MulAction.supports_of_mem (Equiv.Perm ℕ) (by simp))
    exact hne (Finset.mem_singleton.mp (hsub hb))
  · intro hba
    subst hba
    by_contra hnb
    obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := ℕ)).exists_notMem_finset
      (insert b (permSupp (Atom := ℕ) b))
    have hcb : c ≠ b := fun h => hc (by rw [h]; exact Finset.mem_insert_self b _)
    have hcS : c ∉ permSupp (Atom := ℕ) b := fun h => hc (Finset.mem_insert_of_mem h)
    have hfix : Equiv.swap b c • b = b :=
      permSupp_supports (Atom := ℕ) b (Equiv.swap b c) fun {x} hx => by
        have hxb : x ≠ b := fun h => hnb (h ▸ hx)
        have hxc : x ≠ c := fun h => hcS (h ▸ hx)
        exact Equiv.swap_apply_of_ne_of_ne hxb hxc
    change Equiv.swap b c b = b at hfix
    rw [Equiv.swap_apply_left] at hfix
    exact hcb hfix

-- `suppOver` strips the frozen constant set `C` from the least support.
example (a : ℕ) : suppOver (Atom := ℕ) ({a} : Finset ℕ) a = ∅ := by
  have hsub : permSupp (Atom := ℕ) a ⊆ {a} :=
    permSupp_subset (MulAction.supports_of_mem (Equiv.Perm ℕ) (by simp))
  simp [suppOver, Finset.sdiff_eq_empty_iff_subset.mpr hsub]

-- Finite bijection extension fixing constants `C` (equality-atom homogeneity).
example : ∃ π : FixingPerm ℕ ({0} : Finset ℕ), π.1 1 = 2 ∧ π.1 2 = 3 := by
  have hdisj : Disjoint ({1, 2} : Finset ℕ) ({0} : Finset ℕ) := by decide
  have hinj : Set.InjOn (fun n => n + 1) (({1, 2} : Finset ℕ) : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have havoid : ∀ a ∈ ({1, 2} : Finset ℕ), a + 1 ∉ ({0} : Finset ℕ) := by decide
  obtain ⟨π, hfix, hπ⟩ := exists_finPerm_fixing_of_injOn hdisj hinj havoid
  refine ⟨⟨π.1, (mem_fixingSubgroup_iff _).mpr fun a ha => hfix a ha⟩,
    hπ 1 (by decide), hπ 2 (by decide)⟩

-- Lemma 2: adding `k` constants multiplies the orbit count by at most `(k + 1)^d`.
example (C : Finset ℕ) :
    HasAtMostOrbits (FixingPerm ℕ (∅ ∪ C)) (Set.univ : Set ℕ) (1 * (C.card + 1) ^ 1) := by
  have horb : HasAtMostOrbits (FixingPerm ℕ (∅ : Finset ℕ)) (Set.univ : Set ℕ) 1 := by
    refine ⟨{0}, by simp, Set.subset_univ _, fun a _ => ?_⟩
    exact ⟨0, Finset.mem_singleton_self 0,
      ⟨Equiv.swap 0 a, (mem_fixingSubgroup_iff _).mpr fun _ h => absurd h (Finset.notMem_empty _)⟩,
      Equiv.swap_apply_left 0 a⟩
  have hdim : ∀ a ∈ (Set.univ : Set ℕ), (suppOver (Atom := ℕ) (∅ : Finset ℕ) a).card ≤ 1 := by
    intro a _
    have hsub : permSupp (Atom := ℕ) a ⊆ {a} :=
      permSupp_subset (MulAction.supports_of_mem (Equiv.Perm ℕ) (by simp))
    simpa [suppOver] using (Finset.card_le_card hsub).trans (by simp)
  exact hasAtMostOrbits_add_constants C (fun _ _ _ => Set.mem_univ _) horb hdim

-- Lemma 1 & Lemma 4 sanity on the 2-orbit family of singletons `{{a} | a ∈ ℕ}`
-- together with co-singletons `{ℕ \ {a} | a ∈ ℕ}`.
private theorem perm_inv_fix {π : Equiv.Perm ℕ} {a : ℕ} (ha : π a = a) : π⁻¹ a = a := by
  have h := congrArg (fun x => π⁻¹ x) ha
  simpa using h.symm

private def singletonFS (a : ℕ) : FSSet ℕ ℕ where
  carrier := {a}
  finiteSupport := ⟨{a}, fun π hπ => by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_singleton_iff, Set.mem_singleton_iff]
    have ha : π a = a := hπ (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
    have ha' := perm_inv_fix ha
    exact ⟨fun hx => π⁻¹.injective (hx.trans ha'.symm), fun hx => hx ▸ ha'⟩⟩

private def coSingletonFS (a : ℕ) : FSSet ℕ ℕ where
  carrier := ({a} : Set ℕ)ᶜ
  finiteSupport := ⟨{a}, fun π hπ => by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_singleton_iff]
    have ha : π a = a := hπ (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
    have ha' := perm_inv_fix ha
    exact not_congr ⟨fun hx => π⁻¹.injective (hx.trans ha'.symm), fun hx => hx ▸ ha'⟩⟩

private abbrev singleCoSingleFam : Set (FSSet ℕ ℕ) :=
  Set.range singletonFS ∪ Set.range coSingletonFS

private theorem singletonFS_smul (π : Equiv.Perm ℕ) (a : ℕ) :
    π • singletonFS a = singletonFS (π a) := by
  ext x
  change x ∈ π • ({a} : Set ℕ) ↔ x = π a
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_singleton_iff]
  exact ⟨fun h => by simpa using congrArg π h, fun h => by simp [h]⟩

private theorem coSingletonFS_smul (π : Equiv.Perm ℕ) (a : ℕ) :
    π • coSingletonFS a = coSingletonFS (π a) := by
  ext x
  change x ∈ π • (({a} : Set ℕ)ᶜ) ↔ x ≠ π a
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact not_congr ⟨fun h => by simpa using congrArg π h, fun h => by simp [h]⟩

private theorem singleCoSingleFam_inv (π : Equiv.Perm ℕ) {F : FSSet ℕ ℕ}
    (hF : F ∈ singleCoSingleFam) : π • F ∈ singleCoSingleFam := by
  rcases hF with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨π a, (singletonFS_smul π a).symm⟩
  · exact Or.inr ⟨π a, (coSingletonFS_smul π a).symm⟩

private theorem singleCoSingleFam_orbits :
    HasAtMostOrbits (Equiv.Perm ℕ) singleCoSingleFam 2 := by
  classical
  refine ⟨{singletonFS 0, coSingletonFS 0}, Finset.card_le_two, ?_, ?_⟩
  · intro F hF
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hF) with rfl | h2
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, (Finset.mem_singleton.mp h2).symm⟩
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine ⟨singletonFS 0, Finset.mem_insert_self _ _, Equiv.swap 0 a, ?_⟩
      change Equiv.swap 0 a • singletonFS 0 = singletonFS a
      rw [singletonFS_smul, Equiv.swap_apply_left]
    · refine ⟨coSingletonFS 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Equiv.swap 0 a, ?_⟩
      change Equiv.swap 0 a • coSingletonFS 0 = coSingletonFS a
      rw [coSingletonFS_smul, Equiv.swap_apply_left]

private theorem singleCoSingleFam_dim :
    ∀ F ∈ singleCoSingleFam, (permSupp (Atom := ℕ) F).card ≤ 1 := by
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · have hsup : MulAction.Supports (Equiv.Perm ℕ) (({a} : Finset ℕ) : Set ℕ) (singletonFS a) :=
      FSSet.supports_iff_carrier.mpr fun π hπ => by
        ext x
        change x ∈ π • ({a} : Set ℕ) ↔ x ∈ ({a} : Set ℕ)
        rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_singleton_iff, Set.mem_singleton_iff]
        have ha : π a = a := hπ (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
        have ha' := perm_inv_fix ha
        exact ⟨fun hx => π⁻¹.injective (hx.trans ha'.symm), fun hx => hx ▸ ha'⟩
    exact (Finset.card_le_card (permSupp_subset hsup)).trans (by simp)
  · have hsup : MulAction.Supports (Equiv.Perm ℕ) (({a} : Finset ℕ) : Set ℕ) (coSingletonFS a) :=
      FSSet.supports_iff_carrier.mpr fun π hπ => by
        ext x
        change x ∈ π • (({a} : Set ℕ)ᶜ) ↔ x ∈ ({a} : Set ℕ)ᶜ
        rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff, Set.mem_compl_iff,
          Set.mem_singleton_iff, Set.mem_singleton_iff]
        have ha : π a = a := hπ (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
        have ha' := perm_inv_fix ha
        exact not_congr ⟨fun hx => π⁻¹.injective (hx.trans ha'.symm), fun hx => hx ▸ ha'⟩
    exact (Finset.card_le_card (permSupp_subset hsup)).trans (by simp)

-- Lemma 1 (`orbitFinite_splits`): the splits of singletons ∪ co-singletons are orbit-finite.
example :
    OrbitFinite (Equiv.Perm ℕ) ℕ
      {p : Set ℕ × Set ℕ | IsSplit (FSSet.carrier '' singleCoSingleFam) p.1 p.2} :=
  orbitFinite_splits singleCoSingleFam_inv singleCoSingleFam_orbits singleCoSingleFam_dim

-- Lemma 4 (`card_le_of_isFinitePartition`): any finite partition of `ℕ` into singletons and
-- co-singletons has cardinality bounded by `partitionSizeBound 2 1`.
example (P : Finset (FSSet ℕ ℕ))
    (hsub : (↑P : Set (FSSet ℕ ℕ)) ⊆ singleCoSingleFam)
    (hne : ∀ F ∈ P, F.carrier.Nonempty)
    (hdisj : (P : Set (FSSet ℕ ℕ)).PairwiseDisjoint FSSet.carrier)
    (hcov : (⋃ F ∈ P, F.carrier) = Set.univ) :
    P.card ≤ partitionSizeBound 2 1 :=
  card_le_of_isFinitePartition singleCoSingleFam_inv singleCoSingleFam_orbits
    singleCoSingleFam_dim hsub hne hdisj hcov

-- Direct recursion evaluations of `splitSupportBound`.
example : splitSupportBound 0 1 1 = 0 := rfl

example : splitSupportBound 2 1 1 = 3 := rfl

end Cslib.Nominal.Tests
