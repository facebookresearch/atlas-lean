/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Nominal.ImaginaryPartitionBound

/-!
# Tests for deductively closed imaginary support systems, splits, and partition bounds

Unit tests exercising `DclSystem.ofPerm`, `dclSupp`, `dclSuppOver`, Lemma 2
(`hasAtMostOrbits_add_constants`), the `ofPerm` specializations of `dclSplitOrbitBound` and
`dclPartitionSizeBound`, Lemma 1 (`splits_support_card_le`, `hasAtMostOrbits_splits`,
`orbitFinite_splits`), and Lemma 4 (`card_le_of_isFinitePartition`) on concrete instances over `ℕ`.
-/

namespace Cslib.Nominal.ImaginarySplitsTests

open scoped Pointwise

/-- `DclNominalSet` instance for `ℕ` under `(Equiv.Perm ℕ, ℕ)`. -/
private instance : DclNominalSet (Equiv.Perm ℕ) ℕ ℕ where
  finiteSupport n := ⟨{n}, fun _ hπ => hπ (Finset.mem_singleton_self n)⟩

/-- Exact least `dcl`-closed support of an atom `n : ℕ` in `DclSystem.ofPerm ℕ` is `{n}`. -/
example (n : ℕ) : (DclSystem.ofPerm ℕ).dclSupp n = {n} := by
  have hsub : (DclSystem.ofPerm ℕ).dclSupp n ⊆ {n} :=
    (DclSystem.ofPerm ℕ).dclSupp_subset_of_isClosed
      (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
      (fun _ hπ => hπ (Finset.mem_singleton_self n))
  refine Finset.Subset.antisymm hsub fun m hm => ?_
  have rfl_mn : m = n := Finset.mem_singleton.mp hm
  subst rfl_mn
  by_contra hn
  have hempty : (DclSystem.ofPerm ℕ).dclSupp m = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
      hn ((Finset.mem_singleton.mp (hsub hu)) ▸ hu)
  have hfix := (DclSystem.ofPerm ℕ).dclSupp_supports m (Equiv.swap m (m + 1)) fun u hu => by
    rw [hempty] at hu
    exact absurd (Finset.mem_coe.mp hu) (Finset.notMem_empty _)
  have hne : Equiv.swap m (m + 1) m = m := hfix
  rw [Equiv.swap_apply_left] at hne
  omega

/-- Definitional specialization of `dclSplitOrbitBound` and `dclPartitionSizeBound` on
`DclSystem.ofPerm ℕ`. -/
example (l d : ℕ) :
    dclSplitOrbitBound (DclSystem.ofPerm ℕ).univBound l d = splitOrbitBound l d ∧
      dclPartitionSizeBound (DclSystem.ofPerm ℕ).univBound l d = partitionSizeBound l d :=
  ⟨rfl, rfl⟩

/-- Singleton `{n}` as a `DclFSSet` over `(Equiv.Perm ℕ, ℕ)`. -/
private def singDcl (n : ℕ) : DclFSSet (Equiv.Perm ℕ) ℕ ℕ where
  carrier := {n}
  finiteSupport := ⟨{n}, fun π hπ => by
    have hfix : π • n = n := hπ (Finset.mem_singleton_self n)
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [← hfix, ← h, smul_inv_smul],
      fun h => by rw [h, inv_smul_eq_iff, hfix]⟩⟩

private def complSingDcl (n : ℕ) : DclFSSet (Equiv.Perm ℕ) ℕ ℕ where
  carrier := {n}ᶜ
  finiteSupport := ⟨{n}, fun π hπ => by
    have hfix : π • n = n := hπ (Finset.mem_singleton_self n)
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_singleton_iff]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hfix, ← h, smul_inv_smul]
    · rw [h, inv_smul_eq_iff, hfix]⟩

private theorem singDcl_smul (π : Equiv.Perm ℕ) (n : ℕ) :
    π • singDcl n = singDcl (π • n) := by
  ext x
  change x ∈ π • ({n} : Set ℕ) ↔ x = π • n
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_singleton_iff]
  exact ⟨fun h => by rw [← h, smul_inv_smul], fun h => by rw [h, inv_smul_smul]⟩

private theorem complSingDcl_smul (π : Equiv.Perm ℕ) (n : ℕ) :
    π • complSingDcl n = complSingDcl (π • n) := by
  ext x
  change x ∈ π • ({n}ᶜ : Set ℕ) ↔ x ≠ π • n
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact not_congr ⟨fun h => by rw [← h, smul_inv_smul], fun h => by rw [h, inv_smul_smul]⟩

open scoped Classical in
example :
    let ℱ : Set (DclFSSet (Equiv.Perm ℕ) ℕ ℕ) :=
      Set.range singDcl ∪ Set.range complSingDcl
    OrbitFinite (Equiv.Perm ℕ) ℕ
      {p : Set ℕ × Set ℕ | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2} ∧
      ({singDcl 0, complSingDcl 0} : Finset (DclFSSet (Equiv.Perm ℕ) ℕ ℕ)).card ≤
        dclPartitionSizeBound (DclSystem.ofPerm ℕ).univBound 2 1 := by
  intro ℱ
  have hℱinv : ∀ π : Equiv.Perm ℕ, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact Or.inl ⟨π • n, (singDcl_smul π n).symm⟩
    · exact Or.inr ⟨π • n, (complSingDcl_smul π n).symm⟩
  have hOrb1 : HasAtMostOrbits (Equiv.Perm ℕ) (Set.range singDcl) 1 :=
    ⟨{singDcl 0}, le_rfl, fun _ h => Finset.mem_singleton.mp h ▸ ⟨0, rfl⟩, by
      rintro _ ⟨n, rfl⟩
      refine ⟨singDcl 0, Finset.mem_singleton_self _, Equiv.swap 0 n, ?_⟩
      change Equiv.swap 0 n • singDcl 0 = singDcl n
      rw [singDcl_smul]
      change singDcl (Equiv.swap 0 n 0) = singDcl n
      rw [Equiv.swap_apply_left]⟩
  have hOrb2 : HasAtMostOrbits (Equiv.Perm ℕ) (Set.range complSingDcl) 1 :=
    ⟨{complSingDcl 0}, le_rfl, fun _ h => Finset.mem_singleton.mp h ▸ ⟨0, rfl⟩, by
      rintro _ ⟨n, rfl⟩
      refine ⟨complSingDcl 0, Finset.mem_singleton_self _, Equiv.swap 0 n, ?_⟩
      change Equiv.swap 0 n • complSingDcl 0 = complSingDcl n
      rw [complSingDcl_smul]
      change complSingDcl (Equiv.swap 0 n 0) = complSingDcl n
      rw [Equiv.swap_apply_left]⟩
  have hℱorb : HasAtMostOrbits (Equiv.Perm ℕ) ℱ 2 := hOrb1.union hOrb2
  have hℱdim : ∀ F ∈ ℱ, ((DclSystem.ofPerm ℕ).dclSupp F).card ≤ 1 := by
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have hsub := (DclSystem.ofPerm ℕ).dclSupp_subset_of_isClosed
        (T := {n}) (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
        (DclFSSet.supports_iff_carrier.mpr fun π hπ => by
          have := congrArg DclFSSet.carrier (singDcl_smul π n)
          simpa [hπ (Finset.mem_singleton_self n)] using this)
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub := (DclSystem.ofPerm ℕ).dclSupp_subset_of_isClosed
        (T := {n}) (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
        (DclFSSet.supports_iff_carrier.mpr fun π hπ => by
          have := congrArg DclFSSet.carrier (complSingDcl_smul π n)
          simpa [hπ (Finset.mem_singleton_self n)] using this)
      exact (Finset.card_le_card hsub).trans (by simp)
  refine ⟨(DclSystem.ofPerm ℕ).orbitFinite_splits ℕ hℱinv hℱorb hℱdim, ?_⟩
  apply (DclSystem.ofPerm ℕ).card_le_of_isFinitePartition hℱinv hℱorb hℱdim
  · intro F hF
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hF) with rfl | hF'
    · exact Or.inl ⟨0, rfl⟩
    · rw [Finset.mem_singleton.mp hF']
      exact Or.inr ⟨0, rfl⟩
  · intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF'
    · exact ⟨0, rfl⟩
    · rw [Finset.mem_singleton.mp hF']
      exact ⟨1, Nat.one_ne_zero⟩
  · intro F₁ hF₁ F₂ hF₂ hne
    rcases Finset.mem_insert.mp hF₁ with rfl | h₁ <;>
      rcases Finset.mem_insert.mp hF₂ with rfl | h₂
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp h₂]
      exact disjoint_compl_right
    · rw [Finset.mem_singleton.mp h₁]
      exact disjoint_compl_left
    · exact absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hne
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop, Set.mem_univ,
      iff_true]
    by_cases hx : x = 0
    · exact ⟨singDcl 0, Or.inl rfl, hx⟩
    · exact ⟨complSingDcl 0, Or.inr rfl, hx⟩

/-- Relative support `dclSuppOver {0} 0 = ∅` and Lemma 2 (`hasAtMostOrbits_add_constants`) on `ℕ`.
-/
example :
    (DclSystem.ofPerm ℕ).dclSuppOver {0} (0 : ℕ) = ∅ ∧
      HasAtMostOrbits (dclFixing (Equiv.Perm ℕ) ((∅ : Finset ℕ) ∪ {0}))
        (Set.univ : Set ℕ) (1 * (({0} : Finset ℕ).card + 1) ^ 1) := by
  have h0 : (DclSystem.ofPerm ℕ).dclSupp (0 : ℕ) ⊆ {0} :=
    (DclSystem.ofPerm ℕ).dclSupp_subset_of_isClosed
      (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
      (fun _ hπ => hπ (Finset.mem_singleton_self 0))
  refine ⟨Finset.sdiff_eq_empty_iff_subset.mpr h0, ?_⟩
  have hOrb0 : HasAtMostOrbits (dclFixing (Equiv.Perm ℕ) (∅ : Finset ℕ)) (Set.univ : Set ℕ) 1 :=
    ⟨{0}, le_rfl, fun _ _ => Set.mem_univ _, fun n _ =>
      ⟨0, Finset.mem_singleton_self 0,
        ⟨Equiv.swap 0 n, mem_dclFixing_iff.mpr fun _ h => absurd h (Finset.notMem_empty _)⟩,
        Equiv.swap_apply_left 0 n⟩⟩
  refine (DclSystem.ofPerm ℕ).hasAtMostOrbits_add_constants {0}
    (DclSystem.ofPerm ℕ).isClosed_empty
    (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
    (fun _ _ _ => Set.mem_univ _) hOrb0 fun n _ => ?_
  have hsub : (DclSystem.ofPerm ℕ).dclSupp n ⊆ {n} :=
    (DclSystem.ofPerm ℕ).dclSupp_subset_of_isClosed
      (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
      (fun _ hπ => hπ (Finset.mem_singleton_self n))
  simpa using (Finset.card_le_card hsub).trans (by simp)

open scoped Classical in
/-- Direct check of `splits_support_card_le` and `hasAtMostOrbits_splits` on `ℱ = range singDcl ∪
range complSingDcl`. -/
example :
    let ℱ : Set (DclFSSet (Equiv.Perm ℕ) ℕ ℕ) :=
      Set.range singDcl ∪ Set.range complSingDcl
    HasAtMostOrbits (Equiv.Perm ℕ)
      {p : Set ℕ × Set ℕ | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2}
      (dclSplitOrbitBound (DclSystem.ofPerm ℕ).univBound 2 1) ∧
      ∃ S : Finset ℕ, S.card ≤ splitSupportBound 2 2 1 ∧
        MulAction.Supports (Equiv.Perm ℕ) (S : Set ℕ) ({0} : Set ℕ) := by
  intro ℱ
  have hℱinv : ∀ π : Equiv.Perm ℕ, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact Or.inl ⟨π • n, (singDcl_smul π n).symm⟩
    · exact Or.inr ⟨π • n, (complSingDcl_smul π n).symm⟩
  have hOrb1 : HasAtMostOrbits (Equiv.Perm ℕ) (Set.range singDcl) 1 :=
    ⟨{singDcl 0}, le_rfl, fun _ h => Finset.mem_singleton.mp h ▸ ⟨0, rfl⟩, by
      rintro _ ⟨n, rfl⟩
      refine ⟨singDcl 0, Finset.mem_singleton_self _, Equiv.swap 0 n, ?_⟩
      change Equiv.swap 0 n • singDcl 0 = singDcl n
      rw [singDcl_smul]
      exact congrArg singDcl (Equiv.swap_apply_left 0 n)⟩
  have hOrb2 : HasAtMostOrbits (Equiv.Perm ℕ) (Set.range complSingDcl) 1 :=
    ⟨{complSingDcl 0}, le_rfl, fun _ h => Finset.mem_singleton.mp h ▸ ⟨0, rfl⟩, by
      rintro _ ⟨n, rfl⟩
      refine ⟨complSingDcl 0, Finset.mem_singleton_self _, Equiv.swap 0 n, ?_⟩
      change Equiv.swap 0 n • complSingDcl 0 = complSingDcl n
      rw [complSingDcl_smul]
      exact congrArg complSingDcl (Equiv.swap_apply_left 0 n)⟩
  have hℱorb : HasAtMostOrbits (Equiv.Perm ℕ) ℱ 2 := hOrb1.union hOrb2
  have hℱdim : ∀ F ∈ ℱ, ((DclSystem.ofPerm ℕ).dclSupp F).card ≤ 1 := by
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact (Finset.card_le_card ((DclSystem.ofPerm ℕ).dclSupp_subset_of_isClosed
        (T := {n}) (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
        (DclFSSet.supports_iff_carrier.mpr fun π hπ => by
          have := congrArg DclFSSet.carrier (singDcl_smul π n)
          simpa [hπ (Finset.mem_singleton_self n)] using this))).trans (by simp)
    · exact (Finset.card_le_card ((DclSystem.ofPerm ℕ).dclSupp_subset_of_isClosed
        (T := {n}) (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
        (DclFSSet.supports_iff_carrier.mpr fun π hπ => by
          have := congrArg DclFSSet.carrier (complSingDcl_smul π n)
          simpa [hπ (Finset.mem_singleton_self n)] using this))).trans (by simp)
  have hsp : IsSplit (DclFSSet.carrier '' ℱ) ({0} : Set ℕ) ({0}ᶜ : Set ℕ) := by
    refine ⟨Set.union_compl_self _, disjoint_compl_right,
      ⟨{({0} : Set ℕ)}, ?_, ?_⟩, ⟨{({0}ᶜ : Set ℕ)}, ?_, ?_⟩⟩
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_singleton] at hA; subst hA
      exact ⟨singDcl 0, Or.inl ⟨0, rfl⟩, rfl⟩
    · simp
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_singleton] at hA; subst hA
      exact ⟨complSingDcl 0, Or.inr ⟨0, rfl⟩, rfl⟩
    · simp
  obtain ⟨S, -, hSc, hSU, -⟩ :=
    (DclSystem.ofPerm ℕ).splits_support_card_le hℱinv hℱorb hℱdim hsp
  exact ⟨(DclSystem.ofPerm ℕ).hasAtMostOrbits_splits hℱinv hℱorb hℱdim, S, hSc, hSU⟩

end Cslib.Nominal.ImaginarySplitsTests
