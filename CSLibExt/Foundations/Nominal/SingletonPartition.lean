/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.PartitionBound

/-!
# Finite subcovers and the singleton partition of equality atoms

In Lemma 4 of Klin, Lasota and Toruńczyk, *Nondeterministic and co-Nondeterministic
Implies Deterministic, for Data Languages* (FoSSaCS 2021), the counting proof uses finite
partitions. Finiteness of the partition does not follow from orbit-finiteness of the family:
on an infinite set of atoms the singletons form a one-orbit family of support dimension at most one,
yet partition the carrier into infinitely many pieces.

For partitions given as a set of nonempty, pairwise disjoint cells, a finite subcover is
equivalent to finiteness. Thus one can use either hypothesis to apply the finite bound.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-- A finite subcover of a partition into nonempty cells already contains every cell. -/
theorem eq_coe_of_partition_subcover {ι X : Type*} {K : ι → Set X} {P : Set ι}
    (hne : ∀ i ∈ P, (K i).Nonempty) (hd : P.PairwiseDisjoint K) {F : Finset ι}
    (hsub : (F : Set ι) ⊆ P) (hc : (⋃ i ∈ F, K i) = Set.univ) : P = (F : Set ι) := by
  refine Set.Subset.antisymm ?_ hsub
  intro i hi
  obtain ⟨x, hx⟩ := hne i hi
  have hx' : x ∈ ⋃ j ∈ F, K j := hc ▸ Set.mem_univ _
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx'
  by_contra h
  exact Set.disjoint_left.mp (hd hi (hsub hj) (fun h' => h (h' ▸ hj))) hx hxj

/-- A partition into nonempty cells has a finite subcover precisely if its index set is finite. -/
theorem finite_partition_iff_subcover {ι X : Type*} {K : ι → Set X} {P : Set ι}
    (hne : ∀ i ∈ P, (K i).Nonempty) (hd : P.PairwiseDisjoint K)
    (hc : (⋃ i ∈ P, K i) = Set.univ) :
    P.Finite ↔ ∃ F : Finset ι, (F : Set ι) ⊆ P ∧ (⋃ i ∈ F, K i) = Set.univ := by
  constructor
  · intro hf
    exact ⟨hf.toFinset, hf.coe_toFinset.le, by simpa only [hf.mem_toFinset] using hc⟩
  · rintro ⟨F, hsub, hcov⟩
    rw [eq_coe_of_partition_subcover hne hd hsub hcov]
    exact F.finite_toSet

namespace SingletonPartition

variable {Atom : Type*} [DecidableEq Atom]

/-- The cell containing `a` in the partition into singleton atoms. -/
def cell (a : Atom) : FSSet Atom Atom :=
  ⟨{a}, ⟨{a}, fun π hπ => by
    rw [Set.smul_set_singleton]
    exact congrArg (fun b : Atom => ({b} : Set Atom)) (hπ (by simp : a ∈ (({a} : Finset Atom) :
      Set Atom)))⟩⟩

@[simp] theorem smul_cell (π : Equiv.Perm Atom) (a : Atom) : π • cell a = cell (π a) :=
  FSSet.ext Set.smul_set_singleton

/-- On an infinite type of equality atoms, the singleton cells form an infinite partition with
just one orbit, and each cell has least support of size at most one. This witnesses the need for
the finite-partition hypothesis in `card_le_of_isFinitePartition`. -/
theorem infinite_partition [Infinite Atom] :
    let P := Set.range (cell (Atom := Atom))
    P.Infinite ∧ (∀ (π : Equiv.Perm Atom) F, F ∈ P → π • F ∈ P) ∧
    HasAtMostOrbits (Equiv.Perm Atom) P 1 ∧ (∀ F ∈ P, (permSupp (Atom := Atom) F).card ≤ 1) ∧
    (∀ F ∈ P, F.carrier.Nonempty) ∧ P.PairwiseDisjoint FSSet.carrier ∧
    (⋃ F ∈ P, F.carrier) = Set.univ := by
  classical
  intro P
  have hinj : Function.Injective (cell (Atom := Atom)) := fun _ _ h =>
    Set.singleton_injective (congrArg FSSet.carrier h)
  refine ⟨Set.infinite_range_of_injective hinj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro π _ ⟨a, rfl⟩
    exact ⟨π a, (smul_cell π a).symm⟩
  · obtain ⟨a⟩ := (inferInstance : Nonempty Atom)
    refine ⟨{cell a}, (Finset.card_singleton _).le, ?_, ?_⟩
    · intro F hF
      exact Finset.mem_singleton.mp hF ▸ Set.mem_range_self a
    · rintro _ ⟨b, rfl⟩
      exact ⟨cell a, Finset.mem_singleton_self _, Equiv.swap a b, by simp⟩
  · rintro _ ⟨a, rfl⟩
    have hs : MulAction.Supports (Equiv.Perm Atom) (({a} : Finset Atom) : Set Atom) (cell a) :=
      fun π hπ => by rw [smul_cell, show π a = a from hπ (by simp)]
    exact (Finset.card_le_card (permSupp_subset hs)).trans (Finset.card_singleton _).le
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact Set.disjoint_singleton.mpr (fun h => hab (congrArg cell h))
  · apply Set.eq_univ_of_forall
    exact fun a => Set.mem_iUnion₂.mpr ⟨cell a, ⟨a, rfl⟩, rfl⟩

end SingletonPartition

end Cslib.Nominal
