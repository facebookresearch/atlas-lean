/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.QuantumInformation.StabilizerNormalizer

/-!
# Tests: the normalizer of a stabilizer group is its centralizer

On one qubit, `S = {I, Z}` is a stabilizer group. `Z` normalizes `S` while `X`
does not, the normalizer of `S` equals its centralizer, `S` sits inside its
normalizer, and `S` is normal in it.
-/

@[expose] public section

namespace CSLibExtTest.QuantumInformation.StabilizerNormalizer

open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted
open Cslib.StabilizerNormalizerWanted

/-- The one-qubit bit flip `X`. -/
abbrev pX : PauliGroup 1 := ⟨0, 1, 0⟩

/-- The one-qubit phase flip `Z`. -/
abbrev pZ : PauliGroup 1 := ⟨0, 0, 1⟩

/-- `S = {I, Z}` as a subgroup of the one-qubit Pauli group. -/
def stabSubgroup : Subgroup (PauliGroup 1) where
  carrier := {1, pZ}
  one_mem' := Set.mem_insert 1 {pZ}
  mul_mem' := by
    have hZZ : pZ * pZ = 1 := by decide
    rintro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simp
    · simp
    · rw [hZZ]
      simp
  inv_mem' := by
    have hZi : pZ⁻¹ = pZ := by decide
    rintro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · simp
    · rw [hZi]
      simp

/-- Membership in `stabSubgroup` unfolds to the two cases. -/
theorem mem_stabSubgroup {M : PauliGroup 1} : M ∈ stabSubgroup ↔ M = 1 ∨ M = pZ := by
  change M ∈ ({1, pZ} : Set (PauliGroup 1)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `S = {I, Z}` is a stabilizer group: it is abelian and `-I ∉ S`. -/
theorem stab_is_stabilizer : IsStabilizerGroup stabSubgroup := by
  constructor
  · intro a b ha hb
    rw [mem_stabSubgroup] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · simp
    · simp
    · rfl
  · intro h
    rw [mem_stabSubgroup] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- `Z` normalizes `S`: it commutes with `I` and with itself. -/
theorem stab_z_mem_normalizer :
    pZ ∈ Subgroup.normalizer (stabSubgroup : Set (PauliGroup 1)) := by
  have hmain := stabilizer_normalizer_eq_centralizer stabSubgroup stab_is_stabilizer
  apply (hmain.1 pZ).mpr
  intro M hM
  rw [mem_stabSubgroup] at hM
  rcases hM with rfl | rfl
  · change pZ * 1 = 1 * pZ
    simp
  · rfl

/-- `X` does not normalize `S`: it anticommutes with `Z`. -/
theorem stab_x_not_mem_normalizer :
    pX ∉ Subgroup.normalizer (stabSubgroup : Set (PauliGroup 1)) := by
  have hmain := stabilizer_normalizer_eq_centralizer stabSubgroup stab_is_stabilizer
  have hne : pX * pZ ≠ pZ * pX := by decide
  have hpZ : pZ ∈ stabSubgroup := mem_stabSubgroup.mpr (Or.inr rfl)
  intro h
  exact hne ((hmain.1 pX).mp h pZ hpZ)

/-- The normalizer of `S` equals its centralizer: `X` is in neither. -/
theorem stab_x_not_mem_centralizer :
    pX ∉ Subgroup.centralizer (stabSubgroup : Set (PauliGroup 1)) := by
  have hmain := stabilizer_normalizer_eq_centralizer stabSubgroup stab_is_stabilizer
  rw [← hmain.2.1]
  exact stab_x_not_mem_normalizer

/-- `S` sits inside its normalizer. -/
theorem stab_le_normalizer :
    stabSubgroup ≤ Subgroup.normalizer (stabSubgroup : Set (PauliGroup 1)) :=
  (stabilizer_normalizer_eq_centralizer stabSubgroup stab_is_stabilizer).2.2.1

/-- `S` is normal in its normalizer: conjugating `Z` by any normalizer element stays. -/
theorem stab_subgroupOf_conj_mem
    (g : Subgroup.normalizer (stabSubgroup : Set (PauliGroup 1))) :
    g * ⟨pZ, stab_z_mem_normalizer⟩ * g⁻¹
      ∈ stabSubgroup.subgroupOf
        (Subgroup.normalizer (stabSubgroup : Set (PauliGroup 1))) := by
  have hmain := stabilizer_normalizer_eq_centralizer stabSubgroup stab_is_stabilizer
  apply hmain.2.2.2.conj_mem
  exact Subgroup.mem_subgroupOf.mpr (mem_stabSubgroup.mpr (Or.inr rfl))

end CSLibExtTest.QuantumInformation.StabilizerNormalizer
