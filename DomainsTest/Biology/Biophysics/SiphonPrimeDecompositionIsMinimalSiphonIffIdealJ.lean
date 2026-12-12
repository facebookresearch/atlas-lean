/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SiphonPrimeDecompositionIsMinimalSiphonIffIdealJ

/-!
# Tests for minimal siphons from `J_G`

On the two-species reaction cycle, every species occurs and the network is weakly reversible.
The only minimal siphon is the full species set, so the theorem characterizes the minimal
variable sets over `J_G` as exactly the full set, in both the positive and the negative case.
-/

namespace DomainsTest.Biology.Biophysics.SiphonPrimeDecompositionIsMinimalSiphonIffIdealJ

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
open Domains.Biology.Biophysics.SiphonPrimeDecompositionWanted

private def atom (a i : Bool) : ℕ := if i = a then 1 else 0

private def swapNetwork : ReactionNetwork Bool Bool where
  src := atom
  prod := fun r => atom (!r)

private theorem atom_hit_iff (U : Finset Bool) (a : Bool) :
    (∃ i ∈ U, 0 < atom a i) ↔ a ∈ U := by
  constructor
  · rintro ⟨i, hi, hpos⟩
    by_cases h : i = a
    · simpa only [h] using hi
    · simp [atom, h] at hpos
  · exact fun ha => ⟨a, ha, by simp [atom]⟩

private theorem swap_hocc : AllSpeciesOccur swapNetwork := by
  intro s
  refine ⟨s, Or.inl ?_⟩
  simp [swapNetwork, atom]

private theorem swap_hwr : swapNetwork.IsWeaklyReversible := by
  intro r
  cases r
  · exact Relation.ReflTransGen.single ⟨true, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨false, rfl, rfl⟩

private theorem swap_minimal_siphon_iff (Z : Finset Bool) :
    IsMinimalSiphon swapNetwork Z ↔ Z = Finset.univ := by
  rw [isMinimalSiphon_iff_minimal_reaction_closed]
  simp only [swapNetwork, atom_hit_iff]
  apply minimal_iff_eq ⟨Finset.univ_nonempty, fun r _ => Finset.mem_univ r⟩
  rintro U ⟨⟨i, hi⟩, hclosed⟩
  intro j _
  cases i <;> cases j <;> first | exact hi | exact hclosed _ hi

-- The two-cycle's minimal variable sets over `J_G` are exactly the full species set.
example (Z : Finset Bool) : IsMinimalVarSet (idealJ swapNetwork) Z ↔ Z = Finset.univ := by
  rw [← isMinimalSiphon_iff_idealJ swapNetwork swap_hocc swap_hwr Z]
  exact swap_minimal_siphon_iff Z

-- Positive instance: both species form a minimal variable set over `J_G`.
example : IsMinimalVarSet (idealJ swapNetwork) Finset.univ :=
  (isMinimalSiphon_iff_idealJ swapNetwork swap_hocc swap_hwr _).mp
    ((swap_minimal_siphon_iff _).mpr rfl)

-- Negative instance: a single species is not a minimal variable set over `J_G`.
example : ¬ IsMinimalVarSet (idealJ swapNetwork) {false} := by
  intro hvar
  have hsip := (isMinimalSiphon_iff_idealJ swapNetwork swap_hocc swap_hwr _).mpr hvar
  have heq := (swap_minimal_siphon_iff _).mp hsip
  exact absurd heq (by decide)

end DomainsTest.Biology.Biophysics.SiphonPrimeDecompositionIsMinimalSiphonIffIdealJ
