/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsUnitEquivProfileOfEExtremal
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for extremal unit-weighted profiles

Concrete extremal sequences modulo two, four and eight give profiles with prescribed multiplicities.
The modulo-four example includes a permutation, unit scaling, repeated top powers and a zero.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

namespace MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsUnitEquivProfileOfEExtremal

private def inputTwo : Fin 2 → ZMod 2 := ![0, 1]

private def inputFour : Fin 5 → ZMod 4 := ![0, 2, 2, 2, 3]

private def profileFour : Fin 5 → ZMod 4 := ![1, 2, 2, 2, 0]

private theorem freeTwo :
    ¬ ∃ I : Finset (Fin 2), I.card = 2 ∧ ∃ a : Fin 2 → ZMod 2,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * inputTwo i = 0 := by
  apply MetaMathlibExt.eExtremal_of_unitEquiv_profile (r := 1) (by decide) inputTwo inputTwo
  · refine ⟨fun i hi => by omega, ?_, ?_⟩
    · decide
    · intro j
      fin_cases j <;> norm_num [inputTwo]
  · exact ⟨1, isUnit_one, Equiv.refl _, fun _ => 1, fun _ => isUnit_one, fun _ => by simp⟩

private theorem freeFour :
    ¬ ∃ I : Finset (Fin 5), I.card = 4 ∧ ∃ a : Fin 5 → ZMod 4,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * inputFour i = 0 := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 4
  apply MetaMathlibExt.eExtremal_of_unitEquiv_profile (r := 2) (by decide) inputFour profileFour
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      decide
    · decide
    · intro j
      fin_cases j
      · exact Or.inr ⟨0, by decide, rfl⟩
      · exact Or.inr ⟨1, by decide, by decide⟩
      · exact Or.inr ⟨1, by decide, by decide⟩
      · exact Or.inr ⟨1, by decide, by decide⟩
      · exact Or.inl rfl
  · refine ⟨1, isUnit_one, σ, ![1, 1, 1, 1, 3], ?_, ?_⟩
    · intro j
      fin_cases j <;> decide
    · intro j
      fin_cases j <;> simp only [σ, inputFour, profileFour, Equiv.swap_apply_def,
        Nat.reducePow, Nat.reduceAdd, Nat.add_one_sub_one, Fin.reduceFinMk,
        Fin.isValue, one_mul, Matrix.cons_val] <;> decide

private def inputEight : Fin 10 → ZMod 8 := ![1, 2, 4, 4, 4, 0, 0, 0, 0, 0]

private theorem freeEight :
    ¬ ∃ I : Finset (Fin 10), I.card = 8 ∧ ∃ a : Fin 10 → ZMod 8,
      (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * inputEight i = 0 := by
  apply MetaMathlibExt.eExtremal_of_unitEquiv_profile (r := 3) (by decide) inputEight inputEight
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hib : i ≤ 1 := by omega
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
    · decide
    · intro j
      fin_cases j <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨0, by decide, rfl⟩
      | exact Or.inr ⟨1, by decide, by decide⟩
      | exact Or.inr ⟨2, by decide, by decide⟩
  · exact ⟨1, isUnit_one, Equiv.refl _, fun _ => 1, fun _ => isUnit_one, fun _ => by simp⟩

private theorem top_preserved (a b t z : ZMod 4) (ha : IsUnit a) (hb : IsUnit b)
    (h : a * t = b * z) : t = 2 ↔ z = 2 := by
  revert a b t z
  decide

private theorem card_filter_perm {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (P : ι → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (σ i)).card = (Finset.univ.filter P).card := by
  classical
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩

public theorem one_top_power_mod_two :
    ∃ y : Fin 2 → ZMod 2, (Finset.univ.filter fun j => y j = 1).card = 1 := by
  classical
  have hresult := MetaMathlibExt.unitEquiv_profile_of_eExtremal (r := 1)
    (by decide) inputTwo freeTwo
  norm_num only at hresult
  obtain ⟨y, ⟨_, ho, _⟩, _⟩ := hresult
  change Fin 2 → ZMod 2 at y
  refine ⟨y, ?_⟩
  have hc : (Finset.univ.filter fun j => y j = 1).card ≤ 2 := by
    simpa using Finset.card_filter_le (s := Finset.univ) (fun j => y j = 1)
  have ho' : Odd (Finset.univ.filter fun j => y j = 1).card := by simpa using ho
  obtain ⟨k, hk⟩ := ho'
  omega

public theorem three_top_powers_and_one_zero_mod_four :
    ∃ y : Fin 5 → ZMod 4,
      (Finset.univ.filter fun j => y j = 2).card = 3 ∧
        (Finset.univ.filter fun j => y j = 0).card = 1 := by
  classical
  have hresult := MetaMathlibExt.unitEquiv_profile_of_eExtremal (r := 2)
    (by decide) inputFour freeFour
  norm_num only at hresult
  obtain ⟨y, _, c, hc, σ, b, hb, he⟩ := hresult
  change Fin 5 → ZMod 4 at y
  change Equiv.Perm (Fin 5) at σ
  change Fin 5 → ZMod 4 at b
  change ZMod 4 at c
  have ht : ∀ i, y (σ i) = 2 ↔ inputFour i = 2 :=
    fun i => top_preserved c (b i) _ _ hc (hb i) (he i)
  have hz : ∀ i, y (σ i) = 0 ↔ inputFour i = 0 := by
    intro i
    calc
      _ ↔ c * y (σ i) = 0 := hc.mul_right_eq_zero.symm
      _ ↔ b i * inputFour i = 0 := by rw [he]
      _ ↔ inputFour i = 0 := (hb i).mul_right_eq_zero
  refine ⟨y, ?_, ?_⟩
  · calc
      _ = (Finset.univ.filter fun j => y (σ j) = 2).card :=
        (card_filter_perm σ (fun j => y j = 2)).symm
      _ = 3 := by
        simp only [ht]
        change (Finset.univ.filter fun i => inputFour i = 2).card = 3
        decide
  · calc
      _ = (Finset.univ.filter fun j => y (σ j) = 0).card :=
        (card_filter_perm σ (fun j => y j = 0)).symm
      _ = 1 := by
        simp only [hz]
        change (Finset.univ.filter fun i => inputFour i = 0).card = 1
        decide

public theorem one_intermediate_power_mod_eight :
    ∃ y : Fin 10 → ZMod 8, (Finset.univ.filter fun j => y j = 2).card = 1 := by
  classical
  obtain ⟨y, ⟨hlow, _, _⟩, _⟩ := MetaMathlibExt.unitEquiv_profile_of_eExtremal
    (r := 3) (by decide) inputEight freeEight
  change Fin 10 → ZMod 8 at y
  refine ⟨y, ?_⟩
  simpa using hlow 1 (by decide)

end MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsUnitEquivProfileOfEExtremal
