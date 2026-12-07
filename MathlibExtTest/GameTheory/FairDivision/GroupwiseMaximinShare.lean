/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.GroupwiseMaximinShare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for groupwise maximin share fairness

Two agents and two goods, each good worth `1` to each agent. Giving both goods to agent `1`
leaves agent `0` a restricted maximin share of `1` and nothing, so the allocation is neither
α-PMMS nor α-GMMS for any `α > 0`; giving each agent one good is 1-MMS. The two theorems of the
module turn α-GMMS into α-PMMS and the group of all agents into α-MMS.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.FairDivision.GroupwiseMaximinShare

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- Every good is worth `1` to every agent. -/
def ones : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- Both goods go to agent `1`. -/
def toOne : Fin 2 → Fin 2 := fun _ => 1

/-- Good `g` goes to agent `g`. -/
def oneEach : Fin 2 → Fin 2 := id

/-- With values `1`, a bundle is worth its number of goods. -/
theorem bundleValue_one {κ δ : Type*} (i : κ) (B : Finset δ) :
    bundleValue (fun (_ : κ) (_ : δ) => (1 : ℝ)) i B = B.card := by
  simp [bundleValue]

/-! ### Both goods to agent `1` -/

theorem mem_pair (g : Fin 2) : g ∈ ({0, 1} : Finset (Fin 2)) := by
  fin_cases g <;> simp

/-- Agent `0`'s maximin share restricted to both agents is `1`: one good each is the best split. -/
theorem restrictedMaximinShare_toOne :
    restrictedMaximinShare ones toOne {0, 1} ⟨0, by decide⟩ = 1 := by
  apply le_antisymm
  · apply restrictedMaximinShare_le_of_forall_exists
    intro P
    have h : ∃ k, (bundle P k).card ≤ 1 := by revert P; decide
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    rw [show (fun (k : ({0, 1} : Finset (Fin 2))) (g : {g // toOne g ∈ ({0, 1} : Finset (Fin 2))}) =>
      ones k g) = fun _ _ => (1 : ℝ) from rfl, bundleValue_one]
    exact_mod_cast hk
  · apply le_restrictedMaximinShare_of_forall_le _ _ _ _
      (fun g => ⟨g.1, mem_pair g.1⟩)
    intro k
    rw [show (fun (k : ({0, 1} : Finset (Fin 2))) (g : {g // toOne g ∈ ({0, 1} : Finset (Fin 2))}) =>
      ones k g) = fun _ _ => (1 : ℝ) from rfl, bundleValue_one]
    have h : ∀ k : ({0, 1} : Finset (Fin 2)), 1 ≤ (bundle (fun g :
        {g // toOne g ∈ ({0, 1} : Finset (Fin 2))} =>
          (⟨g.1, mem_pair g.1⟩ :
            ({0, 1} : Finset (Fin 2)))) k).card := by
      decide
    exact_mod_cast h k

/-- Agent `0` receives nothing. -/
theorem value_toOne_zero : value ones toOne 0 = 0 := by
  simp [value, bundleValue, bundle, toOne]

/-- Giving both goods to agent `1` is not α-PMMS for any `α > 0`. -/
theorem not_isAlphaPMMS_toOne {α : ℝ} (hα : 0 < α) : ¬ IsAlphaPMMS ones toOne α := by
  intro h
  have := h 0 1 (by decide)
  rw [restrictedMaximinShare_toOne, value_toOne_zero] at this
  linarith

/-- Nor is it α-GMMS, as the two-element groups would give α-PMMS. -/
theorem not_isAlphaGMMS_toOne {α : ℝ} (hα : 0 < α) : ¬ IsAlphaGMMS ones toOne α :=
  fun h => not_isAlphaPMMS_toOne hα
    ((forall_card_eq_two_iff_isAlphaPMMS ones toOne α).mp fun S _ i => h S i)

/-! ### The group of all agents and one good each -/

/-- The maximin share of each agent is `1`: the restricted share of `Finset.univ` for `toOne`. -/
theorem maximinShare_ones (i : Fin 2) : maximinShare ones i = 1 := by
  rw [← (restrictedMaximinShare_univ_and_alphaMMS_iff ones toOne 1).1 i]
  apply le_antisymm
  · apply restrictedMaximinShare_le_of_forall_exists
    intro P
    have h : ∃ k, (bundle P k).card ≤ 1 := by revert P; decide
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    rw [show (fun (k : (Finset.univ : Finset (Fin 2)))
      (g : {g // toOne g ∈ (Finset.univ : Finset (Fin 2))}) => ones k g) =
        fun _ _ => (1 : ℝ) from rfl, bundleValue_one]
    exact_mod_cast hk
  · apply le_restrictedMaximinShare_of_forall_le _ _ _ _
      (fun g => ⟨g.1, Finset.mem_univ _⟩)
    intro k
    rw [show (fun (k : (Finset.univ : Finset (Fin 2)))
      (g : {g // toOne g ∈ (Finset.univ : Finset (Fin 2))}) => ones k g) =
        fun _ _ => (1 : ℝ) from rfl, bundleValue_one]
    have h : ∀ k : (Finset.univ : Finset (Fin 2)), 1 ≤ (bundle (fun g :
        {g // toOne g ∈ (Finset.univ : Finset (Fin 2))} =>
          (⟨g.1, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin 2)))) k).card := by
      decide
    exact_mod_cast h k

/-- Each agent values its one good at `1`. -/
theorem value_oneEach (i : Fin 2) : value ones oneEach i = 1 := by
  fin_cases i <;> simp [value, bundleValue, bundle, oneEach, ones] <;> decide

/-- One good each is 1-MMS, so it meets the condition of 1-GMMS for the group of all agents. -/
theorem oneEach_univ (i : (Finset.univ : Finset (Fin 2))) :
    1 * restrictedMaximinShare ones oneEach Finset.univ i ≤ value ones oneEach i :=
  (restrictedMaximinShare_univ_and_alphaMMS_iff ones oneEach 1).2.mpr
    (fun i => by rw [maximinShare_ones, value_oneEach]; norm_num) i

/-- α-GMMS gives α-PMMS and α-MMS, for any instance. -/
example {ι γ : Type*} [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (v : ι → γ → ℝ) (X : γ → ι) (α : ℝ) (h : IsAlphaGMMS v X α) :
    IsAlphaPMMS v X α ∧ ∀ i, α * maximinShare v i ≤ value v X i :=
  ⟨(forall_card_eq_two_iff_isAlphaPMMS v X α).mp fun S _ i => h S i,
    (restrictedMaximinShare_univ_and_alphaMMS_iff v X α).2.mp fun i => h _ i⟩

end MathlibExtTest.GameTheory.FairDivision.GroupwiseMaximinShare
