/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.TwoAgentEFX
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for the two-agent sorted greedy cut and choose

Numerical runs of the technique in `MathlibExt.GameTheory.FairDivision.TwoAgentEFX`: the heavy
profile of week 8 (exercise 8.3), a profile in which ties occur for both the cutter and the
chooser, a profile with zero values, the empty set of goods, and two stronger claims that fail:
the outcome need not be envy-free, and without sorting the greedy partition need not be EFX.
-/

namespace MathlibExtTest.GameTheory.FairDivision.TwoAgentEFX

open MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-! ### Heavy profile: both agents value the goods at `3, 1, 1` -/

/-- Heavy profile: both agents value goods `0, 1, 2` at `3, 1, 1`. -/
def heavyVal : Fin 2 → Fin 3 → ℝ := fun _ => ![3, 1, 1]

/-- The run of exercise 8.3: good `0` to bundle `0` (a tie), goods `1` and `2` to bundle `1`. -/
def heavySide : Fin 3 → Fin 2 := ![0, 1, 1]

theorem heavy_run : IsSortedGreedyCut heavyVal (Equiv.refl (Fin 3)) heavySide := by
  refine ⟨fun a b hab => ?_, fun k b => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [heavyVal]
  · fin_cases k <;> fin_cases b <;>
      simp only [bundleValue, Finset.sum_filter, Fin.sum_univ_three] <;>
        norm_num [heavySide, heavyVal]

/-- Agent `1` prefers bundle `0` (`{0}`, worth `3`) to bundle `1` (`{1, 2}`, worth `2`). -/
theorem heavy_choice (b : Fin 2) :
    bundleValue heavyVal 1 (bundle heavySide b) ≤ bundleValue heavyVal 1 (bundle heavySide 0) := by
  fin_cases b <;>
    simp only [bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
      norm_num [heavySide, heavyVal]

/-- The outcome gives good `0` to agent `1` and goods `1, 2` to agent `0`. -/
theorem heavy_alloc : cutChooseAlloc heavySide 0 = ![1, 0, 0] := by
  funext g
  fin_cases g <;> rfl

theorem heavy_values :
    value heavyVal (cutChooseAlloc heavySide 0) 0 = 2 ∧
      value heavyVal (cutChooseAlloc heavySide 0) 1 = 3 := by
  rw [heavy_alloc]
  constructor <;>
    simp only [value, bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
      norm_num [heavyVal]

theorem heavy_isEFX : IsEFX heavyVal (cutChooseAlloc heavySide 0) :=
  heavy_run.isEFX_cutChooseAlloc (fun i g => by fin_cases g <;> simp [heavyVal]) heavy_choice

/-- Stronger claim that fails: the outcome is not envy-free, since agent `0` values agent `1`'s
bundle at `3` and its own at `2`. -/
theorem heavy_not_isEF : ¬ IsEF heavyVal (cutChooseAlloc heavySide 0) := by
  intro h
  have h01 := h 0 1
  have b0 : bundle (cutChooseAlloc heavySide 0) 0 = {1, 2} := by rw [heavy_alloc]; decide
  have b1 : bundle (cutChooseAlloc heavySide 0) 1 = {0} := by rw [heavy_alloc]; decide
  rw [value, b0, b1] at h01
  norm_num [bundleValue, heavyVal] at h01

/-! ### Ties for the cutter and the chooser -/

/-- Agent `0` values both goods at `1`; agent `1` values both at `2`. -/
def tieVal : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![2, 2]]

/-- The first good meets two empty bundles, so either side is legal. -/
theorem tie_run_left : IsSortedGreedyCut tieVal (Equiv.refl (Fin 2)) ![0, 1] := by
  refine ⟨fun a b hab => ?_, fun k b => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [tieVal]
  · fin_cases k <;> fin_cases b <;>
      simp only [bundleValue, Finset.sum_filter, Fin.sum_univ_two] <;>
        simp [tieVal]

theorem tie_run_right : IsSortedGreedyCut tieVal (Equiv.refl (Fin 2)) ![1, 0] := by
  refine ⟨fun a b hab => ?_, fun k b => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [tieVal]
  · fin_cases k <;> fin_cases b <;>
      simp only [bundleValue, Finset.sum_filter, Fin.sum_univ_two] <;>
        simp [tieVal]

/-- Putting both goods in one bundle is not a legal run: the second good must go to the
empty bundle, which is strictly poorer. -/
theorem tie_not_run : ¬ IsSortedGreedyCut tieVal (Equiv.refl (Fin 2)) ![0, 0] := by
  intro h
  have h1 := h.2 1 1
  simp only [bundleValue, Finset.sum_filter, Fin.sum_univ_two] at h1
  norm_num [tieVal] at h1

/-- Agent `1` is indifferent, so either bundle may be chosen, and both outcomes are EFX. -/
theorem tie_isEFX (c : Fin 2) : IsEFX tieVal (cutChooseAlloc ![0, 1] c) := by
  refine tie_run_left.isEFX_cutChooseAlloc
    (fun i g => by fin_cases i <;> fin_cases g <;> simp [tieVal]) fun b => ?_
  fin_cases b <;> fin_cases c <;>
    simp only [bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_two] <;>
      simp [tieVal]

/-! ### Zero values -/

/-- Agent `0` values goods `0, 1, 2` at `2, 0, 0`; agent `1` values them at `0, 0, 5`. -/
def zeroVal : Fin 2 → Fin 3 → ℝ := ![![2, 0, 0], ![0, 0, 5]]

/-- The run puts good `0` in bundle `0` and both zero-valued goods in bundle `1`. -/
def zeroSide : Fin 3 → Fin 2 := ![0, 1, 1]

theorem zero_run : IsSortedGreedyCut zeroVal (Equiv.refl (Fin 3)) zeroSide := by
  refine ⟨fun a b hab => ?_, fun k b => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [zeroVal]
  · fin_cases k <;> fin_cases b <;>
      simp only [bundleValue, Finset.sum_filter, Fin.sum_univ_three] <;>
        simp [zeroSide, zeroVal]

/-- Agent `1` chooses bundle `1`; the all-goods test also removes the goods agent `0`
values at `0`. -/
theorem zero_isEFX : IsEFX zeroVal (cutChooseAlloc zeroSide 1) := by
  refine zero_run.isEFX_cutChooseAlloc
    (fun i g => by fin_cases i <;> fin_cases g <;> simp [zeroVal]) fun b => ?_
  fin_cases b <;>
    simp only [bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
      simp [zeroSide, zeroVal]

theorem zero_alloc : cutChooseAlloc zeroSide 1 = ![0, 1, 1] := by
  funext g
  fin_cases g <;> rfl

/-! ### No goods -/

/-- With no goods, every side map is a legal run and the outcome is EFX. -/
theorem empty_run (v : Fin 2 → Fin 0 → ℝ) (side : Fin 0 → Fin 2) :
    IsSortedGreedyCut v (Equiv.refl (Fin 0)) side :=
  ⟨fun a => a.elim0, fun k => k.elim0⟩

theorem empty_isEFX (v : Fin 2 → Fin 0 → ℝ) (side : Fin 0 → Fin 2) (c : Fin 2) :
    IsEFX v (cutChooseAlloc side c) :=
  fun _ _ g => g.elim0

/-! ### Without sorting the greedy partition can fail -/

/-- Agent `0` values goods `0, 1, 2` at `1, 1, 3`, so the identity order is not sorted. -/
def unsortedVal : Fin 2 → Fin 3 → ℝ := fun _ => ![1, 1, 3]

/-- Greedy placement along the identity order: good `0` to bundle `0` (a tie), good `1` to
bundle `1`, good `2` to bundle `0` (a tie). -/
def unsortedSide : Fin 3 → Fin 2 := ![0, 1, 0]

/-- Each placement satisfies the greedy rule along the unsorted identity order. -/
theorem unsorted_greedy (k : Fin 3) (b : Fin 2) :
    bundleValue unsortedVal 0 (Finset.univ.filter fun g =>
        unsortedSide g = unsortedSide k ∧ g < k) ≤
      bundleValue unsortedVal 0 (Finset.univ.filter fun g => unsortedSide g = b ∧ g < k) := by
  fin_cases k <;> fin_cases b <;>
    simp only [bundleValue, Finset.sum_filter, Fin.sum_univ_three] <;>
      simp [unsortedSide, unsortedVal]

/-- Stronger claim that fails: dropping the sorting step, the partition is not EFX for agent
`0`. Removing good `0` from bundle `{0, 2}` leaves `3 > 1`. -/
theorem unsorted_not_isEFX : ¬ IsEFX (fun _ : Fin 2 => unsortedVal 0) unsortedSide := by
  intro h
  have h1 := h 1 0 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have b0 : (bundle unsortedSide 0).erase 0 = {2} := by decide
  have b1 : bundle unsortedSide 1 = {1} := by decide
  rw [value, b0, b1] at h1
  norm_num [bundleValue, unsortedVal] at h1

/-- The order is not sorted, so this greedy placement is not a legal run. -/
theorem unsorted_not_run : ¬ IsSortedGreedyCut unsortedVal (Equiv.refl (Fin 3)) unsortedSide :=
  fun h => unsorted_not_isEFX (h.isEFX_cutter fun g => by fin_cases g <;> simp [unsortedVal])

/-! ### General statements -/

example {γ : Type*} [Fintype γ] [DecidableEq γ] (v : Fin 2 → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : γ → Fin 2, IsEFX v A :=
  exists_isEFX_fin_two v hv

example : ∃ A : Fin 3 → Fin 2, IsEFX heavyVal A :=
  exists_isEFX_fin_two heavyVal fun i g => by fin_cases g <;> simp [heavyVal]

end

end MathlibExtTest.GameTheory.FairDivision.TwoAgentEFX
