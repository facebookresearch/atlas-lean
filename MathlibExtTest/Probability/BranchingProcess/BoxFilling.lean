/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.BoxFilling
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BoxFilling
open scoped ENNReal

namespace MathlibExtTest.Probability.BoxFilling

/-- The stochastic hypotheses are realizable, even for two different deterministic mechanisms. -/
example : ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ m : Ω → ℕ → ℕ → ℕ,
    IsProbabilityMeasure P ∧ iIndepFun (fun a : ℕ × ℕ => fun ω => m ω a.1 a.2) P ∧
    ∀ n i, HasLaw (fun ω => m ω n i) (PMF.pure (if n = 0 then 0 else 2)).toMeasure P :=
  exists_independent_groups (fun n => PMF.pure (if n = 0 then 0 else 2))

/-- The second group starts after the first, even though the second group itself is empty. -/
example : boxStart (fun i => if i = 1 then 0 else 2) 1 = 2 := by decide

example : boxStart (fun i => if i = 1 then 0 else 2) 2 = 2 := by decide

/-- At the second step, a group joining two boxes can include an empty one. -/
private def mergeExample (n i : ℕ) : ℕ :=
  if n = 0 ∧ i = 1 then 0 else 2

example : boxSize mergeExample 2 0 = 2 := by decide

/-- An empty terminal box may have children: its two parents are both empty. -/
private def emptyExample (n _i : ℕ) : ℕ := if n = 0 then 0 else 2

example : ancestralRows emptyExample 2 0 1 = [[2], [0, 0]] := by decide
example : boxSize emptyExample 2 0 = 0 := by decide
example : generationSize 1 (ancestralRows emptyExample 2 0 1) 1 = 2 := by decide
example : generationSize 1 (ancestralRows emptyExample 2 0 1) 2 = 0 := by decide

/-- Starting the ancestry of box 1 skips precisely the boxes assigned to box 0. -/
example : ancestralRows mergeExample 2 1 1 = [[2], [2, 2]] := by decide

/-- The deterministic branching law keeps ordered reproduction rows, including sterile parents. -/
example : forestLaw (fun n => if n = 0 then PMF.pure 0 else PMF.pure 2) 2 1 =
    PMF.pure [[2], [0, 0]] := by
  simp [forestLaw, offspringRowLaw, PMF.pure_bind, PMF.pure_map]

example (p : ℕ → PMF ℕ) : IsProbabilityMeasure (sizeLaw p 2) := inferInstance

private noncomputable def fairBit : PMF Bool :=
  PMF.ofFintype (fun _ => (1 / 2 : ℝ≥0∞)) (by rw [Fintype.sum_bool, ENNReal.add_halves])

private def degree (d : ℕ) (b : Bool) : ℕ := if b then d else 0

private noncomputable def fairDegrees (d : ℕ) : PMF ℕ := fairBit.map (degree d)

/-- The first mechanism has PGF `(1 + z) / 2`, and the second has PGF `z ^ 2`.
Applying them in the correct order gives `1/4` at zero, not the reversed order's `1/2`. -/
example : composedPgf (fun n => if n = 0 then fairDegrees 1 else PMF.pure 2) 0 2 0 = 1 / 4 := by
  have h : MathlibExt.Probability.pgf id (fairDegrees 1).toMeasure 0 = 1 / 2 := by
    rw [MathlibExt.Probability.pgf_zero _ _ measurable_id]
    change ((fairDegrees 1).toMeasure {0}).toReal = 1 / 2
    rw [fairDegrees, PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) (measurableSet_singleton _),
      PMF.toMeasure_apply_fintype]
    norm_num [Fintype.sum_bool, fairBit, PMF.ofFintype_apply, Set.indicator, degree]
  simp only [composedPgf, Nat.zero_add, Nat.one_ne_zero, ite_false, ite_true, id_eq,
    Function.comp_apply, h, PMF.toMeasure_pure]
  norm_num [MathlibExt.Probability.pgf]

local instance : MeasurableSpace (List (List ℕ)) := ⊤

private noncomputable def twoStepLaw : PMF (List (List ℕ)) :=
  forestLaw (fun n => if n = 0 then fairDegrees 2 else PMF.pure 2) 2 1

private def twoStepRows (i j : Bool) : List (List ℕ) := [[2], [degree 2 i, degree 2 j]]

private theorem twoStepLaw_eq : twoStepLaw =
    fairBit.bind (fun i => fairBit.map (twoStepRows i)) := by
  simp [twoStepLaw, forestLaw, offspringRowLaw, fairDegrees, PMF.pure_bind,
    PMF.pure_map, PMF.map_bind, PMF.bind_map, Function.comp_def]
  rfl

private theorem twoStepLaw_measure (s : Set (List (List ℕ))) [DecidablePred (· ∈ s)] :
    twoStepLaw.toMeasure s = ∑ i : Bool, ∑ j : Bool,
      if twoStepRows i j ∈ s then (1 / 4 : ℝ≥0∞) else 0 := by
  rw [twoStepLaw_eq, PMF.toMeasure_bind_apply fairBit
    (fun i => fairBit.map (twoStepRows i)) s (by trivial), tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) (by trivial),
    PMF.toMeasure_apply_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hmul : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    calc
      (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = (2 * 2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv (by simp) (by simp)]
      _ = 4⁻¹ := by norm_num
  by_cases hj : twoStepRows i j ∈ s <;>
    simp [fairBit, PMF.ofFintype_apply, Set.indicator, hj, hmul]

/-- Two independent fair child degrees give each of the ordered trees of terminal size two
unconditional mass `1/4` and conditional mass `1/2`. -/
example :
    let P := twoStepLaw.toMeasure
    let s := {rows | generationSize 1 rows 2 = 2}
    P {[[2], [0, 2]]} = 1 / 4 ∧ P {[[2], [2, 0]]} = 1 / 4 ∧
      cond P s {[[2], [0, 2]]} = 1 / 2 ∧ cond P s {[[2], [2, 0]]} = 1 / 2 := by
  dsimp
  rw [cond_apply (by trivial), cond_apply (by trivial)]
  simp only [twoStepLaw_measure, Fintype.sum_bool]
  simp [twoStepRows, degree, generationSize]
  change ((4 : ℝ≥0∞)⁻¹ + 4⁻¹)⁻¹ * 4⁻¹ = 2⁻¹
  rw [← ENNReal.div_eq_inv_mul]
  have h : (4 : ℝ≥0∞)⁻¹ / (4⁻¹ + 4⁻¹) = 1 / 2 :=
    (ENNReal.div_eq_div_iff (by simp : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      (by simp) (by simp)).2 (by simp [two_mul])
  simpa only [one_div] using h

/-- The stated terminal-size identity also holds for an empty block at a nonzero offset. -/
example (m : ℕ → ℕ → ℕ) : generationSize 0 (ancestralRows m 3 7 0) 3 = 0 := by
  rw [generationSize_ancestralRows]
  simp

/-- A constant mechanism specializes to the existing Galton–Watson generation law. -/
example (q : PMF ℕ) (n : ℕ) :
    sizeLaw (fun _ => q) n = MathlibExt.Probability.GaltonWatson.law q.toMeasure n :=
  sizeLaw_const q n

end MathlibExtTest.Probability.BoxFilling
