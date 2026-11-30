/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.BoxFilling

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BoxFilling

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

/-- Noncommuting deterministic PGFs detect the direction of the composition. -/
example (z : ℝ) : composedPgf (fun n => if n = 0 then PMF.pure 0 else PMF.pure 2) 0 2 z = 1 := by
  simp [composedPgf, MathlibExt.Probability.pgf, PMF.toMeasure_pure]

/-- The stated terminal-size identity also holds for an empty block at a nonzero offset. -/
example (m : ℕ → ℕ → ℕ) : generationSize 0 (ancestralRows m 3 7 0) 3 = 0 := by
  rw [generationSize_ancestralRows]
  simp

/-- A constant mechanism specializes to the existing Galton–Watson generation law. -/
example (q : PMF ℕ) (n : ℕ) :
    sizeLaw (fun _ => q) n = MathlibExt.Probability.GaltonWatson.law q.toMeasure n :=
  sizeLaw_const q n

end MathlibExtTest.Probability.BoxFilling
