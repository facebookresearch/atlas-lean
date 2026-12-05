/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Topology Set MathlibExt.Probability.MultitypeGaltonWatson
open scoped ENNReal

namespace MathlibExtTest.Probability.BranchingProcess.MultitypeGaltonWatson

/-- The process starts from one individual of its type. -/
example (ν : Fin 2 → Measure (Fin 2 → ℕ)) (i : Fin 2) :
    law ν i 0 = Measure.dirac (Pi.single i 1) := rfl

/-! ### Sterile individuals -/

/-- Every individual dies without offspring. -/
noncomputable def sterile : Fin 2 → Measure (Fin 2 → ℕ) := fun _ => Measure.dirac 0

instance (j : Fin 2) : IsProbabilityMeasure (sterile j) := Measure.dirac.isProbabilityMeasure

/-- The offspring generating function of sterile individuals is constant `1`. -/
example (s : Fin 2 → ℝ) (j : Fin 2) : genFun sterile s j = 1 := by
  simp [genFun, sterile]

/-- The process has died out by generation `1`. -/
example (i : Fin 2) : (law sterile i 1).real {0} = 1 := by
  rw [law_real_zero]
  simp [genFun, sterile]

/-- Its extinction probabilities are `1`: the only fixed point of `f ≡ 1`. -/
example (i : Fin 2) : extinctionProb sterile i = 1 := by
  have h := congrFun (genFun_extinctionProb sterile) i
  simp only [genFun, sterile, integral_dirac, Pi.zero_apply, pow_zero, Finset.prod_const_one] at h
  exact h.symm

/-! ### Deterministic fission -/

/-- Every individual of type `i` has exactly two children of its own type. -/
noncomputable def fission : Fin 2 → Measure (Fin 2 → ℕ) := fun i => Measure.dirac (Pi.single i 2)

instance (j : Fin 2) : IsProbabilityMeasure (fission j) := Measure.dirac.isProbabilityMeasure

/-- The mean offspring matrix is `2` on the diagonal and `0` off it. -/
example (i j : Fin 2) : meanMatrix fission i j = if i = j then 2 else 0 := by
  rw [meanMatrix, fission, lintegral_dirac, Pi.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The mean size of generation `1` is the mean offspring number. -/
example (i : Fin 2) : ∫⁻ x, (x i : ℝ≥0∞) ∂(law fission i 1) = 2 := by
  rw [lintegral_law, pow_one, meanMatrix, fission, lintegral_dirac, Pi.single_eq_same]
  simp

/-- The comparison principle: the point `s = 1` satisfies `f s ≤ s`, so `q ≤ 1`. -/
example (i : Fin 2) : extinctionProb fission i ≤ 1 :=
  extinctionProb_le_of_genFun_le fission ⟨zero_le_one, le_rfl⟩
    (fun j => (genFun_mem_Icc fission ⟨zero_le_one, le_rfl⟩).2 j) i

/-- Fission never dies out: `f s = s²` coordinatewise, and the least fixed point is `0`. -/
example (i : Fin 2) : extinctionProb fission i = 0 := by
  have h : genFun fission 0 ≤ 0 := fun j => by
    fin_cases j <;> simp [genFun, fission]
  exact le_antisymm (extinctionProb_le_of_genFun_le fission ⟨le_rfl, zero_le_one⟩ h i)
    ((extinctionProb_mem_Icc fission).1 i)

end MathlibExtTest.Probability.BranchingProcess.MultitypeGaltonWatson
