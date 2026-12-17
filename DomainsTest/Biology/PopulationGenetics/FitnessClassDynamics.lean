/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FitnessClassDynamics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for fitness-class dynamics with mutation

Concrete values of `malthusianFitness`, `birthsIn`, `birthsOut`, `field`, `frequency`,
`fitnessClassMatrix` and `mutationalTerm` for the two-class model in which every birth produces a
class-`1` offspring; the source's Theorem 2 checked by exact arithmetic there at `P = (1, 1)`
(`m̄' = 1/4 - 1/2 = -1/4`, the derivative of `1 / (2 + t)` at `0`); and a two-class model with
selection and symmetric mutation, `b = (2, 1)`, `d = (0, 0)`, `f i j = 1/2`, whose matrix is
`W = !![1, 1/2; 1, 1/2]` with Perron root `3/2` and Perron vector `(1, 1)`. It satisfies every
hypothesis of the long-term clause, as a witness that they are satisfiable, and its solution
`P(t) = (2/3 e^{3t/2} + 1/3, 2/3 e^{3t/2} - 2/3)` from `(1, 0)` has mean fitness tending to `3/2`.
-/

open Filter Topology
open scoped Matrix
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance)
open MetaMathlibExt.Matrix (IsSupportIrreducible)

namespace DomainsTest.Biology.PopulationGenetics.FitnessClassDynamics

open Domains.Biology.PopulationGenetics.FitnessClassDynamics

/-! ### Every birth produces a class-`1` offspring -/

-- `b = (1, 0)`, `d = (0, 0)`, `f 1 0 = f 1 1 = 1`, at `P = (1, 1)`.
example : malthusianFitness ![1, 0] ![0, 0] = ![(1 : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [malthusianFitness]

example : birthsIn ![1, 0] ![![0, 0], ![1, 1]] ![1, 1] = ![(0 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [birthsIn, Fin.sum_univ_two]

example : birthsOut ![1, 0] ![1, 1] = ![(1 : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [birthsOut]

example : field ![1, 0] ![0, 0] ![![0, 0], ![1, 1]] ![1, 1] = ![(0 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [field, birthsIn, Fin.sum_univ_two]

example : frequency ![(1 : ℝ), 3] = ![1 / 4, 3 / 4] := by
  ext i
  fin_cases i <;> norm_num [frequency, Fin.sum_univ_two]

example : fitnessClassMatrix ![1, 0] ![0, 0] ![![0, 0], ![1, 1]] = !![(0 : ℝ), 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fitnessClassMatrix]

-- Without mutation the equation is `P_i' = m_i P_i`: here `(1 * 1, 0 * 1)`.
example : field ![1, 0] ![0, 0] (fun i j => if i = j then 1 else 0) ![1, 1] = ![(1 : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [field, birthsIn]

theorem meanFitness_example :
    meanFitness (frequency ![1, 1]) (malthusianFitness ![1, 0] ![0, 0]) = (1 / 2 : ℝ) := by
  rw [meanFitness_frequency]
  norm_num [Fin.sum_univ_two, malthusianFitness]

theorem fitnessVariance_example :
    fitnessVariance (frequency ![1, 1]) (malthusianFitness ![1, 0] ![0, 0]) = (1 / 4 : ℝ) := by
  rw [fitnessVariance_frequency _ _ (by norm_num [Fin.sum_univ_two]), meanFitness_example]
  norm_num [Fin.sum_univ_two, malthusianFitness]

theorem mutationalTerm_example :
    mutationalTerm ![1, 0] ![0, 0] ![![0, 0], ![1, 1]] ![1, 1] = (-1 / 2 : ℝ) := by
  rw [mutationalTerm, meanFitness_example]
  norm_num [Fin.sum_univ_two, birthsIn, birthsOut, malthusianFitness]

-- Theorem 2 at `P = (1, 1)`: `Var(m) + mutational term = 1/4 - 1/2 = -1/4`, the derivative of the
-- mean fitness `1 / (2 + t)` of the solution `(1, 1 + t)` at `t = 0`.
example : fitnessVariance (frequency ![1, 1]) (malthusianFitness ![1, 0] ![0, 0]) +
    mutationalTerm ![1, 0] ![0, 0] ![![0, 0], ![1, 1]] ![1, 1] = (-1 / 4 : ℝ) := by
  rw [fitnessVariance_example, mutationalTerm_example]
  norm_num

-- The flux into class `1` and out of the fitter class `0` makes the mutational term negative.
example : mutationalTerm ![1, 0] ![0, 0] ![![0, 0], ![1, 1]] ![1, 1] < (0 : ℝ) := by
  rw [mutationalTerm_example]
  norm_num

/-! ### Selection and symmetric mutation -/

theorem matrix_example :
    fitnessClassMatrix ![2, 1] ![0, 0] (fun _ _ => 1 / 2) = !![(1 : ℝ), 1 / 2; 1, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fitnessClassMatrix]

theorem isSupportIrreducible_example :
    IsSupportIrreducible (fitnessClassMatrix ![2, 1] ![0, 0] (fun _ _ => (1 / 2 : ℝ))) := by
  rw [matrix_example]
  intro i j
  by_cases h : i = j
  · subst h
    exact .refl
  · refine Relation.ReflTransGen.single ⟨h, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all

-- The long-term clause of the main theorem applies to this model.
example : ∃ (lam : ℝ) (v : Fin 2 → ℝ), (∀ i, 0 < v i) ∧
    fitnessClassMatrix ![2, 1] ![0, 0] (fun _ _ => (1 / 2 : ℝ)) *ᵥ v = lam • v ∧
    (fitnessClassMatrix ![2, 1] ![0, 0] (fun _ _ => (1 / 2 : ℝ))).charpoly.rootMultiplicity lam =
      1 := by
  obtain ⟨lam, v, hv, hWv, hsimple, -⟩ :=
    ((fundamental_theorem_with_mutations ![2, 1] ![0, 0] (fun _ _ => (1 / 2 : ℝ))).2.2.2.2.2.2.2.2
      (fun j => by fin_cases j <;> norm_num) (fun _ _ => by norm_num)
      (fun j => by norm_num [Fin.sum_univ_two])).2.2 isSupportIrreducible_example
  exact ⟨lam, v, hv, hWv, hsimple⟩

-- The Perron root is `3/2`, with Perron vector `(1, 1)`.
theorem perron_example :
    fitnessClassMatrix ![2, 1] ![0, 0] (fun _ _ => (1 / 2 : ℝ)) *ᵥ ![1, 1] =
      (3 / 2 : ℝ) • ![1, 1] := by
  rw [matrix_example]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The solution from `(1, 0)`: `P(t) = (2/3 e^{3t/2} + 1/3, 2/3 e^{3t/2} - 2/3)`.
theorem hasDerivAt_solution (t : ℝ) :
    HasDerivAt (fun s => ![2 / 3 * Real.exp (3 / 2 * s) + 1 / 3,
        2 / 3 * Real.exp (3 / 2 * s) - 2 / 3])
      (field ![2, 1] ![0, 0] (fun _ _ => (1 / 2 : ℝ))
        ![2 / 3 * Real.exp (3 / 2 * t) + 1 / 3, 2 / 3 * Real.exp (3 / 2 * t) - 2 / 3]) t := by
  have he : HasDerivAt (fun s => Real.exp (3 / 2 * s)) (Real.exp (3 / 2 * t) * (3 / 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).exp
  have hfield : field ![2, 1] ![0, 0] (fun _ _ => (1 / 2 : ℝ))
      ![2 / 3 * Real.exp (3 / 2 * t) + 1 / 3, 2 / 3 * Real.exp (3 / 2 * t) - 2 / 3] =
      ![2 / 3 * (Real.exp (3 / 2 * t) * (3 / 2)), 2 / 3 * (Real.exp (3 / 2 * t) * (3 / 2))] := by
    ext i
    fin_cases i
    · rw [field, birthsIn]
      simp [Fin.sum_univ_two]
      ring
    · rw [field, birthsIn]
      simp [Fin.sum_univ_two]
      ring
  rw [hfield, hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using (he.const_mul (2 / 3 : ℝ)).add_const (1 / 3 : ℝ)
  · simpa using (he.const_mul (2 / 3 : ℝ)).sub_const (2 / 3 : ℝ)

-- Its mean fitness tends to the Perron root `3/2`.
example : Tendsto (fun t => meanFitness
    (frequency ![2 / 3 * Real.exp (3 / 2 * t) + 1 / 3, 2 / 3 * Real.exp (3 / 2 * t) - 2 / 3])
    (malthusianFitness ![2, 1] ![0, 0])) atTop (𝓝 (3 / 2)) := by
  have h := tendsto_of_isSupportIrreducible (b := ![2, 1]) (d := ![0, 0])
    (f := fun _ _ => (1 / 2 : ℝ)) (fun j => by fin_cases j <;> norm_num) (fun _ _ => by norm_num)
    (fun j => by norm_num [Fin.sum_univ_two]) isSupportIrreducible_example
    (v := ![1, 1]) (fun i => by fin_cases i <;> norm_num) perron_example
    (P := fun s => ![2 / 3 * Real.exp (3 / 2 * s) + 1 / 3, 2 / 3 * Real.exp (3 / 2 * s) - 2 / 3])
    (fun t _ => hasDerivAt_solution t) (fun i => by fin_cases i <;> norm_num)
    (fun h0 => by
      have := congrFun h0 0
      norm_num at this)
  exact h.2.1

end DomainsTest.Biology.PopulationGenetics.FitnessClassDynamics
