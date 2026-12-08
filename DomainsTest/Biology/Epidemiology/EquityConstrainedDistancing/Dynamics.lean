/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Dynamics

/-!
# Tests for the two-type social distancing epidemic

On the model with `r = 1`, `I₀ = 1/2`, `α = 1`, `[u_m, u_M] = [0, 1]`, `T = 1`, unit masses,
`G = (1, 2)` and no interaction benefits:

* the bounds of the reduced system: `c = 1/2`, `kBound j = 1`, `growth = 3` and
  `sBound = zBound = e³`; the reduced field, `κ` of a point mass and the reduced initial point;
* everyone staying home (`u = 0`) is an action distribution with free infected density `0`,
  infection pressure `0` and reduced initial point `0`, and the system has a solution, the
  chosen `solution`;
* everyone going out (`u = 1`) has a positive infection pressure.
-/

open MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Dynamics

open Domains.Biology.Epidemiology.EquityConstrainedDistancing Model

-- The model `r = 1`, `I₀ = 1/2`, `α = 1`, `[0, 1]`, `T = 1`, `n = 1`, `G = (1, 2)`, `s = 0`.
private noncomputable def M₀ : Model where
  r := 1
  I₀ := 1 / 2
  α := fun _ => 1
  um := 0
  uM := 1
  T := 1
  n := fun _ => 1
  G := ![1, 2]
  s := fun _ _ => 0
  r_pos := one_pos
  I₀_pos := by norm_num
  I₀_lt_one := by norm_num
  um_nonneg := le_rfl
  um_le_uM := zero_le_one
  T_nonneg := zero_le_one
  n_pos := fun _ => one_pos
  G_pos := by simp
  G_lt := by norm_num
  s_nonneg := fun _ _ => le_rfl

/-- The reduced system's growth constant `c = r (1 - I₀)`. -/
example : M₀.c = 1 / 2 := by norm_num [Model.c, M₀]

/-- The a priori bounds of the reduced system. -/
example : M₀.kBound 0 = 1 ∧ M₀.growth = 3 ∧ M₀.sBound = Real.exp 3 ∧
    M₀.zBound = Real.exp 3 := by
  norm_num [Model.kBound, Model.growth, Model.sBound, Model.zBound, Model.c, M₀]

/-- The first coordinate of the reduced field is `w 0 + w 1`. -/
example : M₀.reducedField (fun _ _ => 1) ![1, 2, 3] 0 = 5 := by
  rw [reducedField_zero]
  norm_num

/-- `κ` of the point mass at `1` is `e^{-r x}`. -/
example (x : ℝ) : M₀.kappa (Measure.dirac 1) x = Real.exp (-x) := by
  simp [Model.kappa, expMoment, M₀]

-- Everyone staying home.
private noncomputable def home : Fin 2 → Measure ℝ := fun _ => Measure.dirac 0

-- Everyone going out.
private noncomputable def out : Fin 2 → Measure ℝ := fun _ => Measure.dirac 1

-- Staying home is an action distribution.
private theorem isActionDistribution_home : M₀.IsActionDistribution home := fun j => by
  refine ⟨by simp [home, M₀], ?_⟩
  rw [home, Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by simp [M₀]) _

-- Going out is an action distribution.
private theorem isActionDistribution_out : M₀.IsActionDistribution out := fun j => by
  refine ⟨by simp [out, M₀], ?_⟩
  rw [out, Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by simp [M₀]) _

/-- At home, nobody is infected in public places. -/
example (I : Fin 2 → ℝ → ℝ → ℝ) (t : ℝ) : freeInfected home I t = 0 := by
  simp [freeInfected, home]

/-- At home, the infection pressure vanishes. -/
example : M₀.infectionPressure home = 0 := by
  simp [infectionPressure, freeInfected, home]

/-- At home, the reduced initial point is `0`. -/
example : M₀.reducedInit home = 0 := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ k => simp [home]

/-- The epidemic at home has a solution, and `solution` is one. -/
example : (∃ S I, M₀.IsSolution home S I) ∧
    M₀.IsSolution home (M₀.solution home).1 (M₀.solution home).2 :=
  ⟨(M₀.existsUnique_solution isActionDistribution_home).1,
    M₀.isSolution_solution isActionDistribution_home⟩

/-- Going out gives a positive infection pressure. -/
example : 0 < M₀.infectionPressure out :=
  M₀.infectionPressure_pos isActionDistribution_out (by norm_num [M₀]) (by simp [out])

end DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Dynamics
