/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DelayedHIVEducation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Tests for the delayed HIV/AIDS model with education campaigns

Concrete parameter sets for `Domains.Biology.Epidemiology.DelayedHIVEducation`. `P` has
pairwise distinct rates and the endemic equilibrium `(20/23, 15/23, 120/23, 2, 1)` above the
threshold; `Q` has pairwise distinct integer rates, so that each coefficient of the solution
predicate and of the characteristic matrix is pinned.
-/

@[expose] public section

open Filter Set
open Domains.Biology.Epidemiology.DelayedHIVEducation

namespace DomainsTest.Biology.Epidemiology.DelayedHIVEducation

/-- **Test parameters with a rational endemic equilibrium.** `B = 10`, `μ = 1/2`,
`d = 131/23`, `q = 6`, `η = 3`, `γ₀ = 1/4`, `γ₁ = 3/4`, `γ₂ = 5/2`, `β₀ = 4`, `β₁ = 3/2`,
`β₂ = 1/3` and delay `u = 1/5`. -/
noncomputable def P : Params :=
  ⟨10, 1 / 2, 131 / 23, 6, 3, 1 / 4, 3 / 4, 5 / 2, 4, 3 / 2, 1 / 3, 1 / 5⟩

/-- **Test parameters with distinct rates.** `B = 7`, `μ = 2`, `d = 3`, `q = 5`, `η = 11`,
`γ₀ = 13`, `γ₁ = 17`, `γ₂ = 19`, `β₀ = 23`, `β₁ = 29`, `β₂ = 31` and delay `u = 1/2`. -/
noncomputable def Q : Params :=
  ⟨7, 2, 3, 5, 11, 13, 17, 19, 23, 29, 31, 1 / 2⟩

theorem admissible_P : P.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [P]

-- A negative delay, or a zero response rate, is not admissible.
example : ¬ ({ P with u := -1 } : Params).Admissible := fun h => by
  have := h.u_nonneg; change (0 : ℝ) ≤ -1 at this; norm_num at this

example : ¬ ({ P with γ₀ := 0 } : Params).Admissible := fun h => by
  have := h.γ₀_pos; change (0 : ℝ) < 0 at this; norm_num at this

-- Each rate must be positive: setting one of them to `0` breaks admissibility.
example : ¬ ({ P with B := 0 } : Params).Admissible := fun h => by
  have := h.B_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with μ := 0 } : Params).Admissible := fun h => by
  have := h.μ_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with d := 0 } : Params).Admissible := fun h => by
  have := h.d_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with q := 0 } : Params).Admissible := fun h => by
  have := h.q_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with η := 0 } : Params).Admissible := fun h => by
  have := h.η_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with γ₁ := 0 } : Params).Admissible := fun h => by
  have := h.γ₁_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with γ₂ := 0 } : Params).Admissible := fun h => by
  have := h.γ₂_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with β₀ := 0 } : Params).Admissible := fun h => by
  have := h.β₀_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with β₁ := 0 } : Params).Admissible := fun h => by
  have := h.β₁_pos; change (0 : ℝ) < 0 at this; norm_num at this
example : ¬ ({ P with β₂ := 0 } : Params).Admissible := fun h => by
  have := h.β₂_pos; change (0 : ℝ) < 0 at this; norm_num at this

-- A zero delay is admissible.
example : ({ P with u := 0 } : Params).Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [P]

/-! ### Derived rates -/

example : P.γ = 7 / 2 := by norm_num [Params.γ, P]
example : Q.γ = 49 := by norm_num [Params.γ, Q]
example : P.b₀ = 11 := by norm_num [Params.b₀, Params.γ, P]
example : Q.b₀ = 23 + 5 / 11 * 49 := by norm_num [Params.b₀, Params.γ, Q]
example : P.R₀ = 736 / 57 := by norm_num [Params.R₀, P]
example : Q.R₀ = 161 / 10 := by norm_num [Params.R₀, Q]
example : P.D₀ = 57 / 184 := by norm_num [Params.D₀, P]
example : Q.D₀ = 10 / 7 := by norm_num [Params.D₀, Q]

/-! ### Equilibrium formulas and `G` -/

example : P.eqS₀ 1 = 20 / 23 := by norm_num [Params.eqS₀, Params.b₀, Params.γ, P]
example : P.eqS₁ 1 = 15 / 23 := by norm_num [Params.eqS₁, Params.b₀, Params.γ, P]
example : P.eqS₂ 1 = 120 / 23 := by norm_num [Params.eqS₂, Params.b₀, Params.γ, P]
example : P.eqZ 1 = 2 := by norm_num [Params.eqZ, P]
example : P.G 1 = 285 / 46 := by norm_num [Params.G, Params.b₀, Params.γ, P]
example : P.eqS₀ 2 = 4 / 9 := by norm_num [Params.eqS₀, Params.b₀, Params.γ, P]
example : P.eqS₁ 2 = 8 / 21 := by norm_num [Params.eqS₁, Params.b₀, Params.γ, P]
example : P.eqS₂ 2 = 80 / 21 := by norm_num [Params.eqS₂, Params.b₀, Params.γ, P]
example : P.eqZ 2 = 4 := by norm_num [Params.eqZ, P]
example : Q.eqS₀ 1 = 77 / 520 := by norm_num [Params.eqS₀, Params.b₀, Params.γ, Q]
example : Q.eqS₁ 1 = 119 / 3224 := by norm_num [Params.eqS₁, Params.b₀, Params.γ, Q]
example : Q.eqS₂ 1 = 133 / 3432 := by norm_num [Params.eqS₂, Params.b₀, Params.γ, Q]
example : Q.eqZ 1 = 5 / 11 := by norm_num [Params.eqZ, Q]
example : Q.G 1 = 3020213 / 531960 := by norm_num [Params.G, Params.b₀, Params.γ, Q]
example : P.G 2 = 76 / 21 := by norm_num [Params.G, Params.b₀, Params.γ, P]
example : P.G 0 = 80 := by norm_num [Params.G, P]

/-! ### Equilibria -/

-- The endemic equilibrium of `P`: every equation has nonzero terms.
example : P.IsEquilibrium (20 / 23) (15 / 23) (120 / 23) 2 1 := by
  norm_num [Params.IsEquilibrium, Params.γ, P]

-- Swapping the protected classes breaks the equilibrium.
example : ¬ P.IsEquilibrium (20 / 23) (120 / 23) (15 / 23) 2 1 := by
  norm_num [Params.IsEquilibrium, Params.γ, P]

-- A wrong information level breaks the equilibrium.
example : ¬ P.IsEquilibrium (20 / 23) (15 / 23) (120 / 23) 1 1 := by
  norm_num [Params.IsEquilibrium, Params.γ, P]

-- The disease-free equilibrium of `P`, and a nonzero information level off it.
example : P.IsEquilibrium 20 0 0 0 0 := by norm_num [Params.IsEquilibrium, P]
example : ¬ P.IsEquilibrium 20 0 0 1 0 := by norm_num [Params.IsEquilibrium, Params.γ, P]

-- Each of these breaks one equation only: a wrong `s₀` with no infection and no information
-- breaks the `S₀` equation, and information `z = 1` without infection breaks the `Z` equation.
example : ¬ P.IsEquilibrium 19 0 0 0 0 := by norm_num [Params.IsEquilibrium, P]
example : ¬ P.IsEquilibrium (5 / 2) (15 / 4) (25 / 2) 1 0 := by
  norm_num [Params.IsEquilibrium, Params.γ, P]

-- `G(1) = μ + d` for `P`, so `I* = 1` is its unique positive root.
example : ∃! i, 0 < i ∧ P.G i = P.μ + P.d := Params.existsUnique_G_eq admissible_P (by
  norm_num [Params.D₀, P])

example : P.G 1 = P.μ + P.d := by norm_num [Params.G, Params.b₀, Params.γ, P]

/-! ### Solutions -/

-- The constant endemic equilibrium of `P` is a solution.
example : P.IsSolution (fun _ => 20 / 23) (fun _ => 15 / 23) (fun _ => 120 / 23) (fun _ => 2)
    (fun _ => 1) := by
  refine ⟨continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_,
    fun t _ => ?_⟩ <;>
  · convert hasDerivWithinAt_const t (Ici t) _ using 1
    norm_num [Params.γ, P]

-- A delayed infection: `S₀ = 20`, `S₁ = S₂ = Z = 0`, and `I` vanishing on `[0, ∞)` with history
-- `I(s) = -s` for `s < 0`. Then `I(-u) = 1/5`, so `S₀` would have to decrease at `t = 0`.
example : ¬ P.IsSolution (fun _ => 20) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun t => max (-t) 0) := by
  intro h
  have h1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.hasDerivWithinAt_S₀ 0 le_rfl)
    (hasDerivWithinAt_const _ _ (20 : ℝ))
  norm_num [Params.γ, P] at h1

-- Each right derivative has the coefficients of `Q` at `t = 1`, with `I` read at `1 - 1/2`.
example {S₀ S₁ S₂ Z I : ℝ → ℝ} (h : Q.IsSolution S₀ S₁ S₂ Z I) :
    HasDerivWithinAt S₀ (7 - (13 + 17 + 19) * S₀ 1 * Z 1 - 23 * S₀ 1 * I (1 - 1 / 2) - 2 * S₀ 1)
      (Ici 1) 1 :=
  h.hasDerivWithinAt_S₀ 1 (by norm_num)

example {S₀ S₁ S₂ Z I : ℝ → ℝ} (h : Q.IsSolution S₀ S₁ S₂ Z I) :
    HasDerivWithinAt S₁ (17 * S₀ 1 * Z 1 - 29 * S₁ 1 * I (1 - 1 / 2) - 2 * S₁ 1) (Ici 1) 1 :=
  h.hasDerivWithinAt_S₁ 1 (by norm_num)

example {S₀ S₁ S₂ Z I : ℝ → ℝ} (h : Q.IsSolution S₀ S₁ S₂ Z I) :
    HasDerivWithinAt S₂ (19 * S₀ 1 * Z 1 - 31 * S₂ 1 * I (1 - 1 / 2) - 2 * S₂ 1) (Ici 1) 1 :=
  h.hasDerivWithinAt_S₂ 1 (by norm_num)

example {S₀ S₁ S₂ Z I : ℝ → ℝ} (h : Q.IsSolution S₀ S₁ S₂ Z I) :
    HasDerivWithinAt Z (5 * I 1 - 11 * Z 1) (Ici 1) 1 :=
  h.hasDerivWithinAt_Z 1 (by norm_num)

example {S₀ S₁ S₂ Z I : ℝ → ℝ} (h : Q.IsSolution S₀ S₁ S₂ Z I) :
    HasDerivWithinAt I (23 * S₀ 1 * I (1 - 1 / 2) + 29 * S₁ 1 * I (1 - 1 / 2) +
      31 * S₂ 1 * I (1 - 1 / 2) - 2 * I 1 - 3 * I 1) (Ici 1) 1 :=
  h.hasDerivWithinAt_I 1 (by norm_num)

/-! ### The phase set -/

example : P.InPhaseSet 3 1 1 1 (fun _ => 1 / 2) := by
  norm_num [Params.InPhaseSet, P]

-- The history matters only on `[-u, 0] = [-1/5, 0]`.
example : P.InPhaseSet 3 1 1 1 (fun s => if s < -1 / 5 then -1 else 1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun θ hθ => ?_, ?_, ?_⟩
  · have : ¬ θ < -1 / 5 := by simp only [P] at hθ; linarith [hθ.1]
    simp [this]
  · norm_num [P]
  · norm_num [P]

-- For `Q` the bounds are `B / μ = 7/2` and `q B / (μ η) = 35/22`.
example : Q.InPhaseSet 1 1 1 (1 / 2) (fun _ => 1 / 2) := by
  norm_num [Params.InPhaseSet, Q]
example : ¬ Q.InPhaseSet 1 1 1 (1 / 2) (fun _ => 1) := by
  norm_num [Params.InPhaseSet, Q]
example : Q.InPhaseSet 0 0 0 (3 / 2) (fun _ => 0) := by
  norm_num [Params.InPhaseSet, Q]
example : ¬ Q.InPhaseSet 0 0 0 2 (fun _ => 0) := by
  norm_num [Params.InPhaseSet, Q]

-- Too large a population, too much information, or a negative history are excluded.
example : ¬ P.InPhaseSet 3 1 1 1 (fun _ => 16) := by norm_num [Params.InPhaseSet, P]
example : ¬ P.InPhaseSet 3 1 1 41 (fun _ => 0) := by norm_num [Params.InPhaseSet, P]
example : ¬ P.InPhaseSet 3 1 1 1 (fun s => if s = -1 / 10 then -1 else 0) := by
  intro h
  have := h.2.2.2.2.1 (-1 / 10) ⟨by norm_num [P], by norm_num⟩
  norm_num at this

-- Each compartment must be nonnegative: one negative value with every bound met is excluded.
example : ¬ P.InPhaseSet (-1) 1 1 1 (fun _ => 1 / 2) := by norm_num [Params.InPhaseSet, P]
example : ¬ P.InPhaseSet 3 (-1) 1 1 (fun _ => 1 / 2) := by norm_num [Params.InPhaseSet, P]
example : ¬ P.InPhaseSet 3 1 (-1) 1 (fun _ => 1 / 2) := by norm_num [Params.InPhaseSet, P]
example : ¬ P.InPhaseSet 3 1 1 (-1) (fun _ => 1 / 2) := by norm_num [Params.InPhaseSet, P]

-- The population bound reads the history at `0`, and the window contains its endpoint `-u`.
example : ¬ P.InPhaseSet 3 1 1 1 (fun s => if s = 0 then 16 else 0) := by
  intro h
  have := h.2.2.2.2.2.1
  norm_num [P] at this
example : ¬ P.InPhaseSet 3 1 1 1 (fun s => if s = -1 / 5 then -1 else 0) := by
  intro h
  have := h.2.2.2.2.1 (-1 / 5) ⟨by norm_num [P], by norm_num⟩
  norm_num at this

/-! ### Characteristic matrix and linear stability -/

-- Entries of the characteristic matrix of `Q` at the state `(1, 2, 3, 4, 5)` and `ζ = 0`.
example : Q.charMatrix 1 2 3 4 5 0 0 0 = -(2 + 23 * 5 + 49 * 4) := by
  norm_num [Params.charMatrix, Params.γ, Q]
example : Q.charMatrix 1 2 3 4 5 0 0 4 = -23 := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 1 0 = 17 * 4 := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 2 3 = 19 := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 1 4 = -(29 * 2) := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 3 4 = 5 := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 4 2 = 31 * 5 := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 4 4 = 23 * 1 + 29 * 2 + 31 * 3 - (2 + 3) := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 0 3 = -49 := by norm_num [Params.charMatrix, Params.γ, Q]
example : Q.charMatrix 1 2 3 4 5 0 1 1 = -(2 + 29 * 5) := by norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 1 3 = 17 := by norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 2 0 = 19 * 4 := by norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 2 2 = -(2 + 31 * 5) := by norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 3 3 = -11 := by norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 4 0 = 23 * 5 := by norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 4 1 = 29 * 5 := by norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 0 0 1 = 0 := by
  norm_num [Params.charMatrix, Q]

-- The delayed entries carry `e^{-ζ u}`: at `ζ = 2` and `u = 1/2` the factor is `e^{-1}`.
example : Q.charMatrix 1 2 3 4 5 2 0 4 = -23 * Complex.exp (-1) := by
  norm_num [Params.charMatrix, Q]

-- The other delayed entries carry `e^{-ζ u}` too, on every term of the `I` diagonal entry.
example : Q.charMatrix 1 2 3 4 5 2 1 4 = -(29 * 2) * Complex.exp (-1) := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 2 2 4 = -(31 * 3) * Complex.exp (-1) := by
  norm_num [Params.charMatrix, Q]
example : Q.charMatrix 1 2 3 4 5 2 4 4 =
    (23 * 1 + 29 * 2 + 31 * 3) * Complex.exp (-1) - (2 + 3) := by
  norm_num [Params.charMatrix, Q]

-- At `β₀ = 𝒟₀` the disease-free equilibrium has the root `ζ = 0`, so it is not linearly stable.
example : ¬ ({ P with β₀ := 57 / 184 } : Params).IsLinearlyStable 20 0 0 0 0 := by
  intro h
  have := h 0 (by
    rw [show (20 : ℝ) = ({ P with β₀ := 57 / 184 } : Params).B / ({ P with β₀ := 57 / 184 } :
      Params).μ by norm_num [P], Params.charFun_diseaseFree]
    norm_num [P])
  simp at this

-- Below the threshold the disease-free equilibrium of `P` with `β₀ = 1/4` is linearly stable.
example : ({ P with β₀ := 1 / 4 } : Params).IsLinearlyStable 20 0 0 0 0 := by
  have hp : ({ P with β₀ := 1 / 4 } : Params).Admissible := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [P]
  have := (Params.isLinearlyStable_diseaseFree_iff hp).2 (by norm_num [Params.D₀, P])
  have h20 : ({ P with β₀ := 1 / 4 } : Params).B / ({ P with β₀ := 1 / 4 } : Params).μ = 20 := by
    norm_num [P]
  rwa [h20] at this

-- Above the threshold (`β₀ = 4 > 57/184`) it is not.
example : ¬ P.IsLinearlyStable 20 0 0 0 0 := by
  have := (Params.isLinearlyStable_diseaseFree_iff admissible_P).not.2
    (by norm_num [Params.D₀, P])
  have h20 : P.B / P.μ = 20 := by norm_num [P]
  rwa [h20] at this

-- The characteristic function at the disease-free equilibrium of `P` at `ζ = 0`.
example : P.charFun 20 0 0 0 0 0 = -10185 / 368 := by
  rw [show (20 : ℝ) = P.B / P.μ by norm_num [P], Params.charFun_diseaseFree]
  norm_num [P]

-- The same value computed from the determinant of `ζ 𝟙 - 𝓜_u(ζ)` directly.
example : P.charFun 20 0 0 0 0 0 = -10185 / 368 := by
  simp [Params.charFun, Params.charMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, P,
    Params.γ]
  norm_num

-- At the endemic equilibrium of `P` and `ζ = 0` the lower-left entries enter the determinant.
example : P.charFun (20 / 23) (15 / 23) (120 / 23) 2 1 0 = 98145 / 368 := by
  simp [Params.charFun, Params.charMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, P,
    Params.γ]
  norm_num [Fin.succAbove, Fin.lt_def]

end DomainsTest.Biology.Epidemiology.DelayedHIVEducation
