/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DensityGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for density games

* The two-strategy coordination game `A = [[3, 1], [2, 4]]` with growth rates `r = (1, 2)`:
  its non-trivial equilibria are exactly `(3, 0)`, `(0, 4)` and `(15/8, 5/8)`; the interior one
  has total abundance `5/2`, both carrying capacities equal to `5/2`, and frequencies
  `(3/4, 1/4)`, a rest point of the replicator equation, from which the theorem recovers it; it
  is also an equilibrium for the growth rates `(5, 1/2)`. Both monomorphic equilibria satisfy
  the stability condition (`3 > 2` and `4 > 1`) and are Lyapunov stable; the Jacobian matrices
  are `[[-1, -5/3], [0, -1]]` at `(3, 0)` and `[[-3, 0], [-3, -2]]` at `(0, 4)`. The origin is
  unstable.
* `A = [[1, 3], [2, 4]]`, `r = (1, 2)`: `E_0 = (1, 0)` is an equilibrium, but `a_00 = 1 < 2 =
  a_10`, and the Jacobian matrix `[[-1, 1], [0, 1]]` at `E_0` has the eigenvalue `1 > 0`, so it
  is not Hurwitz.
* The three-strategy coordination game `A = [[4, 1, 1], [1, 4, 1], [1, 1, 4]]`, `r = (1, 2, 3)`:
  `(2/3, 2/3, 2/3)` is an equilibrium with total abundance `2` and frequencies
  `(1/3, 1/3, 1/3)`, a rest point of the replicator equation; `E_0 = (4, 0, 0)` is locally
  exponentially stable, and the Jacobian matrix there is
  `[[-1, -7/4, -7/4], [0, -6, 0], [0, 0, -9]]`.
-/

namespace DomainsTest.Biology.Ecology.DensityGame

open Filter Matrix Topology
open Domains.Biology.Ecology.DensityGame
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Dynamics.Replicator (IsRestPoint meanFitness)

/-! ### A two-strategy coordination game -/

private def A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 2, 4]

private def r₂ : Fin 2 → ℝ := ![1, 2]

private theorem hA₂ : ∀ i j, 0 < A₂ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A₂]

private theorem hr₂ : ∀ i, 0 < r₂ i := by
  intro i
  fin_cases i <;> norm_num [r₂]

-- `(A x)_0 = 3 x_0 + x_1`, `(A x)_1 = 2 x_0 + 4 x_1` and `x_T = x_0 + x_1`.
private theorem A₂_mulVec (x : Fin 2 → ℝ) :
    (A₂ *ᵥ x) 0 = 3 * x 0 + x 1 ∧ (A₂ *ᵥ x) 1 = 2 * x 0 + 4 * x 1 := by
  constructor <;> simp [A₂, mulVec, dotProduct, Fin.sum_univ_two]

private theorem totalAbundance_two (x : Fin 2 → ℝ) : totalAbundance x = x 0 + x 1 := by
  simp [totalAbundance, Fin.sum_univ_two]

-- The non-trivial equilibria are exactly `(3, 0)`, `(0, 4)` and `(15/8, 5/8)`.
example (x : Fin 2 → ℝ) (hx : ∀ j, 0 ≤ x j) (hx0 : x ≠ 0) :
    field r₂ A₂ x = 0 ↔ x = ![3, 0] ∨ x = ![0, 4] ∨ x = ![15 / 8, 5 / 8] := by
  have hT := totalAbundance_pos hx hx0
  have hK : ∀ i, carryingCapacity A₂ x i = totalAbundance x ↔
      (A₂ *ᵥ x) i = (x 0 + x 1) ^ 2 := by
    intro i
    rw [carryingCapacity_apply, div_eq_iff hT.ne', totalAbundance_two, sq]
  have hxv : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [field_eq_zero_iff hr₂ hA₂ hx hx0]
  simp only [Fin.forall_fin_two, hK, (A₂_mulVec x).1, (A₂_mulVec x).2]
  constructor
  · rintro ⟨ha, hb⟩
    rcases (hx 0).eq_or_lt with ha0 | ha0
    · have hb0 : x 1 ≠ 0 := by
        intro h
        apply hx0
        rw [hxv, ← ha0, h]
        ext i
        fin_cases i <;> rfl
      have e := hb hb0
      rw [← ha0] at e
      have hb4 : x 1 = 4 := by
        have h' : x 1 * (x 1 - 4) = 0 := by linarith
        rcases mul_eq_zero.1 h' with h | h
        · exact absurd h hb0
        · linarith
      right; left
      rw [hxv, ← ha0, hb4]
    · rcases (hx 1).eq_or_lt with hb0 | hb0
      · have e := ha ha0.ne'
        rw [← hb0] at e
        have ha3 : x 0 = 3 := by
          have h' : x 0 * (x 0 - 3) = 0 := by linarith
          rcases mul_eq_zero.1 h' with h | h
          · exact absurd h ha0.ne'
          · linarith
        left
        rw [hxv, ha3, ← hb0]
      · have e1 := ha ha0.ne'
        have e2 := hb hb0.ne'
        have hab : x 0 = 3 * x 1 := by linarith
        rw [hab] at e1
        have hb58 : x 1 = 5 / 8 := by
          have h' : x 1 * (16 * x 1 - 10) = 0 := by linarith
          rcases mul_eq_zero.1 h' with h | h
          · exact absurd h hb0.ne'
          · linarith
        right; right
        rw [hxv, hab, hb58]
        norm_num
  · rintro (h | h | h) <;> subst h <;> norm_num

-- At the interior equilibrium `(15/8, 5/8)`: `x_T = 5/2`, `K_0 = K_1 = 5/2`, and the
-- frequencies are `(3/4, 1/4)`.
example : totalAbundance (![15 / 8, 5 / 8] : Fin 2 → ℝ) = 5 / 2 ∧
    carryingCapacity A₂ ![15 / 8, 5 / 8] = ![5 / 2, 5 / 2] ∧
    frequency (![15 / 8, 5 / 8] : Fin 2 → ℝ) = ![3 / 4, 1 / 4] := by
  refine ⟨by norm_num [totalAbundance_two], ?_, ?_⟩
  · ext i
    rw [carryingCapacity_apply, totalAbundance_two]
    fin_cases i <;> norm_num [(A₂_mulVec _).1, (A₂_mulVec _).2]
  · ext i
    simp only [frequency, totalAbundance_two]
    fin_cases i <;> norm_num

-- `(3/4, 1/4)` is a rest point of the replicator equation: both payoffs equal `5/2`.
example : IsRestPoint (fun z => A₂ *ᵥ z) ![3 / 4, 1 / 4] := by
  intro i
  fin_cases i <;> norm_num [meanFitness, Fin.sum_univ_two, (A₂_mulVec _).1, (A₂_mulVec _).2]

-- The equilibria do not depend on the growth rates: `(15/8, 5/8)` is also an equilibrium for the
-- growth rates `(5, 1/2)`.
example : field ![5, 1 / 2] A₂ ![15 / 8, 5 / 8] = 0 := by
  have hstar : field r₂ A₂ ![15 / 8, 5 / 8] = 0 := by
    funext i
    rw [field_apply, totalAbundance_two]
    fin_cases i <;> norm_num [(A₂_mulVec _).1, (A₂_mulVec _).2]
  refine ((equilibria_and_stability hr₂ hA₂).1.2.2 ![5, 1 / 2] (fun i => ?_) _).2 hstar
  fin_cases i <;> norm_num

-- The theorem recovers the equilibrium from its frequencies: the only non-trivial equilibrium
-- with frequencies `(3/4, 1/4)` is `(15/8, 5/8)`.
example (x : Fin 2 → ℝ) (hx : ∀ j, 0 ≤ x j) (hx0 : x ≠ 0) (hF : field r₂ A₂ x = 0)
    (hy : frequency x = ![3 / 4, 1 / 4]) : x = ![15 / 8, 5 / 8] := by
  have hstar : field r₂ A₂ ![15 / 8, 5 / 8] = 0 := by
    funext i
    rw [field_apply, totalAbundance_two]
    fin_cases i <;> norm_num [(A₂_mulVec _).1, (A₂_mulVec _).2]
  have hfreq : frequency (![15 / 8, 5 / 8] : Fin 2 → ℝ) = ![3 / 4, 1 / 4] := by
    ext i
    simp only [frequency, totalAbundance_two]
    fin_cases i <;> norm_num
  have hbij := (equilibria_and_stability hr₂ hA₂).1.1
  refine hbij.injOn ⟨hx, hx0, hF⟩ ⟨fun j => ?_, fun h => ?_, hstar⟩ (hy.trans hfreq.symm)
  · fin_cases j <;> norm_num
  · have := congrFun h 0
    norm_num at this

-- Both monomorphic equilibria satisfy the stability condition (`3 > 2` and `4 > 1`), so both are
-- Lyapunov stable.
example : IsLyapunovStable (field r₂ A₂) ![3, 0] ∧ IsLyapunovStable (field r₂ A₂) ![0, 4] := by
  have h := (equilibria_and_stability hr₂ hA₂).2.1
  have h0 := (h 0 fun j => by fin_cases j <;> norm_num [A₂]).2.2.2.1
  have h1 := (h 1 fun j => by fin_cases j <;> norm_num [A₂]).2.2.2.1
  have e0 : (Pi.single 0 (A₂ 0 0) : Fin 2 → ℝ) = ![3, 0] := by
    ext i
    fin_cases i <;> simp [A₂]
  have e1 : (Pi.single 1 (A₂ 1 1) : Fin 2 → ℝ) = ![0, 4] := by
    ext i
    fin_cases i <;> simp [A₂]
  rw [e0] at h0
  rw [e1] at h1
  exact ⟨h0, h1⟩

-- The Jacobian matrix at `(3, 0)` is `[[-1, -5/3], [0, -1]]`: diagonal entries `-r_0 = -1` and
-- `-r_1 (a_00 / a_10 - 1) = -2 (3/2 - 1) = -1`.
example : monomorphicJacobian r₂ A₂ 0 = !![-1, -5 / 3; 0, -1] := by
  ext k l
  fin_cases k <;> fin_cases l <;> norm_num [monomorphicJacobian, r₂, A₂]

-- The Jacobian matrix at `(0, 4)` is `[[-3, 0], [-3, -2]]`: diagonal entries
-- `-r_0 (a_11 / a_01 - 1) = -(4 - 1) = -3` and `-r_1 = -2`.
example : monomorphicJacobian r₂ A₂ 1 = !![-3, 0; -3, -2] := by
  ext k l
  fin_cases k <;> fin_cases l <;> norm_num [monomorphicJacobian, r₂, A₂]

-- So the density game has derivative `[[-1, -5/3], [0, -1]]` at `(3, 0)`.
example : HasFDerivAt (field r₂ A₂)
    (LinearMap.toContinuousLinearMap (Matrix.toLin' !![-1, -5 / 3; 0, -1])) ![3, 0] := by
  have h := hasFDerivAt_field_single (r := r₂) (A := A₂) (i := 0) fun k => (hA₂ k 0).ne'
  have hJ : monomorphicJacobian r₂ A₂ 0 = !![-1, -5 / 3; 0, -1] := by
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [monomorphicJacobian, r₂, A₂]
  have e0 : (Pi.single 0 (A₂ 0 0) : Fin 2 → ℝ) = ![3, 0] := by
    ext i
    fin_cases i <;> simp [A₂]
  rwa [hJ, e0] at h

-- The origin is an unstable equilibrium.
example : field r₂ A₂ 0 = 0 ∧ ¬ IsLyapunovStable (field r₂ A₂) 0 :=
  ⟨(equilibria_and_stability hr₂ hA₂).2.2.1, (equilibria_and_stability hr₂ hA₂).2.2.2.1⟩

/-! ### The stability condition fails -/

private def B₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; 2, 4]

private theorem hB₂ : ∀ i j, 0 < B₂ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B₂]

-- `E_0 = (1, 0)` is still an equilibrium.
example : field r₂ B₂ ![1, 0] = 0 := by
  have h := field_single_self (r := r₂) (A := B₂) (i := 0) (by norm_num [B₂])
  have e0 : (Pi.single 0 (B₂ 0 0) : Fin 2 → ℝ) = ![1, 0] := by
    ext i
    fin_cases i <;> simp [B₂]
  rwa [e0] at h

-- The Jacobian matrix at `E_0` is `[[-1, 1], [0, 1]]`: its diagonal entry
-- `-r_1 (a_00 / a_10 - 1) = -2 (1/2 - 1) = 1` is positive.
example : monomorphicJacobian r₂ B₂ 0 = !![-1, 1; 0, 1] := by
  ext k l
  fin_cases k <;> fin_cases l <;> norm_num [monomorphicJacobian, r₂, B₂]

-- So the Jacobian matrix at `E_0` is not Hurwitz, and linearization does not give stability.
example : ¬ (monomorphicJacobian r₂ B₂ 0).IsHurwitz := by
  rw [isHurwitz_monomorphicJacobian_iff hr₂ hB₂]
  intro h
  have := h 1 (by decide)
  norm_num [B₂] at this

/-! ### A three-strategy coordination game -/

private def A₃ : Matrix (Fin 3) (Fin 3) ℝ := !![4, 1, 1; 1, 4, 1; 1, 1, 4]

private def r₃ : Fin 3 → ℝ := ![1, 2, 3]

private theorem hA₃ : ∀ i j, 0 < A₃ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A₃]

private theorem hr₃ : ∀ i, 0 < r₃ i := by
  intro i
  fin_cases i <;> norm_num [r₃]

-- `(2/3, 2/3, 2/3)` is an equilibrium: `x_T = 2` and every `K_i = (4 + 1 + 1) / 3 = 2`.
example : field r₃ A₃ ![2 / 3, 2 / 3, 2 / 3] = 0 := by
  funext i
  rw [field_apply]
  fin_cases i <;> norm_num [A₃, totalAbundance, mulVec, dotProduct, Fin.sum_univ_three]

-- Its frequencies are `(1/3, 1/3, 1/3)`, a rest point of the replicator equation of `A₃`.
example : frequency (![2 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) = ![1 / 3, 1 / 3, 1 / 3] ∧
    IsRestPoint (fun z => A₃ *ᵥ z) ![1 / 3, 1 / 3, 1 / 3] := by
  constructor
  · ext i
    fin_cases i <;> norm_num [frequency, totalAbundance, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num [meanFitness, A₃, mulVec, dotProduct, Fin.sum_univ_three]

-- `E_0 = (4, 0, 0)` satisfies the stability condition (`4 > 1`), so it is locally exponentially
-- stable.
example : IsLocallyExponentiallyStable (field r₃ A₃) ![4, 0, 0] := by
  have h := ((equilibria_and_stability hr₃ hA₃).2.1 0
    fun j => by fin_cases j <;> norm_num [A₃]).2.2.2.2.2
  have e0 : (Pi.single 0 (A₃ 0 0) : Fin 3 → ℝ) = ![4, 0, 0] := by
    ext i
    fin_cases i <;> simp [A₃]
  rwa [e0] at h

-- The Jacobian matrix at `E_0` is `[[-1, -7/4, -7/4], [0, -6, 0], [0, 0, -9]]`: diagonal
-- entries `-r_0 = -1`, `-r_1 (4/1 - 1) = -6` and `-r_2 (4/1 - 1) = -9`.
example : monomorphicJacobian r₃ A₃ 0 = !![-1, -7 / 4, -7 / 4; 0, -6, 0; 0, 0, -9] := by
  ext k l
  fin_cases k <;> fin_cases l <;> norm_num [monomorphicJacobian, r₃, A₃]

end DomainsTest.Biology.Ecology.DensityGame
