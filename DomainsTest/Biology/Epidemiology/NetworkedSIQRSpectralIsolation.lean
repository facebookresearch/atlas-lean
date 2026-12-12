/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Tests for the networked SIQR model with isolation controls

* The entries of `M(σ, q | β)` for `A = !![1, 2; 3, 4]`, `σ = (1/2, 1/5)`, rates `ε = 5`,
  `r_a = 7`, `r_s = 11`, `β_a = 2`, `β_s = 3` and isolation rates `q_a = (1, 2)`,
  `q_s = (3, 4)`: `σ` scales the rows of `A`, and the isolation rates add to the diagonals of
  the two diagonal blocks. At these data the matrix is Metzler and entrywise nondecreasing
  in `σ`.
* One explicit solution of the model with a single region and no infection flow (`A = 0`),
  where isolation raises the decay rates: `ε = 2`, `r_a = r_s = r_q = 1`, `q_a = 1`, `q_s = 2`,
  `s = 1/2`, `x_a = e^{-4t}`, `x_s = 2(e^{-3t} - e^{-4t})` and
  `k = e^{-t} - 2e^{-3t} + e^{-4t}`. Leaving the isolation rate out of the asymptomatic decay,
  `x_a = e^{-3t}`, is not a solution.
* Along that solution the stacked infected state has derivative `M(s, q | β)` applied to it.
-/

@[expose] public section

open Real Matrix
open scoped Matrix
open Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation

namespace DomainsTest.Biology.Epidemiology.NetworkedSIQRSpectralIsolation

/-! ### The infected-subsystem matrix -/

/-- An asymmetric infection-flow matrix of two regions. -/
abbrev A₄ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

-- `σ` scales the rows of `A`, `ε + r_a + q_a` sits on the asymptomatic diagonal and
-- `r_s + q_s` on the symptomatic one.
theorem infectedMatrix_value :
    infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] =
      fromBlocks !![-12, 2; 6/5, -62/5] !![3/2, 3; 9/5, 12/5] !![5, 0; 0, 5]
        !![-14, 0; 0, -15] := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [infectedMatrix, diagonal_mul] <;> norm_num

-- Scaling the columns of `A` instead would give `3 · 3 · 1/2 = 9/2` at this entry.
example : infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] (.inl 1) (.inr 0) ≠ 9 / 2 := by
  rw [infectedMatrix_value]
  norm_num

-- Without the isolation rate the asymptomatic diagonal entry would be `2 · 1/2 · 1 - 12 = -11`.
example : infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] (.inl 0) (.inl 0) ≠ -11 := by
  rw [infectedMatrix_value]
  norm_num

-- The matrix is Metzler at these data.
example (p q : Fin 2 ⊕ Fin 2) (hpq : p ≠ q) :
    0 ≤ infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] p q :=
  infectedMatrix_offDiag_nonneg (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun i => by fin_cases i <;> norm_num) p q hpq

-- Raising the susceptible proportions raises no entry of the matrix.
example (p q : Fin 2 ⊕ Fin 2) :
    infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] p q ≤
      infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1, 1] p q :=
  infectedMatrix_le (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) (by norm_num)
    (by norm_num) (fun i => by fin_cases i <;> norm_num) p q

/-! ### A solution with isolation -/

/-- The susceptible proportion of a single region with no infection flow. -/
noncomputable abbrev s₁ : ℝ → Fin 1 → ℝ := fun _ => ![1/2]

/-- The asymptomatic proportion, decaying at `ε + r_a + q_a = 4`. -/
noncomputable abbrev xa₁ : ℝ → Fin 1 → ℝ := fun t => ![exp (-4 * t)]

/-- The symptomatic proportion, fed at rate `ε = 2` and decaying at `r_s + q_s = 3`. -/
noncomputable abbrev xs₁ : ℝ → Fin 1 → ℝ := fun t => ![2 * (exp (-3 * t) - exp (-4 * t))]

/-- The isolated proportion, fed by both infected classes and recovering at `r_q = 1`. -/
noncomputable abbrev k₁ : ℝ → Fin 1 → ℝ :=
  fun t => ![exp (-t) - 2 * exp (-3 * t) + exp (-4 * t)]

theorem isSolution_one_region :
    IsSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) 2 1 1 1 (fun _ => 1) (fun _ => 1)
      (fun _ => ![1]) (fun _ => ![2]) s₁ xa₁ xs₁ k₁ where
  hasDerivAt_s t _ := by
    refine (hasDerivAt_const t (![1/2] : Fin 1 → ℝ)).congr_deriv ?_
    ext i
    simp
  hasDerivAt_xa t _ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    refine ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp.congr_deriv ?_
    simp
    ring
  hasDerivAt_xs t _ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    have h3 := ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
    have h4 := ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp
    refine ((h3.sub h4).const_mul (2 : ℝ)).congr_deriv ?_
    simp
    ring
  hasDerivAt_k t _ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    have h1 := (hasDerivAt_neg t).exp
    have h3 := ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
    have h4 := ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp
    refine ((h1.sub (h3.const_mul (2 : ℝ))).add h4).congr_deriv ?_
    simp
    ring

-- The isolation rate `q_a = 1` belongs to the asymptomatic decay rate, so `e^{-3t}` is no
-- solution: the asymptomatic class must fall at rate `ε + r_a + q_a = 4`.
example : ¬ IsSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) 2 1 1 1 (fun _ => 1) (fun _ => 1)
    (fun _ => ![1]) (fun _ => ![2]) s₁ (fun t => ![exp (-3 * t)]) xs₁ k₁ := by
  intro h
  have hx : HasDerivAt (fun t : ℝ => (![exp (-3 * t)] : Fin 1 → ℝ)) ![-3] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-3 : ℝ)).exp
  have h2 := congrFun ((h.hasDerivAt_xa 0 le_rfl).unique hx) 0
  simp at h2
  norm_num at h2

-- Along the solution the stacked infected state has derivative `M(s, q | β)` applied to it.
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun τ => Sum.elim (xa₁ τ) (xs₁ τ))
      (infectedMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 2 1 1 1 1 ![1] ![2] (s₁ t) *ᵥ
        Sum.elim (xa₁ t) (xs₁ t)) t :=
  isSolution_one_region.hasDerivAt_infected t ht

end DomainsTest.Biology.Epidemiology.NetworkedSIQRSpectralIsolation
