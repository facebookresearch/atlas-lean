/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Basic and effective reproduction numbers of the θ-SEIHRD model

The next-generation matrix has rank at most one, with rank one exactly when some transmission
rate is nonzero. Its spectral radius is the weighted sum of transmission-to-exit ratios;
compartment-specific controls and the susceptible fraction give the frozen-time effective number.

Sources: B. Ivorra, M. R. Ferrández, M. Vela-Pérez and A. M. Ramos,
"Mathematical modeling of the spread of the coronavirus disease 2019 (COVID-19) taking
into account the undetected infections. The case of China", Communications in Nonlinear
Science and Numerical Simulation (2020), Section 2, system (3) and "Outputs of the model",
https://doi.org/10.1016/j.cnsns.2020.105303 (PMC copy:
https://pmc.ncbi.nlm.nih.gov/articles/PMC7190554/);
P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic
equilibria for compartmental models of disease transmission", Mathematical Biosciences
(2002), https://doi.org/10.1016/S0025-5564(02)00108-6.
-/

@[expose] public section

namespace WantedExt.Biology.ThetaSEIHRDReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- New-infection matrix at `S = N`, with rows and columns ordered `(E, I, I_u, H_R, H_D)`: new
infections enter only `E`, so its first row (the `E` row) is `β`, the transmission rates in the same
order, and every other row is zero. -/
def ngmF (β : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if i = 0 then β j else 0

/-- Transfer matrix at `S = N`, with rows and columns ordered `(E, I, I_u, H_R, H_D)` and the exit
rates `γ` in the same order on its diagonal. Cases leave `E` for `I` at rate `γ_E`, and leave `I` at
rate `γ_I`, a fraction `1 - θ` into `I_u`, `θ - ω` into `H_R` and `ω` into `H_D`. So its
off-diagonal entries are `-γ_E` at `(I, E)`, `-(1 - θ) γ_I` at `(I_u, I)`, `-(θ - ω) γ_I` at
`(H_R, I)` and `-ω γ_I` at `(H_D, I)`, and all others are zero. New infections enter only `E` and
are not part of this matrix. -/
def ngmV (θ ω : ℝ) (γ : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![γ 0, 0, 0, 0, 0;
     -γ 0, γ 1, 0, 0, 0;
     0, -(1 - θ) * γ 1, γ 2, 0, 0;
     0, -(θ - ω) * γ 1, 0, γ 3, 0;
     0, -ω * γ 1, 0, 0, γ 4]

private theorem transfer_inverse (θ ω : ℝ) (γ : Fin 5 → ℝ) (hγ : ∀ i, 0 < γ i) :
    (ngmV θ ω γ)⁻¹ =
      !![1 / γ 0, 0, 0, 0, 0;
         1 / γ 1, 1 / γ 1, 0, 0, 0;
         (1 - θ) / γ 2, (1 - θ) / γ 2, 1 / γ 2, 0, 0;
         (θ - ω) / γ 3, (θ - ω) / γ 3, 0, 1 / γ 3, 0;
         ω / γ 4, ω / γ 4, 0, 0, 1 / γ 4] ∧ IsUnit (ngmV θ ω γ).det := by
  have h :
      !![1 / γ 0, 0, 0, 0, 0;
         1 / γ 1, 1 / γ 1, 0, 0, 0;
         (1 - θ) / γ 2, (1 - θ) / γ 2, 1 / γ 2, 0, 0;
         (θ - ω) / γ 3, (θ - ω) / γ 3, 0, 1 / γ 3, 0;
         ω / γ 4, ω / γ 4, 0, 0, 1 / γ 4] * ngmV θ ω γ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ngmV, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp [(hγ 0).ne', (hγ 1).ne', (hγ 2).ne', (hγ 3).ne', (hγ 4).ne'] <;> ring
  exact ⟨Matrix.inv_eq_left_inv h, Matrix.isUnit_det_of_left_inverse h⟩

private theorem reproduction_formula (θ ω : ℝ) (β γ : Fin 5 → ℝ)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hω : 0 ≤ ω ∧ ω ≤ θ)
    (hβ : ∀ i, 0 ≤ β i) (hγ : ∀ i, 0 < γ i) :
    R0 (ngmF β) (ngmV θ ω γ) = β 0 / γ 0 + β 1 / γ 1 +
      (1 - θ) * β 2 / γ 2 + (θ - ω) * β 3 / γ 3 + ω * β 4 / γ 4 := by
  let K := ((ngmF β * (ngmV θ ω γ)⁻¹).map (algebraMap ℝ ℂ))
  let r := β 0 / γ 0 + β 1 / γ 1 +
    (1 - θ) * β 2 / γ 2 + (θ - ω) * β 3 / γ 3 + ω * β 4 / γ 4
  have hrows (i j : Fin 5) (hi : i ≠ 0) : K i j = 0 := by
    simp [K, Matrix.map_apply, Matrix.mul_apply, ngmF, hi]
  have h00 : K 0 0 = (r : ℂ) := by
    simp [K, r, (transfer_inverse θ ω γ hγ).1, Matrix.map_apply,
      Matrix.mul_apply, Fin.sum_univ_succ, ngmF]
    ring
  have htri : K.IsUpperTriangular := by
    intro i j hij
    apply hrows
    intro hi
    subst i
    exact (not_lt_of_ge (Fin.zero_le j)) hij
  have hs : spectrum ℂ K = {0, (r : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_of_isUpperTriangular K htri, Polynomial.IsRoot]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp [h00, hrows, Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero, or_comm]
  have hr : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (div_nonneg (hβ 0) (hγ 0).le) (div_nonneg (hβ 1) (hγ 1).le))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (hβ 2)) (hγ 2).le))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hω.2) (hβ 3)) (hγ 3).le))
      (div_nonneg (mul_nonneg hω.1 (hβ 4)) (hγ 4).le)
  change (spectralRadius ℂ K).toReal = r
  rw [spectralRadius_eq_of_unital, hs, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hr]

/-- For constant parameters without control or migration, the next-generation matrix
`F * V⁻¹` at the disease-free state `S = N` has rank at most one, and rank exactly one
if and only if some transmission rate is nonzero. Its spectral radius is the sum of the
five transmission-to-exit ratios, weighted by the branching fractions for `I_u`, `H_R`,
and `H_D`. The two rank statements are not in the sources; they follow from `F` having a
single nonzero row and `V` being invertible.

For time-dependent controls in `[0,1]`, the pointwise effective reproduction number uses
`m_X(t) * β_X` and the susceptible fraction `S(t) / N`. The population size is positive
and `0 ≤ S(t) ≤ N`, as for population counts in the source model. This is the spectral
radius of the matrix with parameters frozen at `t`.

Sources: B. Ivorra, M. R. Ferrández, M. Vela-Pérez and A. M. Ramos,
"Mathematical modeling of the spread of the coronavirus disease 2019 (COVID-19) taking
into account the undetected infections. The case of China", Communications in Nonlinear
Science and Numerical Simulation (2020), Section 2, system (3) and "Outputs of the model",
https://doi.org/10.1016/j.cnsns.2020.105303 (PMC copy:
https://pmc.ncbi.nlm.nih.gov/articles/PMC7190554/);
P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic
equilibria for compartmental models of disease transmission", Mathematical Biosciences
(2002), https://doi.org/10.1016/S0025-5564(02)00108-6. -/
public theorem R0_eq (θ ω : ℝ) (β γ : Fin 5 → ℝ)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hω : 0 ≤ ω ∧ ω ≤ θ)
    (hβ : ∀ i, 0 ≤ β i) (hγ : ∀ i, 0 < γ i) :
    let F := ngmF β
    let V := ngmV θ ω γ
    let K := F * V⁻¹
    Matrix.rank K ≤ 1 ∧
      (Matrix.rank K = 1 ↔ ∃ i, β i ≠ 0) ∧
      R0 F V = β 0 / γ 0 + β 1 / γ 1 +
        (1 - θ) * β 2 / γ 2 + (θ - ω) * β 3 / γ 3 + ω * β 4 / γ 4 ∧
      (∀ (N : ℝ) (S : ℝ → ℝ) (m : ℝ → Fin 5 → ℝ),
        0 < N → (∀ t, 0 ≤ S t ∧ S t ≤ N) →
        (∀ t i, 0 ≤ m t i ∧ m t i ≤ 1) → ∀ t,
          R0 ((S t / N) • ngmF (fun i => m t i * β i)) V =
            (S t / N) * (m t 0 * β 0 / γ 0 + m t 1 * β 1 / γ 1 +
              (1 - θ) * (m t 2 * β 2) / γ 2 +
              (θ - ω) * (m t 3 * β 3) / γ 3 + ω * (m t 4 * β 4) / γ 4))
    := by
  classical
  dsimp only
  have hF : ngmF β = Matrix.vecMulVec (fun i : Fin 5 => if i = 0 then 1 else 0) β := by
    ext i j
    simp [ngmF, Matrix.vecMulVec]
  have hrankF : Matrix.rank (ngmF β) ≤ 1 := by
    rw [hF]
    exact Matrix.rank_vecMulVec_le _ _
  have hV : IsUnit (ngmV θ ω γ).det := (transfer_inverse θ ω γ hγ).2
  have hrank : Matrix.rank (ngmF β * (ngmV θ ω γ)⁻¹) = Matrix.rank (ngmF β) :=
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hV)
  refine ⟨hrank ▸ hrankF, ?_, reproduction_formula θ ω β γ hθ hω hβ hγ, ?_⟩
  · rw [hrank]
    constructor
    · intro h
      by_contra hn
      have hz : ngmF β = 0 := by
        ext i j
        have hj : β j = 0 := by simpa using not_exists.mp hn j
        simp [ngmF, hj]
      simp only [hz, Matrix.rank_zero, Nat.zero_ne_one] at h
    · rintro ⟨i, hi⟩
      have hs : (ngmF β).submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => i) =
          Matrix.diagonal (fun _ : Fin 1 => β i) := by
        ext a b
        fin_cases a; fin_cases b; simp [Matrix.submatrix, ngmF]
      have hle := Matrix.rank_submatrix_le (ngmF β)
        (fun _ : Fin 1 => 0) (fun _ : Fin 1 => i)
      rw [hs, Matrix.rank_diagonal] at hle
      exact le_antisymm hrankF (by simpa [hi] using hle)
  · intro N S m hN hS hm t
    have hscaled : (S t / N) • ngmF (fun i => m t i * β i) =
        ngmF (fun i => (S t / N) * (m t i * β i)) := by
      ext i j
      simp [ngmF, Matrix.smul_apply, smul_eq_mul]
    rw [hscaled, reproduction_formula θ ω _ γ hθ hω
      (fun i => mul_nonneg (div_nonneg (hS t).1 hN.le)
        (mul_nonneg (hm t i).1 (hβ i))) hγ]
    ring

end WantedExt.Biology.ThetaSEIHRDReproductionNumberWanted
