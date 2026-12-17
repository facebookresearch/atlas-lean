/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Economics.Consumer.Elasticity
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Reproduction number of an SIR model with two behavioral susceptible classes

A closed population of size `N` is split into two susceptible classes `S₁`, `S₂` that differ
only in behaviour (for example, people who do and do not follow mitigation measures), with
transmission rates `β₁ > β₂ > 0`. An infection is symptomatic (`I_s`) with probability `p` and
asymptomatic (`I_a`) otherwise; asymptomatic cases become symptomatic at rate `γ`, and every
infected individual recovers (`R`) at rate `κ`. With `Λ = β₁ S₁/N + β₂ S₂/N`, the model of
Allen, Heller and Pons is

  `S₁' = -β₁ (S₁/N) (I_a + I_s)`,   `S₂' = -β₂ (S₂/N) (I_a + I_s)`,
  `I_s' = p Λ (I_a + I_s) + γ I_a - κ I_s`,   `I_a' = (1 - p) Λ (I_a + I_s) - (γ + κ) I_a`,
  `R' = κ (I_a + I_s)`

(`field`; the source writes `λ` for `p`, a reserved word in Lean). For `γ ≥ 0`, `κ > 0` and
`N > 0`, its equilibria with no recovered individuals, total `N` and both susceptible classes
nonempty are the disease-free states `(ρ N, (1 - ρ) N, 0, 0, 0)`, where `ρ ∈ (0, 1)` is the
fraction of the population in the first class (`eq_dfe_iff`).

The infected rates split as `I_s' = ℱ₁ - 𝒱₁`, `I_a' = ℱ₂ - 𝒱₂` (`field_infected`) into new
infections `ℱ = (p Λ (I_a + I_s), (1 - p) Λ (I_a + I_s))` and other transfers
`𝒱 = (κ I_s - γ I_a, (γ + κ) I_a)`. With `B_ρ = ρ β₁ + (1 - ρ) β₂` and `N ≠ 0`, their
Jacobians in `(I_s, I_a)` at `(ρ N, (1 - ρ) N, 0, 0, 0)` are

  `F = [[p B_ρ, p B_ρ], [(1 - p) B_ρ, (1 - p) B_ρ]]`,   `V = [[κ, -γ], [0, γ + κ]]`

(`hasFDerivAt_newInfections`, `hasFDerivAt_transfers`; the source's new infection matrix is
`T = F` and its transition matrix `Σ = -V`), and the Jacobian of the linearized infected
subsystem there is `F - V` (`hasFDerivAt_infected`). For `γ ≥ 0`, `κ > 0` and `B_ρ ≥ 0`, the
basic reproduction number of `MathlibExt.Biology.Epidemiology.NextGenerationMatrix`, the
spectral radius of `F V⁻¹`, is `R₀ = B_ρ / κ` whatever `p` (`R0_eq`), and for `p ∈ [0, 1]` the
next-generation threshold makes `F - V` Hurwitz iff `B_ρ < κ` (`isHurwitz_iff`).

The source states this threshold as the asymptotic stability of the disease-free equilibrium.
Every state with `I_s = I_a = 0` is an equilibrium (`field_eq_zero_of_infected_eq_zero`), so a
disease-free equilibrium is not isolated. Here the disease-free equilibrium is called *linearly
stable* when `F - V` is Hurwitz and *linearly unstable* when `F - V` has an eigenvalue with
positive real part.

The normalized forward sensitivity index of a quantity `u` with respect to a parameter `q` is
`Υ^u_q = (q / u) ∂u/∂q` (Chitnis, Hyman and Cushing), the point elasticity of `u` as a function
of `q` with the other parameters fixed (`MathlibExt.Economics.Consumer.pointElasticity`).

## Main definitions

* `field`: the vector field of the model.
* `R0`: the basic reproduction number `(ρ β₁ + (1 - ρ) β₂) / κ`.

## Main results

* `reproduction_number`: for `0 < β₂ < β₁`, `p ∈ [0, 1]`, `γ ≥ 0`, `κ > 0`, `N > 0` and
  `ρ ∈ (0, 1)`, the disease-free equilibria, the split `ℱ - 𝒱` with its Jacobians `F` and `V`,
  the spectral radius `R₀` of `F V⁻¹`, the Hurwitz threshold of the Jacobian `F - V` of the
  infected subsystem, the stability regimes in `β₁`, `β₂` and `ρ`, and the order of the
  sensitivity indices of `R₀` with respect to `ρ`, `β₁` and `β₂` in the three ranges of `ρ`.

## References

* R. F. Allen, K. C. Heller and M. A. Pons, *Analysis of SIR epidemic models with sociological
  phenomenon*, Spora: A Journal of Biomathematics 8 (2022) 38–55; numbering as in
  arXiv:2207.08999v2: model (MA) and Theorems 2.1, 2.2, 2.3, 2.6 and 2.7 (Section 2).
* N. Chitnis, J. M. Hyman and J. M. Cushing, *Determining important parameters in the spread of
  malaria through the sensitivity analysis of a mathematical model*, Bull. Math. Biol. 70 (2008)
  1272–1296.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Matrix Set

namespace Domains.Biology.Epidemiology.BehavioralSusceptibilitySIR

open MathlibExt.Biology.Epidemiology
open MathlibExt.Economics.Consumer (pointElasticity pointElasticity_eq_of_hasDerivAt)

/-! ### The model -/

/-- **Vector field of the SIR model with two behavioral susceptible classes.** For the state
`x = (S₁, S₂, I_s, I_a, R)` (`x 0 = S₁`, `x 1 = S₂`, `x 2 = I_s`, `x 3 = I_a`, `x 4 = R`) of a
population of size `N`, with transmission rates `β₁` and `β₂` of the two susceptible classes,
probability `p` that an infection is symptomatic, rate `γ` at which asymptomatic cases become
symptomatic and recovery rate `κ`, the right-hand side of

  `S₁' = -β₁ (S₁/N) (I_a + I_s)`,   `S₂' = -β₂ (S₂/N) (I_a + I_s)`,
  `I_s' = p (β₁ S₁/N + β₂ S₂/N) (I_a + I_s) + γ I_a - κ I_s`,
  `I_a' = (1 - p) (β₁ S₁/N + β₂ S₂/N) (I_a + I_s) - (γ + κ) I_a`,   `R' = κ (I_a + I_s)`.

Lean's convention `a / 0 = 0` applies when `N = 0`.

Source: Allen, Heller and Pons, Spora 8 (2022) 38–55, model (MA) in Section 2 of
arXiv:2207.08999v2 (the source writes `λ` for `p`). -/
noncomputable def field (β₁ β₂ p γ κ N : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-(β₁ * (x 0 / N) * (x 3 + x 2)),
    -(β₂ * (x 1 / N) * (x 3 + x 2)),
    p * (β₁ * (x 0 / N) + β₂ * (x 1 / N)) * (x 3 + x 2) + γ * x 3 - κ * x 2,
    (1 - p) * (β₁ * (x 0 / N) + β₂ * (x 1 / N)) * (x 3 + x 2) - (γ + κ) * x 3,
    κ * (x 3 + x 2)]

/-- **Basic reproduction number of the SIR model with two behavioral susceptible classes.**
`R₀ = (ρ β₁ + (1 - ρ) β₂) / κ`, for transmission rates `β₁` and `β₂` of the two susceptible
classes, recovery rate `κ` and fraction `ρ` of the population in the first class at the
disease-free equilibrium `(ρ N, (1 - ρ) N, 0, 0, 0)`. Lean's convention `a / 0 = 0` applies when
`κ = 0`.

Source: Allen, Heller and Pons, Spora 8 (2022) 38–55, Theorem 2.1 of arXiv:2207.08999v2. -/
noncomputable def R0 (β₁ β₂ κ ρ : ℝ) : ℝ :=
  (ρ * β₁ + (1 - ρ) * β₂) / κ

-- The disease-free equilibrium `(ρ N, (1 - ρ) N, 0, 0, 0)`: a fraction `ρ` of the population of
-- size `N` in the first susceptible class, the rest in the second, nobody infected or recovered.
noncomputable def dfe (ρ N : ℝ) : Fin 5 → ℝ :=
  ![ρ * N, (1 - ρ) * N, 0, 0, 0]

/-! ### The next-generation split -/

-- The new-infection rates `ℱ = (p Λ (I_a + I_s), (1 - p) Λ (I_a + I_s))`,
-- `Λ = β₁ S₁/N + β₂ S₂/N`, of the infected compartments `(I_s, I_a) = (y 0, y 1)`, with
-- `S₁ = x 0` and `S₂ = x 1` read from the state `x`.
noncomputable def newInfections (β₁ β₂ p N : ℝ) (x : Fin 5 → ℝ) (y : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![p * (β₁ * (x 0 / N) + β₂ * (x 1 / N)) * (y 1 + y 0),
    (1 - p) * (β₁ * (x 0 / N) + β₂ * (x 1 / N)) * (y 1 + y 0)]

-- The other transfers `𝒱 = (κ I_s - γ I_a, (γ + κ) I_a)` of the infected compartments
-- `(I_s, I_a) = (y 0, y 1)`: recovery at rate `κ`, and symptom onset at rate `γ`.
def transfers (γ κ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![κ * y 0 - γ * y 1, (γ + κ) * y 1]

-- The matrix `F = [[p B_ρ, p B_ρ], [(1 - p) B_ρ, (1 - p) B_ρ]]`, `B_ρ = ρ β₁ + (1 - ρ) β₂`: the
-- Jacobian of `ℱ` at the disease-free equilibrium (`hasFDerivAt_newInfections`), the source's
-- new infection matrix `T`.
def newInfectionMatrix (β₁ β₂ p ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p * (ρ * β₁ + (1 - ρ) * β₂), p * (ρ * β₁ + (1 - ρ) * β₂);
    (1 - p) * (ρ * β₁ + (1 - ρ) * β₂), (1 - p) * (ρ * β₁ + (1 - ρ) * β₂)]

-- The matrix `V = [[κ, -γ], [0, γ + κ]]`: the Jacobian of `𝒱` (`hasFDerivAt_transfers`), minus
-- the source's transition matrix `Σ`.
def transferMatrix (γ κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![κ, -γ; 0, γ + κ]

/-! ### Proofs -/

section Proofs

variable {β₁ β₂ p γ κ N ρ : ℝ}

-- Every state with `I_s = I_a = 0` is an equilibrium.
theorem field_eq_zero_of_infected_eq_zero (β₁ β₂ p γ κ N : ℝ) {x : Fin 5 → ℝ} (h₂ : x 2 = 0)
    (h₃ : x 3 = 0) : field β₁ β₂ p γ κ N x = 0 := by
  funext i
  fin_cases i <;> simp [field, h₂, h₃]

-- The equilibria with no recovered individuals, total `N` and both susceptible classes nonempty
-- are the states `dfe r N`, `r ∈ (0, 1)`.
theorem eq_dfe_iff (hγ : 0 ≤ γ) (hκ : 0 < κ) (hN : 0 < N) (x : Fin 5 → ℝ) :
    (field β₁ β₂ p γ κ N x = 0 ∧ x 4 = 0 ∧ ∑ i, x i = N ∧ 0 < x 0 ∧ 0 < x 1) ↔
      ∃ r ∈ Ioo (0 : ℝ) 1, x = dfe r N := by
  constructor
  · rintro ⟨hf, h4, hs, h0, h1⟩
    have e4 : κ * (x 3 + x 2) = 0 := by
      have := congrFun hf 4
      simp only [field, Pi.zero_apply] at this
      exact this
    have e3 : (1 - p) * (β₁ * (x 0 / N) + β₂ * (x 1 / N)) * (x 3 + x 2) - (γ + κ) * x 3 = 0 := by
      have := congrFun hf 3
      simp only [field, Pi.zero_apply] at this
      exact this
    have hsum : x 3 + x 2 = 0 := (mul_eq_zero.1 e4).resolve_left hκ.ne'
    have h3 : x 3 = 0 := by
      rw [hsum, mul_zero, zero_sub, neg_eq_zero] at e3
      exact (mul_eq_zero.1 e3).resolve_left (by linarith : (0 : ℝ) < γ + κ).ne'
    have h2 : x 2 = 0 := by linarith
    rw [Fin.sum_univ_five, h2, h3, h4] at hs
    refine ⟨x 0 / N, ⟨div_pos h0 hN, (div_lt_one hN).2 (by linarith)⟩, ?_⟩
    funext i
    fin_cases i
    · change x 0 = x 0 / N * N
      field_simp
    · change x 1 = (1 - x 0 / N) * N
      field_simp
      linarith
    · exact h2
    · exact h3
    · exact h4
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    refine ⟨field_eq_zero_of_infected_eq_zero _ _ _ _ _ _ rfl rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_five, dfe]
      simp
      ring
    · change 0 < r * N
      positivity
    · change 0 < (1 - r) * N
      exact mul_pos (by linarith) hN

-- The infected components of the vector field are `ℱ - 𝒱`.
theorem field_infected (β₁ β₂ p γ κ N : ℝ) (x : Fin 5 → ℝ) :
    field β₁ β₂ p γ κ N x 2 =
        newInfections β₁ β₂ p N x ![x 2, x 3] 0 - transfers γ κ ![x 2, x 3] 0 ∧
      field β₁ β₂ p γ κ N x 3 =
        newInfections β₁ β₂ p N x ![x 2, x 3] 1 - transfers γ κ ![x 2, x 3] 1 := by
  simp only [field, newInfections, transfers]
  constructor
  · simp
    ring
  · simp

-- `F` is the Jacobian of `ℱ` at the disease-free equilibrium, in `(I_s, I_a)` at `0`.
theorem hasFDerivAt_newInfections (hN : N ≠ 0) (β₁ β₂ p ρ : ℝ) :
    HasFDerivAt (newInfections β₁ β₂ p N (dfe ρ N))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix β₁ β₂ p ρ))) 0 := by
  have : newInfections β₁ β₂ p N (dfe ρ N) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix β₁ β₂ p ρ))) := by
    funext y i
    fin_cases i <;>
      simp [newInfections, dfe, newInfectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> ring
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

-- `V` is the Jacobian of `𝒱`, which is linear.
theorem hasFDerivAt_transfers (γ κ : ℝ) :
    HasFDerivAt (transfers γ κ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix γ κ))) 0 := by
  have : transfers γ κ =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix γ κ))) := by
    funext y i
    fin_cases i
    · simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

-- The infected subsystem `(I_s, I_a)`, with the susceptible classes at their disease-free values
-- `ρ N`, `(1 - ρ) N` and no recovered individuals, has Jacobian `F - V` at `I_s = I_a = 0`.
theorem hasFDerivAt_infected (hN : N ≠ 0) (β₁ β₂ p γ κ ρ : ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ =>
        ![field β₁ β₂ p γ κ N ![ρ * N, (1 - ρ) * N, y 0, y 1, 0] 2,
          field β₁ β₂ p γ κ N ![ρ * N, (1 - ρ) * N, y 0, y 1, 0] 3])
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ))) 0 := by
  have : (fun y : Fin 2 → ℝ =>
      ![field β₁ β₂ p γ κ N ![ρ * N, (1 - ρ) * N, y 0, y 1, 0] 2,
        field β₁ β₂ p γ κ N ![ρ * N, (1 - ρ) * N, y 0, y 1, 0] 3]) =
      fun y => newInfections β₁ β₂ p N (dfe ρ N) y - transfers γ κ y := by
    funext y i
    fin_cases i
    · simp [field, newInfections, transfers, dfe]
      ring
    · simp [field, newInfections, transfers, dfe]
  rw [this, map_sub, map_sub]
  exact (hasFDerivAt_newInfections hN β₁ β₂ p ρ).sub (hasFDerivAt_transfers γ κ)

-- `F` is entrywise nonnegative for `p ∈ [0, 1]` and `B_ρ ≥ 0`.
theorem newInfectionMatrix_nonneg (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hB : 0 ≤ ρ * β₁ + (1 - ρ) * β₂) (i j : Fin 2) : 0 ≤ newInfectionMatrix β₁ β₂ p ρ i j := by
  have h1 : 0 ≤ 1 - p := by linarith
  fin_cases i <;> fin_cases j
  · exact mul_nonneg hp₀ hB
  · exact mul_nonneg hp₀ hB
  · exact mul_nonneg h1 hB
  · exact mul_nonneg h1 hB

-- `V` is a nonsingular M-matrix for `γ ≥ 0` and `κ > 0`.
theorem transferMatrix_isNonsingularMMatrix (hγ : 0 ≤ γ) (hκ : 0 < κ) :
    (transferMatrix γ κ).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [transferMatrix, hγ] at hij ⊢
  · rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
    simp [transferMatrix, Matrix.trace_fin_two, Matrix.det_fin_two]
    constructor <;> nlinarith

private theorem transferMatrix_inv (hκ : κ ≠ 0) (hγκ : γ + κ ≠ 0) :
    (transferMatrix γ κ)⁻¹ = !![κ⁻¹, γ / (κ * (γ + κ)); 0, (γ + κ)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [transferMatrix, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hκ]
  · simp
    field_simp
    ring
  · simp
  · simp [hγκ]

-- The spectral radius of `F V⁻¹ = (B_ρ / κ) [[p, p], [1 - p, 1 - p]]`, whose eigenvalues are
-- `B_ρ / κ` and `0`, is `R₀ = B_ρ / κ`.
theorem R0_eq (hγ : 0 ≤ γ) (hκ : 0 < κ) (hB : 0 ≤ ρ * β₁ + (1 - ρ) * β₂) (p : ℝ) :
    NextGenerationMatrix.R0 (newInfectionMatrix β₁ β₂ p ρ) (transferMatrix γ κ) =
      R0 β₁ β₂ κ ρ := by
  set B := ρ * β₁ + (1 - ρ) * β₂ with hBdef
  have hγκ : 0 < γ + κ := by linarith
  have hK : newInfectionMatrix β₁ β₂ p ρ * (transferMatrix γ κ)⁻¹ =
      !![p * (B / κ), p * (B / κ); (1 - p) * (B / κ), (1 - p) * (B / κ)] := by
    rw [transferMatrix_inv hκ.ne' hγκ.ne', newInfectionMatrix, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  have hspec : spectrum ℂ ((!![p * (B / κ), p * (B / κ); (1 - p) * (B / κ), (1 - p) * (B / κ)] :
      Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) = {((B / κ : ℝ) : ℂ), 0} := by
    ext z
    rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
      MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    have e : z ^ 2 - ((p * (B / κ) + (1 - p) * (B / κ) : ℝ) : ℂ) * z +
        ((p * (B / κ) * ((1 - p) * (B / κ)) - p * (B / κ) * ((1 - p) * (B / κ)) : ℝ) : ℂ) =
        z * (z - ((B / κ : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [e, mul_eq_zero, sub_eq_zero, or_comm]
  rw [NextGenerationMatrix.R0, hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec,
    Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp only [nnNorm_zero, ENNReal.coe_zero, zero_le, sup_of_le_left]
  rw [ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hB hκ.le)]
  rfl

-- The Jacobian `F - V` of the infected subsystem is Hurwitz iff `B_ρ < κ`, by the
-- next-generation threshold.
theorem isHurwitz_iff (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hB : 0 ≤ ρ * β₁ + (1 - ρ) * β₂) :
    (newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ).IsHurwitz ↔
      ρ * β₁ + (1 - ρ) * β₂ < κ := by
  rw [NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one (newInfectionMatrix_nonneg hp₀ hp₁ hB)
    (transferMatrix_isNonsingularMMatrix hγ hκ), R0_eq hγ hκ hB, R0, div_lt_one hκ]

-- `F - V` has an eigenvalue with positive real part iff `κ < B_ρ`.
theorem exists_re_pos_iff (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hB : 0 ≤ ρ * β₁ + (1 - ρ) * β₂) :
    (∃ μ ∈ spectrum ℂ ((newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ).map
      (algebraMap ℝ ℂ)), 0 < μ.re) ↔ κ < ρ * β₁ + (1 - ρ) * β₂ := by
  rw [NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 (newInfectionMatrix_nonneg hp₀ hp₁ hB)
    (transferMatrix_isNonsingularMMatrix hγ hκ), R0_eq hγ hκ hB, R0, one_lt_div hκ]

/-! #### Sensitivity indices -/

private theorem hasDerivAt_R0_rho (β₁ β₂ κ ρ : ℝ) :
    HasDerivAt (fun r => R0 β₁ β₂ κ r) ((β₁ - β₂) / κ) ρ :=
  ((((hasDerivAt_id' ρ).mul_const β₁).add
      (((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id' ρ)).mul_const β₂)).div_const κ).congr_deriv
    (by ring)

private theorem hasDerivAt_R0_beta₁ (β₁ β₂ κ ρ : ℝ) :
    HasDerivAt (fun b => R0 b β₂ κ ρ) (ρ / κ) β₁ :=
  ((((hasDerivAt_id' β₁).const_mul ρ).add_const ((1 - ρ) * β₂)).div_const κ).congr_deriv
    (by ring)

private theorem hasDerivAt_R0_beta₂ (β₁ β₂ κ ρ : ℝ) :
    HasDerivAt (fun b => R0 β₁ b κ ρ) ((1 - ρ) / κ) β₂ :=
  ((((hasDerivAt_id' β₂).const_mul (1 - ρ)).const_add (ρ * β₁)).div_const κ).congr_deriv
    (by ring)

-- The sensitivity indices in closed form (the source's (2.2)): `Υ_ρ = ρ (β₁ - β₂) / B_ρ`,
-- `Υ_{β₁} = ρ β₁ / B_ρ` and `Υ_{β₂} = (1 - ρ) β₂ / B_ρ`.
theorem pointElasticity_rho (hκ : 0 < κ) :
    pointElasticity (fun r => R0 β₁ β₂ κ r) ρ = ρ * (β₁ - β₂) / (ρ * β₁ + (1 - ρ) * β₂) := by
  rw [pointElasticity_eq_of_hasDerivAt (hasDerivAt_R0_rho β₁ β₂ κ ρ), R0]
  field_simp

theorem pointElasticity_beta₁ (hκ : 0 < κ) :
    pointElasticity (fun b => R0 b β₂ κ ρ) β₁ = ρ * β₁ / (ρ * β₁ + (1 - ρ) * β₂) := by
  rw [pointElasticity_eq_of_hasDerivAt (hasDerivAt_R0_beta₁ β₁ β₂ κ ρ), R0]
  field_simp

theorem pointElasticity_beta₂ (hκ : 0 < κ) :
    pointElasticity (fun b => R0 β₁ b κ ρ) β₂ = (1 - ρ) * β₂ / (ρ * β₁ + (1 - ρ) * β₂) := by
  rw [pointElasticity_eq_of_hasDerivAt (hasDerivAt_R0_beta₂ β₁ β₂ κ ρ), R0]
  field_simp

end Proofs

/-! ### The statement -/

/-- **Reproduction number of an SIR model with two behavioral susceptible classes.** Let
`0 < β₂ < β₁` be the transmission rates of the two susceptible classes, `p ∈ [0, 1]` the
probability that an infection is symptomatic, `γ ≥ 0` the rate at which asymptomatic cases
become symptomatic, `κ > 0` the recovery rate, `N > 0` the population size and `ρ ∈ (0, 1)`, and
let `field` be the vector field of the model on states `x = (S₁, S₂, I_s, I_a, R)`. Write
`B_ρ = ρ β₁ + (1 - ρ) β₂`, the new infections as
`ℱ = (p Λ (I_a + I_s), (1 - p) Λ (I_a + I_s))` with `Λ = β₁ S₁/N + β₂ S₂/N` (`newInfections`),
the other transfers as `𝒱 = (κ I_s - γ I_a, (γ + κ) I_a)` (`transfers`), and let
`F = [[p B_ρ, p B_ρ], [(1 - p) B_ρ, (1 - p) B_ρ]]` (`newInfectionMatrix`),
`V = [[κ, -γ], [0, γ + κ]]` (`transferMatrix`) and `R₀ = B_ρ / κ` (`R0`). Then:

1. the states with `field x = 0`, `R = 0`, `S₁ + S₂ + I_s + I_a + R = N`, `S₁ > 0` and `S₂ > 0`
   are exactly the disease-free equilibria `(r N, (1 - r) N, 0, 0, 0)` with `r ∈ (0, 1)`
   (`dfe`);
2. the infected components of `field` are `I_s' = ℱ₁ - 𝒱₁` and `I_a' = ℱ₂ - 𝒱₂`, and `F` and `V`
   are the Jacobians of `ℱ` and `𝒱` in `(I_s, I_a)` at `(ρ N, (1 - ρ) N, 0, 0, 0)`;
3. the basic reproduction number there, the spectral radius of the next-generation matrix
   `F V⁻¹` (`NextGenerationMatrix.R0`), is `R₀`;
4. the Jacobian of the linearized infected subsystem `(I_s, I_a)` at `(ρ N, (1 - ρ) N, 0, 0, 0)`
   is `F - V`; it is Hurwitz iff `B_ρ < κ`, which holds iff `R₀ < 1`, and it has an eigenvalue
   with positive real part iff `B_ρ > κ`;
5. if `β₂ ≥ κ`, `F - V` has an eigenvalue with positive real part; if `β₂ < min β₁ κ`, it is
   Hurwitz iff `ρ < (κ - β₂) / (β₁ - β₂)`; if `β₁ < κ`, it is Hurwitz;
6. the normalized sensitivity indices `Υ_ρ`, `Υ_{β₁}`, `Υ_{β₂}` of `R₀`, its point elasticities
   `(q / R₀) ∂R₀/∂q` in each parameter `q` with the others fixed (`pointElasticity`), satisfy
   `Υ_ρ < Υ_{β₁} < Υ_{β₂}` if `ρ < β₂ / (β₁ + β₂)`, `Υ_ρ < Υ_{β₂} < Υ_{β₁}` if
   `β₂ / (β₁ + β₂) < ρ < β₂ / β₁`, and `Υ_{β₂} < Υ_ρ < Υ_{β₁}` if `ρ > β₂ / β₁`.

Since `ρ ∈ (0, 1)` is arbitrary, the conditions of item 5 are for every `ρ ∈ (0, 1)`.

Source: Allen, Heller and Pons, Spora 8 (2022) 38–55, numbering as in arXiv:2207.08999v2: the
model (MA) and its disease-free equilibria (Section 2 and Section 2.1), the split into new
infections and transitions and Theorem 2.1 (Section 2.1), Theorems 2.2, 2.3 and 2.6, and the
sensitivity indices (2.2) with Theorem 2.7 (Section 2.2), which uses the index of Chitnis, Hyman
and Cushing, Bull. Math. Biol. 70 (2008) 1272–1296. The source states the threshold as
asymptotic stability of the disease-free equilibrium; it is stated here as linear stability of
the infected subsystem. The characterization in item 1 is original to this formalization. -/
theorem reproduction_number {β₁ β₂ p γ κ N ρ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (hγ : 0 ≤ γ) (hκ : 0 < κ) (hN : 0 < N) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (∀ x : Fin 5 → ℝ, (field β₁ β₂ p γ κ N x = 0 ∧ x 4 = 0 ∧ ∑ i, x i = N ∧ 0 < x 0 ∧ 0 < x 1) ↔
      ∃ r ∈ Ioo (0 : ℝ) 1, x = dfe r N) ∧
    (∀ x : Fin 5 → ℝ,
      field β₁ β₂ p γ κ N x 2 =
          newInfections β₁ β₂ p N x ![x 2, x 3] 0 - transfers γ κ ![x 2, x 3] 0 ∧
        field β₁ β₂ p γ κ N x 3 =
          newInfections β₁ β₂ p N x ![x 2, x 3] 1 - transfers γ κ ![x 2, x 3] 1) ∧
    HasFDerivAt (newInfections β₁ β₂ p N (dfe ρ N))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix β₁ β₂ p ρ))) 0 ∧
    HasFDerivAt (transfers γ κ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix γ κ))) 0 ∧
    NextGenerationMatrix.R0 (newInfectionMatrix β₁ β₂ p ρ) (transferMatrix γ κ) =
      R0 β₁ β₂ κ ρ ∧
    HasFDerivAt (fun y : Fin 2 → ℝ =>
        ![field β₁ β₂ p γ κ N ![ρ * N, (1 - ρ) * N, y 0, y 1, 0] 2,
          field β₁ β₂ p γ κ N ![ρ * N, (1 - ρ) * N, y 0, y 1, 0] 3])
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ))) 0 ∧
    ((newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ).IsHurwitz ↔
      ρ * β₁ + (1 - ρ) * β₂ < κ) ∧
    (ρ * β₁ + (1 - ρ) * β₂ < κ ↔ R0 β₁ β₂ κ ρ < 1) ∧
    ((∃ μ ∈ spectrum ℂ ((newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ).map
      (algebraMap ℝ ℂ)), 0 < μ.re) ↔ κ < ρ * β₁ + (1 - ρ) * β₂) ∧
    (κ ≤ β₂ → ∃ μ ∈ spectrum ℂ ((newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ).map
      (algebraMap ℝ ℂ)), 0 < μ.re) ∧
    (β₂ < min β₁ κ → ((newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ).IsHurwitz ↔
      ρ < (κ - β₂) / (β₁ - β₂))) ∧
    (β₁ < κ → (newInfectionMatrix β₁ β₂ p ρ - transferMatrix γ κ).IsHurwitz) ∧
    (ρ < β₂ / (β₁ + β₂) →
      pointElasticity (fun r => R0 β₁ β₂ κ r) ρ < pointElasticity (fun b => R0 b β₂ κ ρ) β₁ ∧
      pointElasticity (fun b => R0 b β₂ κ ρ) β₁ < pointElasticity (fun b => R0 β₁ b κ ρ) β₂) ∧
    (β₂ / (β₁ + β₂) < ρ → ρ < β₂ / β₁ →
      pointElasticity (fun r => R0 β₁ β₂ κ r) ρ < pointElasticity (fun b => R0 β₁ b κ ρ) β₂ ∧
      pointElasticity (fun b => R0 β₁ b κ ρ) β₂ < pointElasticity (fun b => R0 b β₂ κ ρ) β₁) ∧
    (β₂ / β₁ < ρ →
      pointElasticity (fun b => R0 β₁ b κ ρ) β₂ < pointElasticity (fun r => R0 β₁ β₂ κ r) ρ ∧
      pointElasticity (fun r => R0 β₁ β₂ κ r) ρ < pointElasticity (fun b => R0 b β₂ κ ρ) β₁) := by
  have hβ₁ : 0 < β₁ := hβ₂.trans hβ
  have hB : 0 < ρ * β₁ + (1 - ρ) * β₂ := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hd : 0 < β₁ - β₂ := sub_pos.2 hβ
  have hHur := isHurwitz_iff (β₁ := β₁) (β₂ := β₂) (ρ := ρ) hp₀ hp₁ hγ hκ hB.le
  have hRe := exists_re_pos_iff (β₁ := β₁) (β₂ := β₂) (ρ := ρ) hp₀ hp₁ hγ hκ hB.le
  rw [pointElasticity_rho hκ, pointElasticity_beta₁ hκ, pointElasticity_beta₂ hκ]
  refine ⟨eq_dfe_iff hγ hκ hN, field_infected β₁ β₂ p γ κ N,
    hasFDerivAt_newInfections hN.ne' β₁ β₂ p ρ, hasFDerivAt_transfers γ κ,
    R0_eq hγ hκ hB.le p, hasFDerivAt_infected hN.ne' β₁ β₂ p γ κ ρ, hHur,
    by rw [R0, div_lt_one hκ], hRe, fun h => hRe.2 (by nlinarith), fun h => ?_,
    fun h => hHur.2 (by nlinarith), fun h => ?_, fun h₁ h₂ => ?_, fun h => ?_⟩
  · rw [hHur, lt_div_iff₀ hd]
    constructor <;> intro h' <;> linarith
  · rw [lt_div_iff₀ (by linarith)] at h
    constructor
    · rw [div_lt_div_iff_of_pos_right hB]
      nlinarith
    · rw [div_lt_div_iff_of_pos_right hB]
      linarith
  · rw [div_lt_iff₀ (by linarith)] at h₁
    rw [lt_div_iff₀ hβ₁] at h₂
    constructor
    · rw [div_lt_div_iff_of_pos_right hB]
      linarith
    · rw [div_lt_div_iff_of_pos_right hB]
      linarith
  · rw [div_lt_iff₀ hβ₁] at h
    constructor
    · rw [div_lt_div_iff_of_pos_right hB]
      linarith
    · rw [div_lt_div_iff_of_pos_right hB]
      nlinarith

end Domains.Biology.Epidemiology.BehavioralSusceptibilitySIR
