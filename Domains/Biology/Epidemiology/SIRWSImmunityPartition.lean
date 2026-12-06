/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Algebra.Polynomial.CubicHopf
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Order.LocalExtr
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Endemic equilibrium and stability of the SIRWS model with an asymmetric immunity partition

Opoku-Sarkodie, Bartha, Polner and Röst study an SIRWS model in which recovered individuals pass
from full immunity `R` to waning immunity `W` and then back to the susceptible class `S`, and in
which exposure to infection boosts a `W` individual back to `R`. In a normalized population
(`S + I + R + W = 1`) with birth and death rate `μ`, transmission rate `β` and recovery rate `γ`,
the total immune period `1 / κ` is split into a full-immunity period `1 / (α κ)` and a waning period
`1 / (ω κ)` with `α > 1` and `ω = α / (α - 1)` (`omega`), so that `1 / (α κ) + 1 / (ω κ) = 1 / κ`,
and boosting moves `W` to `R` at rate `ν β I`:

  `S' = -β I S + ω κ W + μ (1 - S)`,   `I' = β I S - (γ + μ) I`,
  `R' = γ I - α κ R + ν β I W - μ R`,   `W' = α κ R - ω κ W - ν β I W - μ W`.

The source eliminates `W = 1 - S - I - R` (Section 2, system (3)); `vectorField p` is the
right-hand side of the reduced system for `(S, I, R)`, on states `x : Fin 3 → ℝ` with `x 0 = S`,
`x 1 = I` and `x 2 = R`. The basic reproduction number is `R₀ = β / (γ + μ)` (`R0`); for admissible
parameters it is the spectral radius of the next-generation matrix of the model
(`nextGenerationMatrix_R0_eq`).

**Stability.** The source calls an equilibrium locally asymptotically stable when every eigenvalue
of the Jacobian matrix there has negative real part (Section 2.2), and it calls the disease-free
equilibrium unstable when an eigenvalue there has positive real part (Section 2.1); these are
`IsLinearlyStable` and `IsLinearlyUnstable`, on the matrix of the derivative of `vectorField p`
(`linearization`). Every solution defined on `[0, ∞)` that starts close enough to a linearly stable
equilibrium converges to it exponentially, by Lyapunov's indirect method
(`IsLinearlyStable.exists_decay`).

**Results.** For admissible parameters (`β, γ, μ, κ, ν > 0` and `α > 1`),
`equilibria_and_routhHurwitz_stability` states the source's results of Section 2: the
disease-free equilibrium `(1, 0, 0)` is the only equilibrium with `I = 0` and, for `R₀ ≤ 1`, the
only one in the feasible region; for `R₀ > 1` the endemic equilibrium `endemicEquilibrium p` is the
only other one there, and it is positive. The disease-free equilibrium is linearly stable for
`R₀ < 1` and linearly unstable for `R₀ > 1`, and as `β` increases through `γ + μ` the branch of
endemic equilibria passes through it, from an unstable equilibrium with `I < 0` to a positive,
linearly stable one: a transcritical bifurcation of forward type, which the source proves with the
criterion of Castillo-Chavez and Song (Theorem 2.1). For `R₀ > 1` the characteristic polynomial
`λ³ + a₁ λ² + a₂ λ + a₃` of the linearization at the endemic equilibrium has positive coefficients,
the equilibrium is linearly stable iff `y = a₁ a₂ - a₃ > 0` (`stabilityFunction`), linearly
unstable if `y < 0`, and where `y = 0` the eigenvalues are `-a₁` and the simple pair `±i√a₂`.
As a function of `α`, `y` depends on `α` only through `η = κ (α + ω) = κ α² / (α - 1) ≥ 4 κ`, so
swapping the full and waning immunity periods (`α ↦ α / (α - 1)`) changes neither the
characteristic polynomial nor `y` (Section 2.2.1). For `R₀ > 1`, `α = 2` is a strict local
extremum of `y`; the source's Section 2.2.1 shows that it is a local extremum.

## Main results

* `equilibria_and_routhHurwitz_stability`: the equilibria, the forward bifurcation at `R₀ = 1`,
  the Routh–Hurwitz criterion at the endemic equilibrium and the symmetry of the immunity partition.

## References

* R. Opoku-Sarkodie, F. A. Bartha, M. Polner and G. Röst, *Dynamics of an SIRWS model with waning
  of immunity and varying immune boosting period*, Journal of Biological Dynamics 16 (2022)
  596–618, <https://doi.org/10.1080/17513758.2022.2109766> (Section 2, Theorem 2.1 and
  Appendices A.1–A.3); preprint arXiv:2201.07137.
* C. Castillo-Chavez and B. Song, *Dynamical models of tuberculosis and their applications*,
  Mathematical Biosciences and Engineering 1 (2004) 361–404, Theorem 4.1 (the source's criterion for
  the forward bifurcation).
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

namespace Domains.Biology.Epidemiology.SIRWSImmunityPartition

/-! ### The model -/

-- The parameters of the SIRWS model with an asymmetric immunity partition: `β` is the
-- transmission rate, `γ` the recovery rate, `μ` the birth and death rate, `1 / κ` the total
-- immune period, `1 / (α κ)` the full-immunity period and `ν` the boosting coefficient: a person
-- with waning immunity is boosted back to full immunity at rate `ν β I`. The waning period is
-- `1 / (ω κ)` with `ω = α / (α - 1)` (`omega`).
structure Params where
  β : ℝ  -- the transmission rate
  γ : ℝ  -- the recovery rate
  μ : ℝ  -- the birth and death rate
  κ : ℝ  -- the waning rate: the total immune period is `1 / κ`
  α : ℝ  -- the full-immunity rate is `α κ`
  ν : ℝ  -- the boosting coefficient

-- Admissible parameters: the rates `β, γ, μ, κ` and the boosting coefficient `ν` are positive, and
-- `α > 1`, as in the source (`α > 1` in Section 1.1, `ν > 0` in Section 2.2).
structure Params.Admissible (p : Params) : Prop where
  β_pos : 0 < p.β
  γ_pos : 0 < p.γ
  μ_pos : 0 < p.μ
  κ_pos : 0 < p.κ
  one_lt_α : 1 < p.α
  ν_pos : 0 < p.ν

-- The waning factor `ω = α / (α - 1)`. For admissible parameters `ω > 1` (`one_lt_omega`), and
-- the waning period `1 / (ω κ)` and the full-immunity period `1 / (α κ)` add up to the total
-- immune period `1 / κ` (`inv_add_inv_omega`), the source's Eq. (2).
noncomputable def omega (p : Params) : ℝ := p.α / (p.α - 1)

-- The vector field of the reduced SIRWS model: at the state `x` with `x 0 = S`, `x 1 = I`,
-- `x 2 = R`, and with `W = 1 - S - I - R` and `ω = omega p`, the right-hand side of
-- `S' = -β I S + ω κ W + μ (1 - S)`, `I' = β I S - (γ + μ) I` and
-- `R' = γ I - α κ R + ν β I W - μ R`, the source's system (3).
noncomputable def vectorField (p : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-p.β * x 1 * x 0 + omega p * p.κ * (1 - x 0 - x 1 - x 2) + p.μ * (1 - x 0),
    p.β * x 1 * x 0 - (p.γ + p.μ) * x 1,
    p.γ * x 1 - p.α * p.κ * x 2 + p.ν * p.β * x 1 * (1 - x 0 - x 1 - x 2) - p.μ * x 2]

-- The basic reproduction number `R₀ = β / (γ + μ)`. For admissible parameters it is the spectral
-- radius of the next-generation matrix `F V⁻¹` with `F = (β)` and `V = (γ + μ)`
-- (`nextGenerationMatrix_R0_eq`).
noncomputable def R0 (p : Params) : ℝ := p.β / (p.γ + p.μ)

-- The source's constants `c₁ = μ (β - (γ + μ))`, `c₂ = (γ + μ) (α κ + ω κ) + μ (γ + μ) + α ω κ²`
-- and `c₃ = 4 γ (β - (γ + μ)) α ω κ²`.
def c₁ (p : Params) : ℝ := p.μ * (p.β - (p.γ + p.μ))

noncomputable def c₂ (p : Params) : ℝ :=
  (p.γ + p.μ) * (p.α * p.κ + omega p * p.κ) + p.μ * (p.γ + p.μ) + p.α * omega p * p.κ ^ 2

noncomputable def c₃ (p : Params) : ℝ := 4 * p.γ * (p.β - (p.γ + p.μ)) * p.α * omega p * p.κ ^ 2

-- The infected component `I* = (√((c₁ ν + c₂)² + c₃ ν) + c₁ ν - c₂) / (2 β ν (γ + μ))` of the
-- endemic equilibrium (the source's Eq. (7), with the sign `+`).
noncomputable def endemicInfected (p : Params) : ℝ :=
  (√((c₁ p * p.ν + c₂ p) ^ 2 + c₃ p * p.ν) + c₁ p * p.ν - c₂ p) / (2 * p.β * p.ν * (p.γ + p.μ))

-- The endemic equilibrium: the state `(S*, I*, R*)` with `S* = (γ + μ) / β`,
-- `I* = endemicInfected p` and `R* = ((ω κ + μ) (1 - S*) - (γ + μ + ω κ) I*) / (ω κ)`, as in the
-- source's Eqs. (5), (7) and (4a). In Lean the square root of a negative number is `0`.
noncomputable def endemicEquilibrium (p : Params) : Fin 3 → ℝ :=
  ![(p.γ + p.μ) / p.β, endemicInfected p,
    ((omega p * p.κ + p.μ) * (1 - (p.γ + p.μ) / p.β) -
      (p.γ + p.μ + omega p * p.κ) * endemicInfected p) / (omega p * p.κ)]

-- The linearization of the reduced model at `x`: the matrix of the derivative of `vectorField p`.
noncomputable def linearization (p : Params) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (vectorField p) x : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)

-- Linear stability of a state: every complex eigenvalue of the linearization of `vectorField p` at
-- `x`, the matrix of its derivative there, has negative real part. The source calls an
-- equilibrium with this property locally asymptotically stable (Section 2.2).
def IsLinearlyStable (p : Params) (x : Fin 3 → ℝ) : Prop := (linearization p x).IsHurwitz

-- Linear instability of a state: some complex eigenvalue of the linearization of `vectorField p`
-- at `x` has positive real part. The source calls the disease-free equilibrium unstable when it has
-- such an eigenvalue (Section 2.1).
def IsLinearlyUnstable (p : Params) (x : Fin 3 → ℝ) : Prop :=
  ∃ z ∈ spectrum ℂ ((linearization p x).map (algebraMap ℝ ℂ)), 0 < z.re

-- The Routh–Hurwitz function `y = a₁ a₂ - a₃`, where `λ³ + a₁ λ² + a₂ λ + a₃` is the
-- characteristic polynomial of the linearization of `vectorField p` at `endemicEquilibrium p`. For
-- admissible parameters with `R₀ > 1`, where the source defines `y_ν(α)` (Eq. (11)), it is that
-- function of `α`, with the other parameters fixed.
noncomputable def stabilityFunction (p : Params) : ℝ :=
  (linearization p (endemicEquilibrium p)).charpoly.coeff 2 *
      (linearization p (endemicEquilibrium p)).charpoly.coeff 1 -
    (linearization p (endemicEquilibrium p)).charpoly.coeff 0

/-! ### Elementary facts -/

-- For admissible parameters, the admissibility hypotheses, unpacked for `positivity` and
-- `linarith`.
lemma Params.Admissible.facts {p : Params} (hp : p.Admissible) :
    0 < p.β ∧ 0 < p.γ ∧ 0 < p.μ ∧ 0 < p.κ ∧ 1 < p.α ∧ 0 < p.ν :=
  ⟨hp.β_pos, hp.γ_pos, hp.μ_pos, hp.κ_pos, hp.one_lt_α, hp.ν_pos⟩

-- For admissible parameters, `ω > 1`.
lemma one_lt_omega {p : Params} (hp : p.Admissible) : 1 < omega p := by
  have h := hp.one_lt_α
  rw [omega, one_lt_div (by linarith)]
  linarith

-- For admissible parameters, `ω > 0`.
lemma omega_pos {p : Params} (hp : p.Admissible) : 0 < omega p := one_pos.trans (one_lt_omega hp)

-- For admissible parameters, `1 / (α κ) + 1 / (ω κ) = 1 / κ`.
lemma inv_add_inv_omega {p : Params} (hp : p.Admissible) :
    1 / (p.α * p.κ) + 1 / (omega p * p.κ) = 1 / p.κ := by
  have h := hp.one_lt_α
  have hκ := hp.κ_pos
  have h1 : p.α - 1 ≠ 0 := by linarith
  rw [omega]
  field_simp
  ring

-- For admissible parameters, `α ω = α + ω`.
lemma alpha_mul_omega {p : Params} (hp : p.Admissible) : p.α * omega p = p.α + omega p := by
  have h1 : p.α - 1 ≠ 0 := by linarith [hp.one_lt_α]
  rw [omega]
  field_simp
  ring

-- The sum of the three components is `-(α κ R - ω κ W - ν β I W - μ W)` with
-- `W = 1 - S - I - R`: minus the right-hand side of the `W` equation.
lemma sum_vectorField (p : Params) (x : Fin 3 → ℝ) :
    vectorField p x 0 + vectorField p x 1 + vectorField p x 2 =
      -(p.α * p.κ * x 2 - omega p * p.κ * (1 - x 0 - x 1 - x 2) -
        p.ν * p.β * x 1 * (1 - x 0 - x 1 - x 2) - p.μ * (1 - x 0 - x 1 - x 2)) := by
  simp [vectorField]
  ring

-- For admissible parameters, `R₀` is the spectral radius of the next-generation matrix `F V⁻¹`,
-- `F = (β)`, `V = (γ + μ)`.
lemma nextGenerationMatrix_R0_eq {p : Params} (hp : p.Admissible) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (p.β • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((p.γ + p.μ) • 1) = R0 p :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg hp.β_pos.le
    (add_pos hp.γ_pos hp.μ_pos)

-- For admissible parameters, `R₀ < 1`, `R₀ > 1` and `R₀ ≤ 1` in terms of `β` (these three lemmas).
lemma R0_lt_one_iff {p : Params} (hp : p.Admissible) : R0 p < 1 ↔ p.β < p.γ + p.μ := by
  rw [R0, div_lt_one (add_pos hp.γ_pos hp.μ_pos)]

lemma one_lt_R0_iff {p : Params} (hp : p.Admissible) : 1 < R0 p ↔ p.γ + p.μ < p.β := by
  rw [R0, one_lt_div (add_pos hp.γ_pos hp.μ_pos)]

lemma R0_le_one_iff {p : Params} (hp : p.Admissible) : R0 p ≤ 1 ↔ p.β ≤ p.γ + p.μ := by
  rw [R0, div_le_one (add_pos hp.γ_pos hp.μ_pos)]

/-! ### The linearization -/

-- The source's Jacobian matrix (9) of the reduced model at `x = (S, I, R)`.
noncomputable def jacobian (p : Params) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(p.β * x 1) - omega p * p.κ - p.μ, -(p.β * x 0) - omega p * p.κ, -(omega p * p.κ);
    p.β * x 1, p.β * x 0 - (p.γ + p.μ), 0;
    -(p.ν * p.β * x 1), p.γ + p.ν * p.β * (1 - x 0 - x 1 - x 2) - p.ν * p.β * x 1,
      -(p.α * p.κ) - p.ν * p.β * x 1 - p.μ]

-- The derivative of `vectorField p` at every state.
theorem hasFDerivAt_vectorField (p : Params) (x : Fin 3 → ℝ) :
    HasFDerivAt (vectorField p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian p x)))
      x := by
  have hπ : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have hW := (((hπ 0).const_sub 1).fun_sub (hπ 1)).fun_sub (hπ 2)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := ((((hπ 1).const_mul (-p.β)).fun_mul (hπ 0)).fun_add
      (hW.const_mul (omega p * p.κ))).fun_add (((hπ 0).const_sub 1).const_mul p.μ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · have h := (((hπ 1).const_mul p.β).fun_mul (hπ 0)).fun_sub ((hπ 1).const_mul (p.γ + p.μ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · have h := ((((hπ 1).const_mul p.γ).fun_sub ((hπ 2).const_mul (p.α * p.κ))).fun_add
      (((hπ 1).const_mul (p.ν * p.β)).fun_mul hW)).fun_sub ((hπ 2).const_mul p.μ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring

-- The linearization is the source's Jacobian matrix.
lemma linearization_eq (p : Params) (x : Fin 3 → ℝ) : linearization p x = jacobian p x := by
  rw [linearization, (hasFDerivAt_vectorField p x).fderiv, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin']

-- The characteristic polynomial of a `3 × 3` matrix with zero entry `(1, 2)`.
private lemma charpoly_of_shape (M : Matrix (Fin 3) (Fin 3) ℝ) (h12 : M 1 2 = 0) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) * (X - C (M 2 2)) -
      C (M 0 1) * C (M 1 0) * (X - C (M 2 2)) - C (M 0 2) * C (M 1 0) * C (M 2 1) -
      C (M 0 2) * C (M 2 0) * (X - C (M 1 1)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [h12]
  ring

-- The complex eigenvalues of a real `3 × 3` matrix whose characteristic polynomial is
-- `X³ + a₁ X² + a₂ X + a₃` are the roots of that cubic.
private lemma mem_spectrum_iff_of_charpoly {M : Matrix (Fin 3) (Fin 3) ℝ} {a₁ a₂ a₃ : ℝ}
    (h : M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, h]
  simp [IsRoot]

/-! ### Equilibria -/

-- The disease-free state `(1, 0, 0)` is an equilibrium.
lemma vectorField_diseaseFree (p : Params) : vectorField p ![1, 0, 0] = 0 := by
  funext i
  fin_cases i <;> simp [vectorField]

-- The equilibrium equations, component by component.
lemma vectorField_eq_zero_iff (p : Params) (x : Fin 3 → ℝ) :
    vectorField p x = 0 ↔
      -p.β * x 1 * x 0 + omega p * p.κ * (1 - x 0 - x 1 - x 2) + p.μ * (1 - x 0) = 0 ∧
      p.β * x 1 * x 0 - (p.γ + p.μ) * x 1 = 0 ∧
      p.γ * x 1 - p.α * p.κ * x 2 + p.ν * p.β * x 1 * (1 - x 0 - x 1 - x 2) - p.μ * x 2 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [vectorField] using congrFun h 0, by simpa [vectorField] using congrFun h 1,
      by simpa [vectorField] using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · simpa [vectorField] using h0
    · simpa [vectorField] using h1
    · simpa [vectorField] using h2

-- For admissible parameters, an equilibrium with `I = 0` is `(1, 0, 0)`.
lemma eq_diseaseFree_of_infected_eq_zero {p : Params} (hp : p.Admissible) {x : Fin 3 → ℝ}
    (hx : vectorField p x = 0) (hI : x 1 = 0) : x = ![1, 0, 0] := by
  obtain ⟨h0, -, h2⟩ := (vectorField_eq_zero_iff p x).1 hx
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  rw [hI] at h0 h2
  have hR : x 2 = 0 := by
    have h : (p.α * p.κ + p.μ) * x 2 = 0 := by linear_combination -h2
    have hpos : 0 < p.α * p.κ + p.μ := by positivity
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h
  rw [hR] at h0
  have hS : x 0 = 1 := by
    have h : (omega p * p.κ + p.μ) * (1 - x 0) = 0 := by linear_combination h0
    have hpos : 0 < omega p * p.κ + p.μ := by positivity
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  funext i
  fin_cases i <;> simp [hS, hI, hR]

-- The coefficients of the quadratic `A I² + B I + C` that, for admissible parameters, `ω κ` times
-- the `R` equation becomes once `S = (γ + μ) / β` and `R` solves the `S` equation
-- (`vectorField_recoveredOf`), and its discriminant.
private noncomputable def quadA (p : Params) : ℝ := p.β * p.ν * (p.γ + p.μ)

private noncomputable def quadB (p : Params) : ℝ := c₂ p - c₁ p * p.ν

private noncomputable def quadC (p : Params) : ℝ :=
  -((p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * (p.β - (p.γ + p.μ)) / p.β)

private noncomputable def disc (p : Params) : ℝ := (c₁ p * p.ν + c₂ p) ^ 2 + c₃ p * p.ν

-- For admissible parameters, the value of `R` at which the `S` equation vanishes, for
-- `S = (γ + μ) / β` (`vectorField_recoveredOf`).
private noncomputable def recoveredOf (p : Params) (I : ℝ) : ℝ :=
  ((omega p * p.κ + p.μ) * (1 - (p.γ + p.μ) / p.β) - (p.γ + p.μ + omega p * p.κ) * I) /
    (omega p * p.κ)

private lemma endemicEquilibrium_eq (p : Params) :
    endemicEquilibrium p = ![(p.γ + p.μ) / p.β, endemicInfected p,
      recoveredOf p (endemicInfected p)] := rfl

private lemma quadA_pos {p : Params} (hp : p.Admissible) : 0 < quadA p := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  unfold quadA
  positivity

private lemma c₂_pos {p : Params} (hp : p.Admissible) : 0 < c₂ p := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  unfold c₂
  positivity

-- For admissible parameters, the discriminant `(c₁ ν + c₂)² + c₃ ν` is `B² - 4 A C`.
private lemma disc_eq {p : Params} (hp : p.Admissible) :
    disc p = quadB p ^ 2 - 4 * quadA p * quadC p := by
  have hβ := hp.β_pos.ne'
  unfold disc quadB quadA quadC c₁ c₂ c₃
  field_simp
  ring

private lemma endemicInfected_eq (p : Params) :
    endemicInfected p = (-quadB p + √(disc p)) / (2 * quadA p) := by
  unfold endemicInfected quadB quadA disc
  ring

-- For `a ≠ 0` and `s² = b² - 4 a c`, `(-b + s) / (2 a)` is a root of `a x² + b x + c`.
private lemma quadratic_root {a b c s : ℝ} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 4 * a * c) :
    a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c = 0 := by
  have h : a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c =
      (s ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
    field_simp
    ring
  rw [h, hs, sub_self, zero_div]

-- For admissible parameters, at `S = (γ + μ) / β` and `R = recoveredOf p I` the `S` and `I`
-- equations hold, and `ω κ` times the `R` component is `A I² + B I + C`.
private lemma vectorField_recoveredOf {p : Params} (hp : p.Admissible) (I : ℝ) :
    vectorField p ![(p.γ + p.μ) / p.β, I, recoveredOf p I] 0 = 0 ∧
    vectorField p ![(p.γ + p.μ) / p.β, I, recoveredOf p I] 1 = 0 ∧
    omega p * p.κ * vectorField p ![(p.γ + p.μ) / p.β, I, recoveredOf p I] 2 =
      quadA p * I ^ 2 + quadB p * I + quadC p := by
  have hβ := hp.β_pos.ne'
  have hω := (omega_pos hp).ne'
  have hκ := hp.κ_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [vectorField, recoveredOf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · simp only [vectorField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · simp only [vectorField, recoveredOf, quadA, quadB, quadC, c₁, c₂, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring

-- For admissible parameters, an equilibrium with `I ≠ 0` has `S = (γ + μ) / β`,
-- `R = recoveredOf p I`, and `I` solves the quadratic.
private lemma equilibrium_of_infected_ne_zero {p : Params} (hp : p.Admissible) {x : Fin 3 → ℝ}
    (hx : vectorField p x = 0) (hI : x 1 ≠ 0) :
    x = ![(p.γ + p.μ) / p.β, x 1, recoveredOf p (x 1)] ∧
      quadA p * x 1 ^ 2 + quadB p * x 1 + quadC p = 0 := by
  obtain ⟨h0, h1, h2⟩ := (vectorField_eq_zero_iff p x).1 hx
  have hβ := hp.β_pos.ne'
  have hωκ : omega p * p.κ ≠ 0 := (mul_pos (omega_pos hp) hp.κ_pos).ne'
  have hβx0 : p.β * x 0 - (p.γ + p.μ) = 0 := by
    have h : x 1 * (p.β * x 0 - (p.γ + p.μ)) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h).resolve_left hI
  have hS : x 0 = (p.γ + p.μ) / p.β := by
    rw [eq_div_iff hβ]
    linear_combination hβx0
  have hR : x 2 = recoveredOf p (x 1) := by
    rw [recoveredOf, eq_div_iff hωκ, ← hS]
    linear_combination -h0 - x 1 * hβx0
  have hx' : x = ![(p.γ + p.μ) / p.β, x 1, recoveredOf p (x 1)] := by
    funext i
    fin_cases i
    · exact hS
    · rfl
    · exact hR
  refine ⟨hx', ?_⟩
  have h := (vectorField_recoveredOf hp (x 1)).2.2
  rw [← hx', hx, Pi.zero_apply, mul_zero] at h
  exact h.symm

-- For admissible parameters with `R₀ > 1`, `C < 0`.
private lemma quadC_neg {p : Params} (hp : p.Admissible) (h : 1 < R0 p) : quadC p < 0 := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  have hd : 0 < p.β - (p.γ + p.μ) := by linarith [(one_lt_R0_iff hp).1 h]
  unfold quadC
  have : 0 < (p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * (p.β - (p.γ + p.μ)) / p.β := by
    positivity
  linarith

-- For admissible parameters with `R₀ ≤ 1`, `B > 0` and `C ≥ 0` (these two lemmas).
private lemma quadB_pos_of_R0_le_one {p : Params} (hp : p.Admissible) (h : R0 p ≤ 1) :
    0 < quadB p := by
  have hd : p.β - (p.γ + p.μ) ≤ 0 := by linarith [(R0_le_one_iff hp).1 h]
  have hc₁ : c₁ p * p.ν ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hp.μ_pos.le hd) hp.ν_pos.le
  unfold quadB
  linarith [c₂_pos hp]

private lemma quadC_nonneg_of_R0_le_one {p : Params} (hp : p.Admissible) (h : R0 p ≤ 1) :
    0 ≤ quadC p := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  have hd : 0 ≤ (p.γ + p.μ) - p.β := by linarith [(R0_le_one_iff hp).1 h]
  unfold quadC
  have : 0 ≤ (p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * ((p.γ + p.μ) - p.β) / p.β := by
    positivity
  have e : -((p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * (p.β - (p.γ + p.μ)) / p.β) =
      (p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * ((p.γ + p.μ) - p.β) / p.β := by ring
  rw [e]
  exact this

-- For admissible parameters with `R₀ > 1`, `C < 0`, so the discriminant exceeds `B²` and
-- `√disc > |B|`.
private lemma abs_quadB_lt_sqrt_disc {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    |quadB p| < √(disc p) := by
  have hlt : quadB p ^ 2 < disc p := by
    rw [disc_eq hp]
    nlinarith [quadA_pos hp, quadC_neg hp h]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

private lemma disc_nonneg_of_one_le_R0 {p : Params} (hp : p.Admissible) (h : 1 ≤ R0 p) :
    0 ≤ disc p := by
  have hd : 0 ≤ p.β - (p.γ + p.μ) := by
    have := (one_le_div (add_pos hp.γ_pos hp.μ_pos)).1 h
    linarith
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  unfold disc c₃
  positivity

-- For admissible parameters with `disc ≥ 0`, `I*` is a root of the quadratic.
private lemma quad_endemicInfected {p : Params} (hp : p.Admissible) (hd : 0 ≤ disc p) :
    quadA p * endemicInfected p ^ 2 + quadB p * endemicInfected p + quadC p = 0 := by
  rw [endemicInfected_eq]
  exact quadratic_root (quadA_pos hp).ne' (by rw [Real.sq_sqrt hd, disc_eq hp])

-- For admissible parameters with `disc ≥ 0`, the endemic equilibrium is an equilibrium.
private lemma vectorField_endemicEquilibrium_of_disc {p : Params} (hp : p.Admissible)
    (hd : 0 ≤ disc p) : vectorField p (endemicEquilibrium p) = 0 := by
  obtain ⟨h0, h1, h2⟩ := vectorField_recoveredOf hp (endemicInfected p)
  have hωκ : omega p * p.κ ≠ 0 := (mul_pos (omega_pos hp) hp.κ_pos).ne'
  have hq := quad_endemicInfected hp hd
  rw [endemicEquilibrium_eq]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · rw [hq] at h2
    exact (mul_eq_zero.1 h2).resolve_left hωκ

-- For admissible parameters, at an equilibrium with `I > 0`, `W = 1 - S - I - R` and `R` are
-- positive:
-- `W ((α κ + μ) (ω κ + μ) + μ ν β I) = α κ γ I` and `α κ R = (ω κ + μ + ν β I) W`.
private lemma recovered_pos_and_waning_pos {p : Params} (hp : p.Admissible) {x : Fin 3 → ℝ}
    (hx : vectorField p x = 0) (hI : 0 < x 1) : 0 < x 2 ∧ 0 < 1 - x 0 - x 1 - x 2 := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  obtain ⟨h0, h1, h2⟩ := (vectorField_eq_zero_iff p x).1 hx
  have hsum := sum_vectorField p x
  rw [hx] at hsum
  simp only [Pi.zero_apply, add_zero] at hsum
  have hs' : p.α * p.κ * x 2 - (omega p * p.κ + p.ν * p.β * x 1 + p.μ) * (1 - x 0 - x 1 - x 2) =
      0 := by linear_combination hsum
  have eqW : (1 - x 0 - x 1 - x 2) * ((p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) +
      p.μ * p.ν * p.β * x 1) = p.α * p.κ * p.γ * x 1 := by
    linear_combination (-(p.α * p.κ + p.μ)) * hs' - p.α * p.κ * h2
  have hW : 0 < 1 - x 0 - x 1 - x 2 := by
    have hrhs : 0 < p.α * p.κ * p.γ * x 1 := by positivity
    have hfac : 0 < (p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) + p.μ * p.ν * p.β * x 1 := by
      positivity
    rw [← eqW] at hrhs
    exact pos_of_mul_pos_left hrhs hfac.le
  have eqR : p.α * p.κ * x 2 = (omega p * p.κ + p.μ + p.ν * p.β * x 1) * (1 - x 0 - x 1 - x 2) := by
    linear_combination hs'
  have hR : 0 < x 2 := by
    have : 0 < p.α * p.κ * x 2 := by rw [eqR]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  exact ⟨hR, hW⟩

/-! ### Linear stability of the disease-free equilibrium -/

-- The characteristic polynomial at the disease-free equilibrium is
-- `(λ - (β - (γ + μ))) (λ + ω κ + μ) (λ + α κ + μ)`.
private lemma charpoly_diseaseFree (p : Params) :
    (linearization p ![1, 0, 0]).charpoly = (X - C (p.β - (p.γ + p.μ))) *
      (X - C (-(omega p * p.κ + p.μ))) * (X - C (-(p.α * p.κ + p.μ))) := by
  rw [linearization_eq, charpoly_of_shape _ (by simp [jacobian])]
  simp [jacobian]
  ring

-- Its eigenvalues are `β - (γ + μ)`, `-(ω κ + μ)` and `-(α κ + μ)`.
private lemma mem_spectrum_diseaseFree (p : Params) (z : ℂ) :
    z ∈ spectrum ℂ ((linearization p ![1, 0, 0]).map (algebraMap ℝ ℂ)) ↔
      z = ((p.β - (p.γ + p.μ) : ℝ) : ℂ) ∨ z = ((-(omega p * p.κ + p.μ) : ℝ) : ℂ) ∨
        z = ((-(p.α * p.κ + p.μ) : ℝ) : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, charpoly_diseaseFree]
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, IsRoot.def, eval_mul,
    eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, or_assoc]
  rfl

-- For admissible parameters with `R₀ < 1`, the disease-free equilibrium is linearly stable.
lemma isLinearlyStable_diseaseFree {p : Params} (hp : p.Admissible) (h : R0 p < 1) :
    IsLinearlyStable p ![1, 0, 0] := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  have hlt := (R0_lt_one_iff hp).1 h
  intro z hz
  rcases (mem_spectrum_diseaseFree p z).1 hz with rfl | rfl | rfl
  · simp only [Complex.ofReal_re]
    linarith
  · simp only [Complex.ofReal_re]
    have : 0 < omega p * p.κ + p.μ := by positivity
    linarith
  · simp only [Complex.ofReal_re]
    have : 0 < p.α * p.κ + p.μ := by positivity
    linarith

-- For admissible parameters with `R₀ > 1`, the disease-free equilibrium is linearly unstable.
lemma isLinearlyUnstable_diseaseFree {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    IsLinearlyUnstable p ![1, 0, 0] :=
  ⟨((p.β - (p.γ + p.μ) : ℝ) : ℂ), (mem_spectrum_diseaseFree p _).2 (Or.inl rfl), by
    simp only [Complex.ofReal_re]
    linarith [(one_lt_R0_iff hp).1 h]⟩

/-! ### The characteristic polynomial at the endemic equilibrium -/

-- The waning component `W* = 1 - S* - I* - R*` of the endemic equilibrium.
noncomputable def endemicWaning (p : Params) : ℝ :=
  1 - endemicEquilibrium p 0 - endemicEquilibrium p 1 - endemicEquilibrium p 2

-- The source's coefficients `a₁, a₂, a₃` (Eq. (10)), with `I = I*` and `W = W*`; for admissible
-- parameters they are the coefficients of the characteristic polynomial at the endemic equilibrium
-- (`charpoly_linearization_endemicEquilibrium`).
noncomputable def charCoeff₁ (p : Params) : ℝ :=
  p.β * endemicInfected p * (1 + p.ν) + (p.α * p.κ + omega p * p.κ + 2 * p.μ)

noncomputable def charCoeff₂ (p : Params) : ℝ :=
  p.β * endemicInfected p * ((p.α * p.κ + omega p * p.κ + 2 * p.μ) + p.γ +
    p.β * p.ν * endemicInfected p + p.μ * p.ν) + (omega p * p.κ + p.μ) * (p.α * p.κ + p.μ)

noncomputable def charCoeff₃ (p : Params) : ℝ :=
  p.β * endemicInfected p * ((omega p * p.κ + p.μ) * (p.α * p.κ + p.μ) +
    (p.γ + p.μ) * p.β * p.ν * endemicInfected p + p.γ * (p.α * p.κ + omega p * p.κ + p.μ) +
    omega p * p.κ * p.β * p.ν * endemicWaning p)

-- For admissible parameters, the characteristic polynomial of the linearization at the endemic
-- equilibrium is `λ³ + a₁ λ² + a₂ λ + a₃`.
lemma charpoly_linearization_endemicEquilibrium {p : Params} (hp : p.Admissible) :
    (linearization p (endemicEquilibrium p)).charpoly =
      X ^ 3 + C (charCoeff₁ p) * X ^ 2 + C (charCoeff₂ p) * X + C (charCoeff₃ p) := by
  have hβ := hp.β_pos.ne'
  set ξ := endemicEquilibrium p with hξ
  have hS : ξ 0 = (p.γ + p.μ) / p.β := rfl
  have hI : ξ 1 = endemicInfected p := rfl
  set J := jacobian p ξ with hJ
  have j00 : J 0 0 = -(p.β * ξ 1) - omega p * p.κ - p.μ := rfl
  have j01 : J 0 1 = -(p.β * ξ 0) - omega p * p.κ := rfl
  have j02 : J 0 2 = -(omega p * p.κ) := rfl
  have j10 : J 1 0 = p.β * ξ 1 := rfl
  have j11 : J 1 1 = p.β * ξ 0 - (p.γ + p.μ) := rfl
  have j12 : J 1 2 = 0 := rfl
  have j20 : J 2 0 = -(p.ν * p.β * ξ 1) := rfl
  have j21 : J 2 1 = p.γ + p.ν * p.β * (1 - ξ 0 - ξ 1 - ξ 2) - p.ν * p.β * ξ 1 := rfl
  have j22 : J 2 2 = -(p.α * p.κ) - p.ν * p.β * ξ 1 - p.μ := rfl
  have hW : endemicWaning p = 1 - ξ 0 - ξ 1 - ξ 2 := rfl
  have e1 : charCoeff₁ p = -(J 0 0 + J 1 1 + J 2 2) := by
    rw [charCoeff₁, j00, j11, j22, hS, hI]
    field_simp
    ring
  have e2 : charCoeff₂ p = J 0 0 * J 1 1 + J 0 0 * J 2 2 + J 1 1 * J 2 2 - J 0 1 * J 1 0 -
      J 0 2 * J 2 0 := by
    rw [charCoeff₂, j00, j01, j02, j10, j11, j20, j22, hS, hI]
    field_simp
    ring
  have e3 : charCoeff₃ p = -(J 0 0 * J 1 1 * J 2 2) + J 0 1 * J 1 0 * J 2 2 -
      J 0 2 * J 1 0 * J 2 1 + J 0 2 * J 2 0 * J 1 1 := by
    rw [charCoeff₃, hW, j00, j01, j02, j10, j11, j20, j21, j22, hS, hI]
    field_simp
    ring
  rw [linearization_eq, charpoly_of_shape _ j12, e1, e2, e3]
  simp only [map_add, map_mul, map_neg, map_sub]
  ring

-- For admissible parameters, `y = a₁ a₂ - a₃`.
lemma stabilityFunction_eq {p : Params} (hp : p.Admissible) :
    stabilityFunction p = charCoeff₁ p * charCoeff₂ p - charCoeff₃ p := by
  rw [stabilityFunction, charpoly_linearization_endemicEquilibrium hp]
  simp [coeff_X, coeff_C, coeff_X_pow]

-- For admissible parameters with `R₀ > 1`, the endemic equilibrium is an equilibrium with `I* > 0`,
-- `R* > 0` and `W* > 0` (`endemic_facts`), and `a₁, a₂, a₃ > 0` (`coef_pos`).
private lemma endemic_facts {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    vectorField p (endemicEquilibrium p) = 0 ∧ 0 < endemicInfected p ∧
      0 < endemicEquilibrium p 2 ∧ 0 < endemicWaning p := by
  have hd := disc_nonneg_of_one_le_R0 hp h.le
  have hx := vectorField_endemicEquilibrium_of_disc hp hd
  have hI : 0 < endemicInfected p := by
    rw [endemicInfected_eq]
    have := abs_quadB_lt_sqrt_disc hp h
    have hA := quadA_pos hp
    apply div_pos _ (by positivity)
    linarith [le_abs_self (quadB p)]
  obtain ⟨hR, hW⟩ := recovered_pos_and_waning_pos hp hx hI
  exact ⟨hx, hI, hR, hW⟩

private lemma coef_pos {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    0 < charCoeff₁ p ∧ 0 < charCoeff₂ p ∧ 0 < charCoeff₃ p := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  obtain ⟨-, hI, -, hW⟩ := endemic_facts hp h
  refine ⟨?_, ?_, ?_⟩
  · unfold charCoeff₁
    positivity
  · unfold charCoeff₂
    positivity
  · unfold charCoeff₃
    positivity

-- For admissible parameters, the complex eigenvalues at the endemic equilibrium are the roots of
-- `λ³ + a₁ λ² + a₂ λ + a₃`.
private lemma mem_spectrum_endemic_iff {p : Params} (hp : p.Admissible) (z : ℂ) :
    z ∈ spectrum ℂ ((linearization p (endemicEquilibrium p)).map (algebraMap ℝ ℂ)) ↔
      z ^ 3 + (charCoeff₁ p : ℂ) * z ^ 2 + (charCoeff₂ p : ℂ) * z + (charCoeff₃ p : ℂ) = 0 :=
  mem_spectrum_iff_of_charpoly (charpoly_linearization_endemicEquilibrium hp) z

-- A purely imaginary root `i t` of a real cubic with `a₃ ≠ 0` forces `a₃ = a₁ a₂`.
private lemma eq_mul_of_root_re_eq_zero {a₁ a₂ a₃ : ℝ} (h₃ : a₃ ≠ 0) {z : ℂ}
    (hz : z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0) (hre : z.re = 0) :
    a₃ = a₁ * a₂ := by
  set t := z.im with ht
  have hz' : z = (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre, t]
  have e : z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) =
      ((a₃ - a₁ * t ^ 2 : ℝ) : ℂ) + ((a₂ * t - t ^ 3 : ℝ) : ℂ) * Complex.I := by
    rw [hz']
    push_cast
    linear_combination ((t : ℂ) ^ 3 * Complex.I + (a₁ : ℂ) * (t : ℂ) ^ 2) * Complex.I_sq
  rw [e] at hz
  have hre' : a₃ - a₁ * t ^ 2 = 0 := by
    have h := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at h
    exact h
  have him' : a₂ * t - t ^ 3 = 0 := by
    have h := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at h
    exact h
  have h1 : t * (a₂ - t ^ 2) = 0 := by linear_combination him'
  rcases mul_eq_zero.1 h1 with h | h
  · exfalso
    apply h₃
    rw [h] at hre'
    linarith
  · have : t ^ 2 = a₂ := by linarith
    rw [this] at hre'
    linarith

-- Routh–Hurwitz at the endemic equilibrium, for admissible parameters with `R₀ > 1`: stability iff
-- `y > 0`, an eigenvalue of positive real part if `y < 0`, and the eigenvalues `-a₁` and the simple
-- pair `±i√a₂` if `y = 0` (these three lemmas).
private lemma isLinearlyStable_endemic_iff {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    IsLinearlyStable p (endemicEquilibrium p) ↔ 0 < stabilityFunction p := by
  obtain ⟨h₁, -, h₃⟩ := coef_pos hp h
  have key := MetaMathlibExt.routhHurwitzCubic_iff (charCoeff₃ p) (charCoeff₂ p) (charCoeff₁ p)
  rw [stabilityFunction_eq hp, sub_pos]
  constructor
  · intro hs
    exact (key.1 fun z hz => hs z ((mem_spectrum_endemic_iff hp z).2 hz)).2.2
  · intro hlt z hz
    exact key.2 ⟨h₁, h₃, hlt⟩ z ((mem_spectrum_endemic_iff hp z).1 hz)

private lemma isLinearlyUnstable_endemic {p : Params} (hp : p.Admissible) (h : 1 < R0 p)
    (hy : stabilityFunction p < 0) : IsLinearlyUnstable p (endemicEquilibrium p) := by
  obtain ⟨h₁, -, h₃⟩ := coef_pos hp h
  have key := MetaMathlibExt.routhHurwitzCubic_iff (charCoeff₃ p) (charCoeff₂ p) (charCoeff₁ p)
  rw [stabilityFunction_eq hp, sub_neg] at hy
  have hnot : ¬ ∀ z : ℂ, z ^ 3 + (charCoeff₁ p : ℂ) * z ^ 2 + (charCoeff₂ p : ℂ) * z +
      (charCoeff₃ p : ℂ) = 0 → z.re < 0 := fun hall => by
    have := (key.1 hall).2.2
    linarith
  push Not at hnot
  obtain ⟨z, hz, hre⟩ := hnot
  refine ⟨z, (mem_spectrum_endemic_iff hp z).2 hz, lt_of_le_of_ne hre fun h0 => ?_⟩
  have := eq_mul_of_root_re_eq_zero h₃.ne' hz h0.symm
  linarith

private lemma hopf_endemic {p : Params} (hp : p.Admissible) (h : 1 < R0 p)
    (hy : stabilityFunction p = 0) :
    0 < charCoeff₂ p ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((linearization p (endemicEquilibrium p)).map (algebraMap ℝ ℂ)) ↔
        z = -(charCoeff₁ p : ℂ) ∨ z = (√(charCoeff₂ p) : ℂ) * Complex.I ∨
          z = -((√(charCoeff₂ p) : ℂ) * Complex.I)) ∧
      ((linearization p (endemicEquilibrium p)).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity
        ((√(charCoeff₂ p) : ℂ) * Complex.I) = 1 := by
  obtain ⟨-, h₂, -⟩ := coef_pos hp h
  rw [stabilityFunction_eq hp, sub_eq_zero] at hy
  obtain ⟨hroots, hmult, -⟩ := MathlibExt.CubicHopf.roots_of_eq_mul h₂ hy.symm
  have hmap : (linearization p (endemicEquilibrium p)).charpoly.map (algebraMap ℝ ℂ) =
      X ^ 3 + C (charCoeff₁ p : ℂ) * X ^ 2 + C (charCoeff₂ p : ℂ) * X + C (charCoeff₃ p : ℂ) := by
    rw [charpoly_linearization_endemicEquilibrium hp]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  refine ⟨h₂, fun z => ?_, by rw [hmap]; exact hmult⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hmap]
  exact hroots z

/-! ### The forward bifurcation at `R₀ = 1` -/

-- A monic real cubic with `a₃ < 0` has a positive real root.
private lemma exists_root_re_pos {a₁ a₂ a₃ : ℝ} (h₃ : a₃ < 0) :
    ∃ z : ℂ, z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 ∧ 0 < z.re := by
  set f : ℝ → ℝ := fun t => t ^ 3 + a₁ * t ^ 2 + a₂ * t + a₃ with hf
  set M : ℝ := 1 + |a₁| + |a₂| + |a₃| with hM
  have hM1 : 1 ≤ M := by
    have := abs_nonneg a₁
    have := abs_nonneg a₂
    have := abs_nonneg a₃
    linarith
  have hfM : 0 < f M := by
    have h1 : -|a₁| * M ^ 2 ≤ a₁ * M ^ 2 := by
      have := neg_abs_le a₁
      have : 0 ≤ M ^ 2 := sq_nonneg M
      nlinarith
    have h2 : -|a₂| * M ≤ a₂ * M := by
      have := neg_abs_le a₂
      nlinarith
    have h3 : -|a₃| ≤ a₃ := neg_abs_le a₃
    have hMA : M - |a₁| = 1 + |a₂| + |a₃| := by rw [hM]; ring
    have hsq : M ≤ M ^ 2 := by nlinarith
    have hb2 := abs_nonneg a₂
    have hb3 := abs_nonneg a₃
    have key : M ^ 3 - |a₁| * M ^ 2 - |a₂| * M - |a₃| > 0 := by
      have e : M ^ 3 - |a₁| * M ^ 2 = M ^ 2 * (1 + |a₂| + |a₃|) := by
        rw [← hMA]
        ring
      have : M ^ 2 * (1 + |a₂| + |a₃|) - |a₂| * M - |a₃| ≥ M ^ 2 := by nlinarith
      nlinarith
    simp only [hf]
    nlinarith
  have hf0 : f 0 < 0 := by simp only [hf]; simpa using h₃
  have hcont : ContinuousOn f (Icc 0 M) := by
    simp only [hf]
    fun_prop
  obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hf0, hfM⟩
  refine ⟨(t : ℂ), ?_, by simpa using ht.1⟩
  have : ((f t : ℝ) : ℂ) = 0 := by rw [hft]; simp
  simpa [hf] using this

-- The parameters `p` with transmission rate `b`: admissible when `p` is and `b > 0`, with
-- `R₀ = b / (γ + μ)`.
private lemma admissible_withβ {p : Params} (hp : p.Admissible) {b : ℝ} (hb : 0 < b) :
    ({ p with β := b } : Params).Admissible :=
  ⟨hb, hp.γ_pos, hp.μ_pos, hp.κ_pos, hp.one_lt_α, hp.ν_pos⟩

private lemma R0_withβ (p : Params) (b : ℝ) : R0 { p with β := b } = b / (p.γ + p.μ) := rfl

-- The endemic equilibrium as a function of `β`; for admissible parameters it is continuous at
-- `β = γ + μ`, where `I* = 0`.
private lemma endemicInfected_withβ (p : Params) (b : ℝ) :
    endemicInfected { p with β := b } =
      (√((p.μ * (b - (p.γ + p.μ)) * p.ν + c₂ p) ^ 2 +
          4 * p.γ * (b - (p.γ + p.μ)) * p.α * omega p * p.κ ^ 2 * p.ν) +
        p.μ * (b - (p.γ + p.μ)) * p.ν - c₂ p) / (2 * b * p.ν * (p.γ + p.μ)) := rfl

private lemma continuousAt_endemicInfected_withβ {p : Params} (hp : p.Admissible) :
    ContinuousAt (fun b => endemicInfected { p with β := b }) (p.γ + p.μ) := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  simp only [endemicInfected_withβ]
  apply ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

private lemma endemicInfected_threshold {p : Params} (hp : p.Admissible) :
    endemicInfected { p with β := p.γ + p.μ } = 0 := by
  rw [endemicInfected_withβ]
  simp only [sub_self, mul_zero, zero_mul, zero_add, add_zero]
  rw [Real.sqrt_sq (c₂_pos hp).le, sub_self, zero_div]

private lemma endemicEquilibrium_withβ (p : Params) (b : ℝ) :
    endemicEquilibrium { p with β := b } = ![(p.γ + p.μ) / b, endemicInfected { p with β := b },
      ((omega p * p.κ + p.μ) * (1 - (p.γ + p.μ) / b) -
        (p.γ + p.μ + omega p * p.κ) * endemicInfected { p with β := b }) / (omega p * p.κ)] := rfl

private lemma continuousAt_endemicEquilibrium_withβ {p : Params} (hp : p.Admissible) (i : Fin 3) :
    ContinuousAt (fun b => endemicEquilibrium { p with β := b } i) (p.γ + p.μ) := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hI := continuousAt_endemicInfected_withβ hp
  have hω := omega_pos hp
  have hb0 : (p.γ + p.μ) ≠ 0 := by positivity
  simp only [endemicEquilibrium_withβ]
  fin_cases i
  · exact continuousAt_const.div continuousAt_id hb0
  · exact hI
  · exact ((continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_const.div continuousAt_id hb0))).sub (continuousAt_const.mul hI)).div_const _

-- For admissible parameters, the branch of endemic equilibria passes through the disease-free
-- equilibrium at `β = γ + μ`.
private lemma tendsto_endemicEquilibrium_withβ {p : Params} (hp : p.Admissible) :
    Tendsto (fun b => endemicEquilibrium { p with β := b }) (𝓝 (p.γ + p.μ)) (𝓝 ![1, 0, 0]) := by
  have hb0 : (p.γ + p.μ) ≠ 0 := (add_pos hp.γ_pos hp.μ_pos).ne'
  have hval : endemicEquilibrium { p with β := p.γ + p.μ } = ![1, 0, 0] := by
    rw [endemicEquilibrium_withβ, endemicInfected_threshold hp, div_self hb0]
    funext i
    fin_cases i <;> simp
  rw [← hval]
  exact tendsto_pi_nhds.2 fun i => (continuousAt_endemicEquilibrium_withβ hp i).tendsto

-- For admissible parameters, just above the threshold the endemic equilibrium has `I > 0` and is
-- linearly stable.
private lemma eventually_isLinearlyStable_withβ {p : Params} (hp : p.Admissible) :
    ∀ᶠ b in 𝓝[>] (p.γ + p.μ), 0 < endemicEquilibrium { p with β := b } 1 ∧
      IsLinearlyStable { p with β := b } (endemicEquilibrium { p with β := b }) := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  have hb0 : 0 < p.γ + p.μ := by positivity
  set q : ℝ → Params := fun b => { p with β := b } with hq
  have hξ := continuousAt_endemicEquilibrium_withβ hp
  -- `y = a₁ a₂ - a₃` along the branch, written with the components of the equilibrium.
  set Y : ℝ → ℝ := fun b =>
    (b * endemicEquilibrium (q b) 1 * (1 + p.ν) + (p.α * p.κ + omega p * p.κ + 2 * p.μ)) *
      (b * endemicEquilibrium (q b) 1 * ((p.α * p.κ + omega p * p.κ + 2 * p.μ) + p.γ +
        b * p.ν * endemicEquilibrium (q b) 1 + p.μ * p.ν) +
        (omega p * p.κ + p.μ) * (p.α * p.κ + p.μ)) -
    b * endemicEquilibrium (q b) 1 * ((omega p * p.κ + p.μ) * (p.α * p.κ + p.μ) +
      (p.γ + p.μ) * b * p.ν * endemicEquilibrium (q b) 1 +
      p.γ * (p.α * p.κ + omega p * p.κ + p.μ) + omega p * p.κ * b * p.ν *
        (1 - endemicEquilibrium (q b) 0 - endemicEquilibrium (q b) 1 -
          endemicEquilibrium (q b) 2)) with hY
  have hYc : ContinuousAt Y (p.γ + p.μ) := by
    have h0 := hξ 0
    have h1 := hξ 1
    have h2 := hξ 2
    simp only [hY]
    fun_prop
  have hval : endemicEquilibrium (q (p.γ + p.μ)) = ![1, 0, 0] := by
    rw [hq, endemicEquilibrium_withβ, endemicInfected_threshold hp, div_self hb0.ne']
    funext i
    fin_cases i <;> simp
  have hY0 : 0 < Y (p.γ + p.μ) := by
    simp only [hY, hval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_mul, zero_add, sub_zero, sub_self]
    positivity
  have hev : ∀ᶠ b in 𝓝 (p.γ + p.μ), 0 < Y b := hYc.eventually (lt_mem_nhds hY0)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with b hYb hb
  have hbpos : 0 < b := hb0.trans hb
  have hpb := admissible_withβ hp hbpos
  have hR0 : 1 < R0 (q b) := by
    rw [hq, R0_withβ, one_lt_div hb0]
    exact hb
  refine ⟨(endemic_facts hpb hR0).2.1, (isLinearlyStable_endemic_iff hpb hR0).2 ?_⟩
  rw [stabilityFunction_eq hpb]
  exact hYb

-- For admissible parameters, just below the threshold the endemic branch is a linearly unstable
-- equilibrium with `I < 0`.
private lemma eventually_isLinearlyUnstable_withβ {p : Params} (hp : p.Admissible) :
    ∀ᶠ b in 𝓝[<] (p.γ + p.μ),
      vectorField { p with β := b } (endemicEquilibrium { p with β := b }) = 0 ∧
      endemicEquilibrium { p with β := b } 1 < 0 ∧
      IsLinearlyUnstable { p with β := b } (endemicEquilibrium { p with β := b }) := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hα0 : 0 < p.α := by linarith
  have hω := omega_pos hp
  have hb0 : 0 < p.γ + p.μ := by positivity
  set q : ℝ → Params := fun b => { p with β := b } with hq
  have hξ := continuousAt_endemicEquilibrium_withβ hp
  -- The discriminant stays positive near the threshold.
  set Dd : ℝ → ℝ := fun b => (p.μ * (b - (p.γ + p.μ)) * p.ν + c₂ p) ^ 2 +
    4 * p.γ * (b - (p.γ + p.μ)) * p.α * omega p * p.κ ^ 2 * p.ν with hDd
  have hDc : ContinuousAt Dd (p.γ + p.μ) := by
    simp only [hDd]
    fun_prop
  have hD0 : 0 < Dd (p.γ + p.μ) := by
    simp only [hDd, sub_self, mul_zero, zero_mul, zero_add, add_zero]
    exact pow_pos (c₂_pos hp) 2
  -- The bracket of `a₃ = β I · (…)` stays positive near the threshold.
  set Br : ℝ → ℝ := fun b => (omega p * p.κ + p.μ) * (p.α * p.κ + p.μ) +
      (p.γ + p.μ) * b * p.ν * endemicEquilibrium (q b) 1 +
      p.γ * (p.α * p.κ + omega p * p.κ + p.μ) + omega p * p.κ * b * p.ν *
        (1 - endemicEquilibrium (q b) 0 - endemicEquilibrium (q b) 1 -
          endemicEquilibrium (q b) 2) with hBr
  have hBc : ContinuousAt Br (p.γ + p.μ) := by
    have h0 := hξ 0
    have h1 := hξ 1
    have h2 := hξ 2
    simp only [hBr]
    fun_prop
  have hval : endemicEquilibrium (q (p.γ + p.μ)) = ![1, 0, 0] := by
    rw [hq, endemicEquilibrium_withβ, endemicInfected_threshold hp, div_self hb0.ne']
    funext i
    fin_cases i <;> simp
  have hB0 : 0 < Br (p.γ + p.μ) := by
    simp only [hBr, hval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero, sub_self]
    positivity
  have hevD : ∀ᶠ b in 𝓝 (p.γ + p.μ), 0 < Dd b := hDc.eventually (lt_mem_nhds hD0)
  have hevB : ∀ᶠ b in 𝓝 (p.γ + p.μ), 0 < Br b := hBc.eventually (lt_mem_nhds hB0)
  have hevpos : ∀ᶠ b in 𝓝 (p.γ + p.μ), 0 < b := lt_mem_nhds hb0
  filter_upwards [nhdsWithin_le_nhds hevD, nhdsWithin_le_nhds hevB, nhdsWithin_le_nhds hevpos,
    self_mem_nhdsWithin] with b hDb hBb hbpos hb
  have hpb := admissible_withβ hp hbpos
  have hdisc : disc (q b) = Dd b := rfl
  have hx := vectorField_endemicEquilibrium_of_disc hpb (hdisc ▸ hDb.le)
  -- `I* < 0`: here `C > 0`, so `√disc < B`.
  have hneg : endemicEquilibrium (q b) 1 < 0 := by
    have hR0 : R0 (q b) ≤ 1 := by
      rw [hq, R0_withβ, div_le_one hb0]
      exact hb.le
    have hB := quadB_pos_of_R0_le_one hpb hR0
    have hC : 0 < quadC (q b) := by
      have hd : 0 < (p.γ + p.μ) - b := sub_pos.2 hb
      simp only [quadC, hq]
      have : 0 < (p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * ((p.γ + p.μ) - b) / b := by
        positivity
      have e : -((p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * (b - (p.γ + p.μ)) / b) =
          (p.α * p.κ + p.μ) * (omega p * p.κ + p.μ) * ((p.γ + p.μ) - b) / b := by ring
      rw [show omega { p with β := b } = omega p from rfl, e]
      exact this
    have hA := quadA_pos hpb
    have hlt : √(disc (q b)) < quadB (q b) := by
      rw [← Real.sqrt_sq hB.le]
      apply Real.sqrt_lt_sqrt (hdisc ▸ hDb.le)
      rw [disc_eq hpb]
      nlinarith
    change endemicInfected (q b) < 0
    rw [endemicInfected_eq]
    apply div_neg_of_neg_of_pos (by linarith) (by positivity)
  refine ⟨hx, hneg, ?_⟩
  -- `a₃ < 0`, so the characteristic polynomial has a positive root.
  have ha₃ : charCoeff₃ (q b) < 0 := by
    have : charCoeff₃ (q b) = b * endemicEquilibrium (q b) 1 * Br b := rfl
    rw [this]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hbpos hneg) hBb
  obtain ⟨z, hz, hre⟩ := exists_root_re_pos (a₁ := charCoeff₁ (q b)) (a₂ := charCoeff₂ (q b)) ha₃
  exact ⟨z, (mem_spectrum_endemic_iff hpb z).2 hz, hre⟩

/-! ### The symmetry of the immunity partition -/

-- The source's `η = κ (α + ω)`, Eq. (12).
private noncomputable def eta (p : Params) : ℝ := p.κ * (p.α + omega p)

-- The source's `Î` and `â₁, â₂, â₃` as functions of `t` (Section 2.2.1), with the parameters other
-- than `α` taken from `p`; for admissible parameters, at `t = η` they are `β I*` and `a₁, a₂, a₃`
-- (`hat_eq`).
private noncomputable def hatC₂ (p : Params) (t : ℝ) : ℝ :=
  (p.γ + p.μ) * t + p.μ * (p.γ + p.μ) + p.κ * t

private noncomputable def hatC₃ (p : Params) (t : ℝ) : ℝ := 4 * p.γ * (p.β - (p.γ + p.μ)) * p.κ * t

private noncomputable def hatI (p : Params) (t : ℝ) : ℝ :=
  (√((c₁ p * p.ν + hatC₂ p t) ^ 2 + hatC₃ p t * p.ν) + c₁ p * p.ν - hatC₂ p t) /
    (2 * p.ν * (p.γ + p.μ))

private noncomputable def hatA₁ (p : Params) (t : ℝ) : ℝ := hatI p t * (1 + p.ν) + (t + 2 * p.μ)

private noncomputable def hatA₂ (p : Params) (t : ℝ) : ℝ :=
  hatI p t * ((t + p.μ) + (p.γ + p.μ) + p.μ * p.ν + p.ν * hatI p t) + p.μ * (t + p.μ) + p.κ * t

private noncomputable def hatA₃ (p : Params) (t : ℝ) : ℝ :=
  hatI p t * (2 * p.ν * hatI p t * (p.γ + p.μ) - p.ν * p.μ * (p.β - (p.γ + p.μ)) +
    (p.γ + p.μ) * (p.μ + t) + p.κ * t)

private noncomputable def hatY (p : Params) (t : ℝ) : ℝ := hatA₁ p t * hatA₂ p t - hatA₃ p t

private lemma hat_eq {p : Params} (hp : p.Admissible) :
    p.β * endemicInfected p = hatI p (eta p) ∧ charCoeff₁ p = hatA₁ p (eta p) ∧
      charCoeff₂ p = hatA₂ p (eta p) ∧ charCoeff₃ p = hatA₃ p (eta p) := by
  have hβ := hp.β_pos.ne'
  have hν := hp.ν_pos.ne'
  have hγμ : p.γ + p.μ ≠ 0 := (add_pos hp.γ_pos hp.μ_pos).ne'
  have hω := (omega_pos hp).ne'
  have hκ := hp.κ_pos.ne'
  have hαω := alpha_mul_omega hp
  have h2 : c₂ p = hatC₂ p (eta p) := by
    unfold c₂ hatC₂ eta
    linear_combination p.κ ^ 2 * hαω
  have h3 : c₃ p = hatC₃ p (eta p) := by
    unfold c₃ hatC₃ eta
    linear_combination 4 * p.γ * (p.β - (p.γ + p.μ)) * p.κ ^ 2 * hαω
  have hI : p.β * endemicInfected p = hatI p (eta p) := by
    rw [endemicInfected, hatI, ← h2, ← h3]
    field_simp
  -- The source's identity `ω κ β ν W* = β ν (γ + μ) I* - c₁ ν` (Appendix A.3).
  have hW : omega p * p.κ * p.β * p.ν * endemicWaning p =
      p.ν * (p.γ + p.μ) * (p.β * endemicInfected p) - c₁ p * p.ν := by
    have : endemicWaning p = 1 - (p.γ + p.μ) / p.β - endemicInfected p -
        recoveredOf p (endemicInfected p) := rfl
    rw [this, recoveredOf, c₁]
    field_simp
    ring
  have hprod : (omega p * p.κ + p.μ) * (p.α * p.κ + p.μ) =
      p.μ * (eta p + p.μ) + p.κ * eta p := by
    unfold eta
    linear_combination p.κ ^ 2 * hαω
  refine ⟨hI, ?_, ?_, ?_⟩
  · rw [charCoeff₁, hatA₁, ← hI, eta]
    ring
  · rw [charCoeff₂, hatA₂, ← hI, hprod]
    unfold eta
    ring
  · rw [charCoeff₃, hatA₃, ← hI]
    have e : (omega p * p.κ + p.μ) * (p.α * p.κ + p.μ) +
        (p.γ + p.μ) * p.β * p.ν * endemicInfected p +
        p.γ * (p.α * p.κ + omega p * p.κ + p.μ) + omega p * p.κ * p.β * p.ν * endemicWaning p =
        2 * p.ν * (p.β * endemicInfected p) * (p.γ + p.μ) - p.ν * p.μ * (p.β - (p.γ + p.μ)) +
          (p.γ + p.μ) * (p.μ + eta p) + p.κ * eta p := by
      rw [hW, hprod, c₁]
      unfold eta
      ring
    rw [e]

-- For admissible parameters, the characteristic polynomial and `y` depend on `α` only through `η`
-- (these two lemmas).
private lemma charpoly_endemic_hat {p : Params} (hp : p.Admissible) :
    (linearization p (endemicEquilibrium p)).charpoly =
      X ^ 3 + C (hatA₁ p (eta p)) * X ^ 2 + C (hatA₂ p (eta p)) * X + C (hatA₃ p (eta p)) := by
  obtain ⟨-, h1, h2, h3⟩ := hat_eq hp
  rw [charpoly_linearization_endemicEquilibrium hp, h1, h2, h3]

private lemma stabilityFunction_eq_hatY {p : Params} (hp : p.Admissible) :
    stabilityFunction p = hatY p (eta p) := by
  obtain ⟨-, h1, h2, h3⟩ := hat_eq hp
  rw [stabilityFunction_eq hp, h1, h2, h3, hatY]

-- The parameters `p` with full-immunity factor `a`: admissible when `p` is and `a > 1`; `ŷ` does
-- not depend on `α`, and for `a > 1`, `η = κ a² / (a - 1)`.
private lemma admissible_withα {p : Params} (hp : p.Admissible) {a : ℝ} (ha : 1 < a) :
    ({ p with α := a } : Params).Admissible :=
  ⟨hp.β_pos, hp.γ_pos, hp.μ_pos, hp.κ_pos, ha, hp.ν_pos⟩

private lemma hatY_withα (p : Params) (a t : ℝ) : hatY { p with α := a } t = hatY p t := rfl

private lemma eta_withα (p : Params) {a : ℝ} (ha : 1 < a) :
    eta { p with α := a } = p.κ * a ^ 2 / (a - 1) := by
  have h1 : a - 1 ≠ 0 := by linarith
  change p.κ * (a + a / (a - 1)) = _
  field_simp
  ring

-- For `κ > 0` and `a > 1`, with `ω = a / (a - 1)`: `κ (a + ω) = κ a ω = κ a² / (a - 1)`, which is
-- at least `4 κ`, with equality only at `a = 2`.
private lemma eta_facts (κ : ℝ) (hκ : 0 < κ) {a : ℝ} (ha : 1 < a) :
    κ * (a + a / (a - 1)) = κ * a ^ 2 / (a - 1) ∧ κ * (a * (a / (a - 1))) = κ * a ^ 2 / (a - 1) ∧
      4 * κ ≤ κ * a ^ 2 / (a - 1) ∧ (κ * a ^ 2 / (a - 1) = 4 * κ ↔ a = 2) := by
  have h1 : 0 < a - 1 := by linarith
  have key : κ * a ^ 2 / (a - 1) - 4 * κ = κ * (a - 2) ^ 2 / (a - 1) := by
    field_simp
    ring
  refine ⟨by field_simp; ring, by field_simp, ?_, ?_⟩
  · have : 0 ≤ κ * (a - 2) ^ 2 / (a - 1) := by positivity
    linarith
  · constructor
    · intro h
      have h0 : κ * (a - 2) ^ 2 / (a - 1) = 0 := by rw [← key, h, sub_self]
      rcases div_eq_zero_iff.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact absurd h0 hκ.ne'
        · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
          linarith
      · linarith
    · rintro rfl
      norm_num
      ring

-- For `κ > 0`, `a ↦ κ a² / (a - 1)` maps `(1, ∞)` onto `[4 κ, ∞)`.
private lemma image_eta (κ : ℝ) (hκ : 0 < κ) :
    (fun a => κ * a ^ 2 / (a - 1)) '' Ioi 1 = Ici (4 * κ) := by
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (eta_facts κ hκ ha).2.2.1
  · intro ht
    have ht' : 4 * κ ≤ t := ht
    have hd : 0 ≤ t ^ 2 - 4 * κ * t := by nlinarith
    set r := √(t ^ 2 - 4 * κ * t) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = t ^ 2 - 4 * κ * t := Real.sq_sqrt hd
    have ha : 1 < (t + r) / (2 * κ) := by
      rw [one_lt_div (by positivity)]
      linarith
    refine ⟨(t + r) / (2 * κ), ha, ?_⟩
    have h1 : (t + r) / (2 * κ) - 1 ≠ 0 := by linarith
    have hκ0 : κ ≠ 0 := hκ.ne'
    have key : κ * ((t + r) / (2 * κ)) ^ 2 = t * ((t + r) / (2 * κ) - 1) := by
      field_simp
      linear_combination hr2
    change κ * ((t + r) / (2 * κ)) ^ 2 / ((t + r) / (2 * κ) - 1) = t
    rw [div_eq_iff h1]
    exact key

-- `α ↦ α / (α - 1)` maps `(1, 2)` bijectively onto `(2, ∞)`.
private lemma bijOn_swap : BijOn (fun a : ℝ => a / (a - 1)) (Ioo 1 2) (Ioi 2) := by
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_, fun c hc => ?_⟩
  · have h1 : 0 < a - 1 := by linarith [ha.1]
    change 2 < a / (a - 1)
    rw [lt_div_iff₀ h1]
    linarith [ha.2]
  · have h1 : a - 1 ≠ 0 := by linarith [ha.1]
    have h2 : b - 1 ≠ 0 := by linarith [hb.1]
    simp only at hab
    field_simp at hab
    linarith
  · have hc' : 2 < c := hc
    have h1 : 0 < c - 1 := by linarith
    refine ⟨c / (c - 1), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ h1]
      linarith
    · rw [div_lt_iff₀ h1]
      linarith
    · change c / (c - 1) / (c / (c - 1) - 1) = c
      rw [div_sub_one h1.ne']
      field_simp
      ring

private lemma omega_swap (p : Params) {a : ℝ} (ha : 1 < a) :
    omega { p with α := a / (a - 1) } = a := by
  have h1 : a - 1 ≠ 0 := by linarith
  change a / (a - 1) / (a / (a - 1) - 1) = a
  rw [div_sub_one h1]
  field_simp
  ring

private lemma eta_swap (p : Params) {a : ℝ} (ha : 1 < a) :
    eta { p with α := a / (a - 1) } = eta { p with α := a } := by
  change p.κ * (a / (a - 1) + omega { p with α := a / (a - 1) }) = p.κ * (a + a / (a - 1))
  rw [omega_swap p ha]
  ring

/-! ### The symmetric partition is a local extremum of `y` -/

-- The square root is analytic at every positive number.
private lemma analyticAt_sqrt {v : ℝ} (hv : 0 < v) : AnalyticAt ℝ Real.sqrt v := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hA : AnalyticAt ℝ (fun t : ℝ => t ^ 2) (√v) := analyticAt_id.pow 2
  have hD : deriv (fun t : ℝ => t ^ 2) (√v) ≠ 0 := by
    rw [(hasDerivAt_pow 2 (√v)).deriv]
    positivity
  rw [← Real.sq_sqrt hv.le]
  apply (analyticAt_comp_iff_of_deriv_ne_zero hA hD).mp
  apply (analyticAt_id (𝕜 := ℝ) (z := √v)).congr
  filter_upwards [lt_mem_nhds hs] with t ht
  exact (Real.sqrt_sq ht.le).symm

-- For admissible parameters with `R₀ > 1`, `ŷ` is analytic at every `t > 0`.
private lemma analyticAt_hatY {p : Params} (hp : p.Admissible) (h : 1 < R0 p) {t₀ : ℝ}
    (ht₀ : 0 < t₀) : AnalyticAt ℝ (hatY p) t₀ := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hd : 0 < p.β - (p.γ + p.μ) := by linarith [(one_lt_R0_iff hp).1 h]
  have hD : 0 < (c₁ p * p.ν + hatC₂ p t₀) ^ 2 + hatC₃ p t₀ * p.ν := by
    unfold c₁ hatC₂ hatC₃
    positivity
  have hf : AnalyticAt ℝ (fun t => (c₁ p * p.ν + hatC₂ p t) ^ 2 + hatC₃ p t * p.ν) t₀ := by
    unfold hatC₂ hatC₃
    fun_prop
  have hs : AnalyticAt ℝ (fun t => √((c₁ p * p.ν + hatC₂ p t) ^ 2 + hatC₃ p t * p.ν))
      t₀ :=
    AnalyticAt.comp (g := Real.sqrt)
      (f := fun t => (c₁ p * p.ν + hatC₂ p t) ^ 2 + hatC₃ p t * p.ν) (analyticAt_sqrt hD) hf
  have hc₂ : AnalyticAt ℝ (fun t => hatC₂ p t) t₀ := by
    unfold hatC₂
    fun_prop
  have hI : AnalyticAt ℝ (hatI p) t₀ := by
    have h := ((hs.add (analyticAt_const (v := c₁ p * p.ν))).sub hc₂).div_const
      (c := 2 * p.ν * (p.γ + p.μ))
    exact h
  unfold hatY hatA₁ hatA₂ hatA₃
  fun_prop

-- If `g` is analytic at `e a₀` and `e ≥ e a₀` near `a₀`, with `e` continuous at `a₀`, then
-- `g ∘ e` has a local extremum at `a₀`: by the isolated zeros of `g - g (e a₀)`, this function has
-- a constant sign just to the right of `e a₀`.
private lemma isLocalExtr_comp {g e : ℝ → ℝ} {a₀ : ℝ} (hg : AnalyticAt ℝ g (e a₀))
    (he : ContinuousAt e a₀) (hmin : ∀ᶠ a in 𝓝 a₀, e a₀ ≤ e a) :
    IsLocalExtr (fun a => g (e a)) a₀ := by
  set t₀ := e a₀ with ht₀
  have hg' : AnalyticAt ℝ (fun t => g t - g t₀) t₀ := hg.sub analyticAt_const
  rcases hg'.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [he.tendsto.eventually h] with a ha
    simp only [sub_eq_zero] at ha
    rw [ha]
  · -- An interval `(t₀, t₀ + ε)` on which `g` is continuous and `g ≠ g t₀`.
    have hcont : ∀ᶠ t in 𝓝 t₀, ContinuousAt g t :=
      hg.eventually_analyticAt.mono fun t ht => ht.continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hcont
    obtain ⟨δ, hδ, hpunct⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    set r := min ε δ with hr
    have hr0 : 0 < r := lt_min hε hδ
    have hJ : ∀ t ∈ Ioo t₀ (t₀ + r), ContinuousAt g t ∧ g t - g t₀ ≠ 0 := by
      intro t ht
      have hdist : dist t t₀ < r := by
        rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
        linarith [ht.2]
      exact ⟨hball (hdist.trans_le (min_le_left _ _)),
        hpunct (hdist.trans_le (min_le_right _ _)) (ne_of_gt ht.1)⟩
    have hcontJ : ContinuousOn (fun t => g t - g t₀) (Ioo t₀ (t₀ + r)) :=
      fun t ht => ((hJ t ht).1.sub continuousAt_const).continuousWithinAt
    -- No sign change on the interval.
    have hsign : ∀ t₁ ∈ Ioo t₀ (t₀ + r), ∀ t₂ ∈ Ioo t₀ (t₀ + r),
        0 < g t₁ - g t₀ → g t₂ - g t₀ < 0 → False := by
      intro t₁ ht₁ t₂ ht₂ h₁ h₂
      have hsub : uIcc t₁ t₂ ⊆ Ioo t₀ (t₀ + r) := ordConnected_Ioo.uIcc_subset ht₁ ht₂
      obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc (hcontJ.mono hsub)
        (show (0 : ℝ) ∈ uIcc (g t₁ - g t₀) (g t₂ - g t₀) from
          ⟨min_le_of_right_le h₂.le, le_max_of_le_left h₁.le⟩)
      exact (hJ t (hsub ht)).2 ht0
    -- Near `a₀`, `e a ∈ [t₀, t₀ + r)`.
    have hnear : ∀ᶠ a in 𝓝 a₀, e a = t₀ ∨ e a ∈ Ioo t₀ (t₀ + r) := by
      have hlt : ∀ᶠ a in 𝓝 a₀, e a < t₀ + r := he.tendsto.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hmin, hlt] with a ha hb
      rcases ha.lt_or_eq with ha | ha
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inl ha.symm
    by_cases hpos : ∃ t ∈ Ioo t₀ (t₀ + r), 0 < g t - g t₀
    · left
      obtain ⟨t₁, ht₁, h₁⟩ := hpos
      filter_upwards [hnear] with a ha
      change g (e a₀) ≤ g (e a)
      rw [← ht₀]
      rcases ha with ha | ha
      · exact le_of_eq (congrArg g ha.symm)
      · have : ¬ g (e a) - g t₀ < 0 := fun h₂ => hsign t₁ ht₁ _ ha h₁ h₂
        linarith
    · right
      push Not at hpos
      filter_upwards [hnear] with a ha
      change g (e a) ≤ g (e a₀)
      rw [← ht₀]
      rcases ha with ha | ha
      · exact le_of_eq (congrArg g ha)
      · linarith [hpos _ ha]

/-! ### The equilibria in the feasible region -/

-- For admissible parameters with `R₀ ≤ 1`, every equilibrium with `I ≥ 0` is disease-free.
private lemma eq_diseaseFree_of_R0_le_one {p : Params} (hp : p.Admissible) (h : R0 p ≤ 1)
    {x : Fin 3 → ℝ} (hx : vectorField p x = 0) (hI : 0 ≤ x 1) : x = ![1, 0, 0] := by
  rcases hI.lt_or_eq with hI | hI
  · exfalso
    obtain ⟨-, hq⟩ := equilibrium_of_infected_ne_zero hp hx hI.ne'
    have hA := quadA_pos hp
    have hB := quadB_pos_of_R0_le_one hp h
    have hC := quadC_nonneg_of_R0_le_one hp h
    have : 0 < quadA p * x 1 ^ 2 + quadB p * x 1 + quadC p := by positivity
    linarith
  · exact eq_diseaseFree_of_infected_eq_zero hp hx hI.symm

-- For admissible parameters with `R₀ > 1`, every equilibrium with `I > 0` is the endemic
-- equilibrium.
private lemma eq_endemicEquilibrium {p : Params} (hp : p.Admissible) (h : 1 < R0 p)
    {x : Fin 3 → ℝ} (hx : vectorField p x = 0) (hI : 0 < x 1) : x = endemicEquilibrium p := by
  obtain ⟨hx', hq⟩ := equilibrium_of_infected_ne_zero hp hx hI.ne'
  have hd := disc_nonneg_of_one_le_R0 hp h.le
  have hq' := quad_endemicInfected hp hd
  have hA := quadA_pos hp
  have hlt := abs_quadB_lt_sqrt_disc hp h
  have hfac : (x 1 - endemicInfected p) * (quadA p * (x 1 + endemicInfected p) + quadB p) = 0 := by
    linear_combination hq - hq'
  have hx1 : x 1 = endemicInfected p := by
    rcases mul_eq_zero.1 hfac with h0 | h0
    · linarith
    · exfalso
      -- the other root `(-B - √disc) / (2 A)` is negative
      have e : x 1 = (-quadB p - √(disc p)) / (2 * quadA p) := by
        rw [endemicInfected_eq] at h0
        field_simp at h0 ⊢
        linarith
      have hneg : (-quadB p - √(disc p)) / (2 * quadA p) < 0 :=
        div_neg_of_neg_of_pos (by linarith [neg_abs_le (quadB p)]) (by positivity)
      linarith
  rw [hx', hx1, endemicEquilibrium_eq]

/-! ### Lyapunov's indirect method -/

-- Global forward solutions starting near a linearly stable equilibrium decay to it exponentially
-- (`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`).
theorem IsLinearlyStable.exists_decay {p : Params} {x : Fin 3 → ℝ} (h : IsLinearlyStable p x)
    (hx : vectorField p x = 0) :
    ∃ δ K a : ℝ, 0 < δ ∧ 0 < K ∧ 0 < a ∧ ∀ y : ℝ → Fin 3 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt y (vectorField p (y t)) t) → ‖y 0 - x‖ < δ →
        ∀ t, 0 ≤ t → ‖y t - x‖ ≤ K * Real.exp (-(a * t)) * ‖y 0 - x‖ := by
  refine MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hx
    (hasFDerivAt_vectorField p x) ?_
  rw [← linearization_eq]
  exact h

/-! ### The local extremum at the symmetric partition -/

private lemma continuous_hatY (p : Params) : Continuous (hatY p) := by
  unfold hatY hatA₁ hatA₂ hatA₃ hatI hatC₂ hatC₃
  fun_prop

-- For admissible parameters, `a ↦ y` (with `α = a`) is continuous on `(1, ∞)`.
private lemma continuousOn_stabilityFunction {p : Params} (hp : p.Admissible) :
    ContinuousOn (fun a => stabilityFunction { p with α := a }) (Ioi 1) := by
  have h : ContinuousOn (fun a => hatY p (p.κ * a ^ 2 / (a - 1))) (Ioi 1) := by
    apply (continuous_hatY p).comp_continuousOn
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro a ha
    exact sub_ne_zero.2 (ne_of_gt ha)
  refine h.congr fun a ha => ?_
  simp only
  rw [stabilityFunction_eq_hatY (admissible_withα hp ha), eta_withα p ha]
  rfl

private lemma isLocalExtr_stabilityFunction {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    IsLocalExtr (fun a => stabilityFunction { p with α := a }) 2 := by
  set e : ℝ → ℝ := fun a => p.κ * a ^ 2 / (a - 1) with he
  have he2 : e 2 = 4 * p.κ := by
    simp only [he]
    norm_num
    ring
  have hcont : ContinuousAt e 2 := by
    simp only [he]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hmin : ∀ᶠ a in 𝓝 2, e 2 ≤ e a := by
    filter_upwards [lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with a ha
    rw [he2]
    exact (eta_facts p.κ hp.κ_pos ha).2.2.1
  have hg : AnalyticAt ℝ (hatY p) (e 2) := by
    rw [he2]
    exact analyticAt_hatY hp h (by linarith [hp.κ_pos])
  apply (isLocalExtr_comp hg hcont hmin).congr
  filter_upwards [lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with a ha
  rw [stabilityFunction_eq_hatY (admissible_withα hp ha), eta_withα p ha]
  rfl

/-! ### The extremum at the symmetric partition is strict -/

-- For admissible parameters with `R₀ > 1`, `y` is not constant near `α = 2`: as a function of `η`
-- it is analytic on `(0, ∞)`, and it is at least `(μ + κ) η² - O(η)` on the range `[4 κ, ∞)` of
-- `η`, so it is not constant on `(0, ∞)`, and by the isolated zeros of `ŷ - ŷ(4 κ)` it differs from
-- `ŷ(4 κ)` near `4 κ`, except at `4 κ`.

-- For admissible parameters with `R₀ > 1`, and `a > 1`: `0 < Î(η(a)) < β`, as `Î = β I*` and
-- `0 < I* < 1`.
private lemma hatI_eta_mem {p : Params} (hp : p.Admissible) (h : 1 < R0 p) {a : ℝ} (ha : 1 < a) :
    0 < hatI p (p.κ * a ^ 2 / (a - 1)) ∧ hatI p (p.κ * a ^ 2 / (a - 1)) < p.β := by
  have hpa := admissible_withα hp ha
  have hR0 : 1 < R0 { p with α := a } := h
  obtain ⟨-, hI, hR, hW⟩ := endemic_facts hpa hR0
  obtain ⟨hIeq, -⟩ := hat_eq hpa
  rw [eta_withα p ha] at hIeq
  have e : hatI p (p.κ * a ^ 2 / (a - 1)) = p.β * endemicInfected { p with α := a } := hIeq.symm
  have hS : 0 < (p.γ + p.μ) / p.β := div_pos (add_pos hp.γ_pos hp.μ_pos) hp.β_pos
  have hW' : endemicWaning { p with α := a } = 1 - (p.γ + p.μ) / p.β -
      endemicInfected { p with α := a } - endemicEquilibrium { p with α := a } 2 := rfl
  have hI1 : endemicInfected { p with α := a } < 1 := by linarith
  have hI' : 0 < endemicInfected { p with α := a } := hI
  rw [e]
  exact ⟨mul_pos hp.β_pos hI', by nlinarith [hp.β_pos]⟩

-- For admissible parameters with `R₀ > 1`, and `t > 0` with `0 < Î(t) ≤ β`:
-- `ŷ(t) ≥ (μ + κ) t² - β (γ + μ + κ) t - β (2 ν β (γ + μ) + (γ + μ) μ)`.
private lemma hatY_ge {p : Params} (hp : p.Admissible) (h : 1 < R0 p) {t : ℝ} (ht : 0 < t)
    (hI : 0 < hatI p t) (hIβ : hatI p t ≤ p.β) :
    (p.μ + p.κ) * t ^ 2 - p.β * (p.γ + p.μ + p.κ) * t -
      p.β * (2 * p.ν * p.β * (p.γ + p.μ) + (p.γ + p.μ) * p.μ) ≤ hatY p t := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hd : 0 < p.β - (p.γ + p.μ) := by linarith [(one_lt_R0_iff hp).1 h]
  have e1 : hatA₁ p t = t + (hatI p t * (1 + p.ν) + 2 * p.μ) := by rw [hatA₁]; ring
  have e2 : hatA₂ p t = (hatI p t + p.μ + p.κ) * t +
      (hatI p t * (p.γ + 2 * p.μ + p.μ * p.ν + p.ν * hatI p t) + p.μ ^ 2) := by
    rw [hatA₂]; ring
  have hX : 0 ≤ hatI p t * (1 + p.ν) + 2 * p.μ := by positivity
  have hY : 0 ≤ hatI p t * (p.γ + 2 * p.μ + p.μ * p.ν + p.ν * hatI p t) + p.μ ^ 2 := by positivity
  have hZ : 0 ≤ hatI p t + p.μ + p.κ := by positivity
  have h12 : (hatI p t + p.μ + p.κ) * t ^ 2 ≤ hatA₁ p t * hatA₂ p t := by
    rw [e1, e2]
    nlinarith [mul_nonneg ht.le hY, mul_nonneg (mul_nonneg hX hZ) ht.le, mul_nonneg hX hY]
  -- `â₃ = Î Q(Î)` with `Q(Î) ≤ Q'(β)`, `Q'(β) ≥ 0`.
  set Q' := 2 * p.ν * p.β * (p.γ + p.μ) + (p.γ + p.μ) * p.μ + (p.γ + p.μ + p.κ) * t with hQ'
  have hQ : 2 * p.ν * hatI p t * (p.γ + p.μ) - p.ν * p.μ * (p.β - (p.γ + p.μ)) +
      (p.γ + p.μ) * (p.μ + t) + p.κ * t ≤ Q' := by
    have h1 : 2 * p.ν * hatI p t * (p.γ + p.μ) ≤ 2 * p.ν * p.β * (p.γ + p.μ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIβ (by positivity)) (by positivity)
    have h2 : 0 ≤ p.ν * p.μ * (p.β - (p.γ + p.μ)) := by positivity
    rw [hQ']
    nlinarith
  have hQ'0 : 0 ≤ Q' := by rw [hQ']; positivity
  have h3 : hatA₃ p t ≤ p.β * Q' := by
    have e3 : hatA₃ p t = hatI p t * (2 * p.ν * hatI p t * (p.γ + p.μ) -
        p.ν * p.μ * (p.β - (p.γ + p.μ)) + (p.γ + p.μ) * (p.μ + t) + p.κ * t) := by
      rw [hatA₃]
    rw [e3]
    calc _ ≤ hatI p t * Q' := mul_le_mul_of_nonneg_left hQ hI.le
      _ ≤ p.β * Q' := mul_le_mul_of_nonneg_right hIβ hQ'0
  have hIt : 0 ≤ hatI p t * t ^ 2 := by positivity
  rw [hatY]
  rw [hQ'] at h3
  nlinarith

-- For admissible parameters with `R₀ > 1`, `ŷ` takes a value other than `ŷ(4 κ)` at some `t > 0`.
private lemma exists_hatY_ne {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    ∃ t, 0 < t ∧ hatY p t ≠ hatY p (4 * p.κ) := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  have hm : 0 < p.μ + p.κ := by positivity
  have hB : 0 ≤ p.β * (p.γ + p.μ + p.κ) := by positivity
  have hC : 0 ≤ p.β * (2 * p.ν * p.β * (p.γ + p.μ) + (p.γ + p.μ) * p.μ) := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = p.β * (p.γ + p.μ + p.κ) +
      p.β * (2 * p.ν * p.β * (p.γ + p.μ) + (p.γ + p.μ) * p.μ) + |hatY p (4 * p.κ)| + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = 4 * p.κ + 1 + K / (p.μ + p.κ) := ⟨_, rfl⟩
  have hKm : 0 ≤ K / (p.μ + p.κ) := by positivity
  have h4 : 4 * p.κ ≤ t₀ := by linarith
  have h1 : 1 ≤ t₀ := by linarith
  have hpos : 0 < t₀ := by linarith
  obtain ⟨a, ha, hat⟩ : t₀ ∈ (fun a => p.κ * a ^ 2 / (a - 1)) '' Ioi 1 := by
    rw [image_eta p.κ hκ]
    exact h4
  have ha' : 1 < a := ha
  have hat' : p.κ * a ^ 2 / (a - 1) = t₀ := hat
  obtain ⟨hI, hIβ⟩ := hatI_eta_mem hp h ha'
  rw [hat'] at hI hIβ
  have hge := hatY_ge hp h hpos hI hIβ.le
  refine ⟨t₀, hpos, ne_of_gt ?_⟩
  have h2 : K ≤ (p.μ + p.κ) * t₀ := by
    have : K / (p.μ + p.κ) ≤ t₀ := by linarith
    rw [div_le_iff₀ hm] at this
    linarith
  have h3 : K * t₀ ≤ (p.μ + p.κ) * t₀ ^ 2 := by nlinarith
  have h5 : (p.β * (2 * p.ν * p.β * (p.γ + p.μ) + (p.γ + p.μ) * p.μ) +
      |hatY p (4 * p.κ)| + 1) * 1 ≤ (p.β * (2 * p.ν * p.β * (p.γ + p.μ) + (p.γ + p.μ) * p.μ) +
      |hatY p (4 * p.κ)| + 1) * t₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hc := le_abs_self (hatY p (4 * p.κ))
  rw [hK] at h3
  nlinarith

-- For admissible parameters with `R₀ > 1`, `ŷ - ŷ(4 κ)` has no zero in a punctured neighborhood of
-- `4 κ`: by the isolated zeros of the analytic `ŷ`, as `ŷ` is analytic on `(0, ∞)` and not constant
-- there.
private lemma eventually_ne_hatY {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    ∀ᶠ t in 𝓝[≠] (4 * p.κ), hatY p t ≠ hatY p (4 * p.κ) := by
  have hκ4 : 0 < 4 * p.κ := by linarith [hp.κ_pos]
  have hg : AnalyticAt ℝ (fun t => hatY p t - hatY p (4 * p.κ)) (4 * p.κ) :=
    (analyticAt_hatY hp h hκ4).sub analyticAt_const
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    obtain ⟨t₀, ht₀, hne⟩ := exists_hatY_ne hp h
    have hon : AnalyticOnNhd ℝ (hatY p) (Ioi 0) := fun t ht => analyticAt_hatY hp h ht
    have heq := hon.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := hatY p (4 * p.κ))) isPreconnected_Ioi
      (show 4 * p.κ ∈ Ioi (0 : ℝ) from hκ4) (h0.mono fun t ht => sub_eq_zero.1 ht)
    exact hne (heq ht₀)
  · exact hne.mono fun t ht => sub_ne_zero.1 ht

-- For admissible parameters with `R₀ > 1`, `y(α) ≠ y(2)` for every `α ≠ 2` close enough to `2`.
private lemma eventually_stabilityFunction_ne {p : Params} (hp : p.Admissible) (h : 1 < R0 p) :
    ∀ᶠ a in 𝓝[≠] (2 : ℝ),
      stabilityFunction { p with α := a } ≠ stabilityFunction { p with α := 2 } := by
  set e : ℝ → ℝ := fun a => p.κ * a ^ 2 / (a - 1) with he
  have he2 : e 2 = 4 * p.κ := by
    simp only [he]
    norm_num
    ring
  have hcont : ContinuousAt e 2 := by
    simp only [he]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h12 : ∀ᶠ a in 𝓝 (2 : ℝ), 1 < a := lt_mem_nhds (by norm_num)
  have htend : Tendsto e (𝓝[≠] 2) (𝓝[≠] (4 * p.κ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← he2]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds h12, self_mem_nhdsWithin] with a ha ha2
      intro heq
      exact ha2 (((eta_facts p.κ hp.κ_pos ha).2.2.2).1 heq)
  have hy2 : stabilityFunction { p with α := 2 } = hatY p (4 * p.κ) := by
    rw [stabilityFunction_eq_hatY (admissible_withα hp one_lt_two), eta_withα p one_lt_two]
    rw [← he2]
    rfl
  filter_upwards [htend.eventually (eventually_ne_hatY hp h), nhdsWithin_le_nhds h12]
    with a ha ha1
  rw [stabilityFunction_eq_hatY (admissible_withα hp ha1), eta_withα p ha1, hy2]
  exact ha

/-! ### The main theorem -/

/-- **Equilibria, forward bifurcation and Routh–Hurwitz stability of the SIRWS model with an
asymmetric immunity partition** (Opoku-Sarkodie, Bartha, Polner and Röst, Section 2 and
Theorem 2.1). Let `p` be admissible parameters: `β, γ, μ, κ, ν > 0` and `α > 1`
(`Params.Admissible`). Let `ω = α / (α - 1)`, `R₀ = R0 p = β / (γ + μ)`, `ξ₀ = (1, 0, 0)` and
`ξ₊ = endemicEquilibrium p`, and call a state `(S, I, R)` feasible when `S, I, R ≥ 0` and
`S + I + R ≤ 1`. Write `p_b` for `p` with `β = b`, and `p^a` for `p` with `α = a`.

A state is `x : Fin 3 → ℝ` with `x 0 = S`, `x 1 = I` and `x 2 = R`, and an equilibrium is a zero of
`vectorField p`, the right-hand side of `S' = -β I S + ω κ W + μ (1 - S)`,
`I' = β I S - (γ + μ) I` and `R' = γ I - α κ R + ν β I W - μ R` with `W = 1 - S - I - R`: the
SIRWS model on the plane `S + I + R + W = 1`, the source's system (3). The linearization at a state
is the matrix of the derivative of `vectorField p` there; a state is linearly stable when every
complex eigenvalue of the linearization has negative real part, and linearly unstable when some
eigenvalue has positive real part. `endemicEquilibrium p` is the state `(S*, I*, R*)` with `S*` and
`I*` given by the formulas of item 2 and `R* = ((ω κ + μ) (1 - S*) - (γ + μ + ω κ) I*) / (ω κ)`
(in Lean the square root of a negative number is `0`), and `stabilityFunction p = a₁ a₂ - a₃`,
where `λ³ + a₁ λ² + a₂ λ + a₃` is the characteristic polynomial of the linearization at
`endemicEquilibrium p`.

1. *Reproduction number.* `R₀` is the spectral radius of the next-generation matrix `F V⁻¹` with
   `F = (β)` and `V = (γ + μ)`.
2. *Equilibria.* `ξ₀` is an equilibrium, and every equilibrium with `I = 0` is `ξ₀`. If `R₀ ≤ 1`,
   every feasible equilibrium is `ξ₀`. If `R₀ > 1`, `ξ₊ = (S*, I*, R*)` is an equilibrium with
   `S* = (γ + μ) / β` and `I* = (√((c₁ ν + c₂)² + c₃ ν) + c₁ ν - c₂) / (2 β ν (γ + μ))`, where
   `c₁ = μ (β - (γ + μ))`, `c₂ = (γ + μ) (α κ + ω κ) + μ (γ + μ) + α ω κ²` and
   `c₃ = 4 γ (β - (γ + μ)) α ω κ²`; it is positive (`S*, I*, R* > 0` and `S* + I* + R* < 1`), and
   every feasible equilibrium is `ξ₀` or `ξ₊`.
3. *Forward bifurcation.* `ξ₀` is linearly stable if `R₀ < 1` and linearly unstable if `R₀ > 1`.
   As `b` tends to `γ + μ`, the endemic equilibrium of `p_b` tends to `ξ₀`; for every `b` slightly
   above `γ + μ` it has `I > 0` and is linearly stable, and for every `b` slightly below `γ + μ` it
   is an equilibrium with `I < 0` that is linearly unstable.
4. *Stability of the endemic equilibrium.* If `R₀ > 1`, the characteristic polynomial of the
   linearization at `ξ₊` is `λ³ + a₁ λ² + a₂ λ + a₃` with `a₁, a₂, a₃ > 0`, and
   `stabilityFunction p = a₁ a₂ - a₃`. `ξ₊` is linearly stable iff `a₁ a₂ - a₃ > 0`, linearly
   unstable if `a₁ a₂ - a₃ < 0`, and if `a₁ a₂ - a₃ = 0` its eigenvalues are `-a₁`, `i √a₂` and
   `-i √a₂`, and `i √a₂` is a simple root of the characteristic polynomial.
5. *Partition symmetry.* For `a > 1`, with `ω = a / (a - 1)` the waning factor of `p^a`,
   `κ (a + ω) = κ a ω = κ a² / (a - 1) ≥ 4 κ`, with equality iff `a = 2`, and
   `a ↦ κ a² / (a - 1)` maps `(1, ∞)` onto `[4 κ, ∞)`. Some function `Y` satisfies
   `stabilityFunction p^a = Y (κ a² / (a - 1))` for every `a > 1`, and `a ↦ stabilityFunction p^a`
   is continuous on `(1, ∞)`. The map `a ↦ a / (a - 1)` is a bijection from `(1, 2)` onto
   `(2, ∞)`; for `a > 1`, the waning factor of `p^(a / (a - 1))` is `a`, the characteristic
   polynomials of the linearizations at the endemic equilibria of `p^a` and `p^(a / (a - 1))` are
   equal, and so are their values of `stabilityFunction` and their linear stability. If `R₀ > 1`,
   `a = 2` is a strict local extremum of `a ↦ stabilityFunction p^a`: a local extremum, with
   `stabilityFunction p^a ≠ stabilityFunction p^2` for every `a ≠ 2` close enough to `2`. -/
theorem equilibria_and_routhHurwitz_stability (p : Params) (hp : p.Admissible) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (p.β • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((p.γ + p.μ) • 1) = R0 p ∧
    vectorField p ![1, 0, 0] = 0 ∧
    (∀ x : Fin 3 → ℝ, vectorField p x = 0 → x 1 = 0 → x = ![1, 0, 0]) ∧
    (R0 p ≤ 1 → ∀ x : Fin 3 → ℝ, vectorField p x = 0 → 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      x 0 + x 1 + x 2 ≤ 1 → x = ![1, 0, 0]) ∧
    (1 < R0 p → vectorField p (endemicEquilibrium p) = 0 ∧
      endemicEquilibrium p 0 = (p.γ + p.μ) / p.β ∧
      endemicEquilibrium p 1 = (√((c₁ p * p.ν + c₂ p) ^ 2 + c₃ p * p.ν) + c₁ p * p.ν - c₂ p) /
        (2 * p.β * p.ν * (p.γ + p.μ)) ∧
      0 < endemicEquilibrium p 0 ∧ 0 < endemicEquilibrium p 1 ∧ 0 < endemicEquilibrium p 2 ∧
      endemicEquilibrium p 0 + endemicEquilibrium p 1 + endemicEquilibrium p 2 < 1 ∧
      ∀ x : Fin 3 → ℝ, vectorField p x = 0 → 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
        x 0 + x 1 + x 2 ≤ 1 → x = ![1, 0, 0] ∨ x = endemicEquilibrium p) ∧
    (R0 p < 1 → IsLinearlyStable p ![1, 0, 0]) ∧
    (1 < R0 p → IsLinearlyUnstable p ![1, 0, 0]) ∧
    Tendsto (fun b => endemicEquilibrium { p with β := b }) (𝓝 (p.γ + p.μ)) (𝓝 ![1, 0, 0]) ∧
    (∀ᶠ b in 𝓝[>] (p.γ + p.μ), 0 < endemicEquilibrium { p with β := b } 1 ∧
      IsLinearlyStable { p with β := b } (endemicEquilibrium { p with β := b })) ∧
    (∀ᶠ b in 𝓝[<] (p.γ + p.μ),
      vectorField { p with β := b } (endemicEquilibrium { p with β := b }) = 0 ∧
      endemicEquilibrium { p with β := b } 1 < 0 ∧
      IsLinearlyUnstable { p with β := b } (endemicEquilibrium { p with β := b })) ∧
    (1 < R0 p →
      let χ := (linearization p (endemicEquilibrium p)).charpoly
      χ = X ^ 3 + C (χ.coeff 2) * X ^ 2 + C (χ.coeff 1) * X + C (χ.coeff 0) ∧
      0 < χ.coeff 2 ∧ 0 < χ.coeff 1 ∧ 0 < χ.coeff 0 ∧
      stabilityFunction p = χ.coeff 2 * χ.coeff 1 - χ.coeff 0 ∧
      (IsLinearlyStable p (endemicEquilibrium p) ↔ 0 < stabilityFunction p) ∧
      (stabilityFunction p < 0 → IsLinearlyUnstable p (endemicEquilibrium p)) ∧
      (stabilityFunction p = 0 →
        (∀ z : ℂ, z ∈ spectrum ℂ ((linearization p (endemicEquilibrium p)).map (algebraMap ℝ ℂ)) ↔
          z = -(χ.coeff 2 : ℂ) ∨ z = (√(χ.coeff 1) : ℂ) * Complex.I ∨
            z = -((√(χ.coeff 1) : ℂ) * Complex.I)) ∧
        (χ.map (algebraMap ℝ ℂ)).rootMultiplicity ((√(χ.coeff 1) : ℂ) * Complex.I) = 1)) ∧
    (∀ a : ℝ, 1 < a → p.κ * (a + omega { p with α := a }) = p.κ * a ^ 2 / (a - 1) ∧
      p.κ * (a * omega { p with α := a }) = p.κ * a ^ 2 / (a - 1) ∧
      4 * p.κ ≤ p.κ * a ^ 2 / (a - 1) ∧ (p.κ * a ^ 2 / (a - 1) = 4 * p.κ ↔ a = 2)) ∧
    (fun a => p.κ * a ^ 2 / (a - 1)) '' Ioi 1 = Ici (4 * p.κ) ∧
    (∃ Y : ℝ → ℝ, ∀ a : ℝ, 1 < a →
      stabilityFunction { p with α := a } = Y (p.κ * a ^ 2 / (a - 1))) ∧
    ContinuousOn (fun a => stabilityFunction { p with α := a }) (Ioi 1) ∧
    BijOn (fun a : ℝ => a / (a - 1)) (Ioo 1 2) (Ioi 2) ∧
    (∀ a : ℝ, 1 < a → omega { p with α := a / (a - 1) } = a ∧
      (linearization { p with α := a / (a - 1) }
          (endemicEquilibrium { p with α := a / (a - 1) })).charpoly =
        (linearization { p with α := a } (endemicEquilibrium { p with α := a })).charpoly ∧
      stabilityFunction { p with α := a / (a - 1) } = stabilityFunction { p with α := a } ∧
      (IsLinearlyStable { p with α := a / (a - 1) }
          (endemicEquilibrium { p with α := a / (a - 1) }) ↔
        IsLinearlyStable { p with α := a } (endemicEquilibrium { p with α := a }))) ∧
    (1 < R0 p → IsLocalExtr (fun a => stabilityFunction { p with α := a }) 2 ∧
      ∀ᶠ a in 𝓝[≠] (2 : ℝ),
        stabilityFunction { p with α := a } ≠ stabilityFunction { p with α := 2 }) := by
  obtain ⟨hβ, hγ, hμ, hκ, hα, hν⟩ := hp.facts
  -- The swap `α ↦ α / (α - 1)` keeps `η`, hence the characteristic polynomial.
  have hswap : ∀ a : ℝ, 1 < a →
      (linearization { p with α := a / (a - 1) }
          (endemicEquilibrium { p with α := a / (a - 1) })).charpoly =
        (linearization { p with α := a } (endemicEquilibrium { p with α := a })).charpoly := by
    intro a ha
    have ha' : 1 < a / (a - 1) := by
      rw [one_lt_div (by linarith)]
      linarith
    rw [charpoly_endemic_hat (admissible_withα hp ha'),
      charpoly_endemic_hat (admissible_withα hp ha), eta_swap p ha]
    rfl
  refine ⟨nextGenerationMatrix_R0_eq hp, vectorField_diseaseFree p,
    fun x hx hI => eq_diseaseFree_of_infected_eq_zero hp hx hI,
    fun h x hx _ hI _ _ => eq_diseaseFree_of_R0_le_one hp h hx hI, fun h => ?_,
    isLinearlyStable_diseaseFree hp, isLinearlyUnstable_diseaseFree hp,
    tendsto_endemicEquilibrium_withβ hp, eventually_isLinearlyStable_withβ hp,
    eventually_isLinearlyUnstable_withβ hp, fun h => ?_, fun a ha => ?_, image_eta p.κ hκ,
    ⟨hatY p, fun a ha => ?_⟩, continuousOn_stabilityFunction hp, bijOn_swap, fun a ha => ?_,
    fun h => ⟨isLocalExtr_stabilityFunction hp h, eventually_stabilityFunction_ne hp h⟩⟩
  · -- the endemic equilibrium
    obtain ⟨hx, hI, hR, hW⟩ := endemic_facts hp h
    refine ⟨hx, rfl, rfl, (by change 0 < (p.γ + p.μ) / p.β; positivity), hI, hR, ?_,
      fun x hx' _ hI' _ _ => ?_⟩
    · have : endemicWaning p = 1 - endemicEquilibrium p 0 - endemicEquilibrium p 1 -
          endemicEquilibrium p 2 := rfl
      linarith
    · rcases hI'.lt_or_eq with hI' | hI'
      · exact Or.inr (eq_endemicEquilibrium hp h hx' hI')
      · exact Or.inl (eq_diseaseFree_of_infected_eq_zero hp hx' hI'.symm)
  · -- Routh–Hurwitz
    have hχ := charpoly_linearization_endemicEquilibrium hp
    have c2 : (linearization p (endemicEquilibrium p)).charpoly.coeff 2 = charCoeff₁ p := by
      rw [hχ]; simp [coeff_X_pow]
    have c1 : (linearization p (endemicEquilibrium p)).charpoly.coeff 1 = charCoeff₂ p := by
      rw [hχ]; simp [coeff_C, coeff_X_pow]
    have c0 : (linearization p (endemicEquilibrium p)).charpoly.coeff 0 = charCoeff₃ p := by
      rw [hχ]; simp [coeff_X, coeff_C, coeff_X_pow]
    obtain ⟨h₁, h₂, h₃⟩ := coef_pos hp h
    simp only [c2, c1, c0]
    refine ⟨hχ, h₁, h₂, h₃, stabilityFunction_eq hp, isLinearlyStable_endemic_iff hp h,
      isLinearlyUnstable_endemic hp h, fun hy => ?_⟩
    obtain ⟨-, hroots, hmult⟩ := hopf_endemic hp h hy
    exact ⟨hroots, hmult⟩
  · -- `η`
    have ⟨e1, e2, e3, e4⟩ := eta_facts p.κ hκ ha
    exact ⟨e1, e2, e3, e4⟩
  · -- `y` through `η`
    rw [stabilityFunction_eq_hatY (admissible_withα hp ha), eta_withα p ha, hatY_withα]
  · -- the swap
    have ha' : 1 < a / (a - 1) := by
      rw [one_lt_div (by linarith)]
      linarith
    have hc := hswap a ha
    refine ⟨omega_swap p ha, hc, ?_, ?_⟩
    · rw [stabilityFunction, stabilityFunction, hc]
    · simp only [IsLinearlyStable, Matrix.IsHurwitz, Matrix.mem_spectrum_iff_isRoot_charpoly,
        Matrix.charpoly_map, hc]

end Domains.Biology.Epidemiology.SIRWSImmunityPartition
