/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Basic and effective reproduction numbers of the θ-SEIHRD model -/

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
public theorem_wanted R0_eq (θ ω : ℝ) (β γ : Fin 5 → ℝ)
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

end WantedExt.Biology.ThetaSEIHRDReproductionNumberWanted
