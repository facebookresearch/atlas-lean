/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Pairwise SIRS equations on a regular network

The pair approximation closes the SIRS epidemic equations on a regular network and gives an edge
reproduction number which differs from the SIR threshold when immunity wanes.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PairwiseSIRSRegularNetworkWanted

open Filter Set
open scoped Topology

/-- Parameters of the pairwise SIRS model on a regular network. -/
structure Params where
  /-- The common node degree. -/
  degree : ℕ
  /-- The infection rate along an `S`–`I` edge. -/
  transmission : ℝ
  /-- The recovery rate of infected nodes. -/
  recovery : ℝ
  /-- The rate at which recovered nodes lose immunity. -/
  waning : ℝ

namespace Params

/-- The parameter assumptions: the common degree exceeds two, infection and recovery rates are
positive, and the immunity-loss rate is nonnegative. -/
def Admissible (p : Params) : Prop :=
  2 < p.degree ∧ 0 < p.transmission ∧ 0 < p.recovery ∧ 0 ≤ p.waning

end Params

/-- Coordinates `0`, `1`, `2`, `3`, `4` are respectively the normalized quantities
`[S]`, `[I]`, `[SS]`, `[SI]`, `[II]`; equal-state edges are counted twice. -/
abbrev State := Fin 5 → ℝ

/-- The pair closure `[XYZ] ≈ ((n - 1) / n) [XY][YZ] / [Y]`. Real division has its standard
Lean value at `[Y] = 0`; on the feasible set the adjacent edge coordinates then vanish. -/
noncomputable def pairClosure (p : Params) (XY YZ Y : ℝ) : ℝ :=
  (((p.degree : ℝ) - 1) / p.degree) * (XY * YZ / Y)

/-- The closed five-dimensional pairwise SIRS vector field, in coordinates
`([S], [I], [SS], [SI], [II])`:

* `[S]' = -β[SI] + ε(1 - [S] - [I])`,
* `[I]' = β[SI] - γ[I]`,
* `[SS]' = 2ε(n[S] - [SS] - [SI]) - 2β C([SS], [SI], [S])`,
* `[SI]' = -(γ + β)[SI] + ε(n[I] - [SI] - [II]) +
  β(C([SS], [SI], [S]) - C([SI], [SI], [S]))`,
* `[II]' = 2β[SI] - 2γ[II] + 2β C([SI], [SI], [S])`,

where `C` is `pairClosure p`. -/
noncomputable def field (p : Params) (x : State) : State :=
  ![-p.transmission * x 3 + p.waning * (1 - x 0 - x 1),
    p.transmission * x 3 - p.recovery * x 1,
    2 * p.waning * ((p.degree : ℝ) * x 0 - x 2 - x 3) -
      2 * p.transmission * pairClosure p (x 2) (x 3) (x 0),
    -(p.recovery + p.transmission) * x 3 +
      p.waning * ((p.degree : ℝ) * x 1 - x 3 - x 4) +
      p.transmission * (pairClosure p (x 2) (x 3) (x 0) -
        pairClosure p (x 3) (x 3) (x 0)),
    2 * p.transmission * x 3 - 2 * p.recovery * x 4 +
      2 * p.transmission * pairClosure p (x 3) (x 3) (x 0)]

/-- The nonnegative feasible set with the node and edge degree constraints. -/
def stateSpace (p : Params) : Set State :=
  {x | (∀ k, 0 ≤ x k) ∧ x 0 + x 1 ≤ 1 ∧
    x 2 + x 3 ≤ (p.degree : ℝ) * x 0 ∧
    x 3 + x 4 ≤ (p.degree : ℝ) * x 1}

/-- A forward solution of the closed pairwise SIRS system. -/
def IsSolution (p : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ => field p) (Ici 0)

/-- Global forward existence and uniqueness on the feasible set, together with forward
invariance of that set. -/
def IsWellPosedOnStateSpace (p : Params) : Prop :=
  ∀ x₀ ∈ stateSpace p, ∃ x : ℝ → State, x 0 = x₀ ∧ IsSolution p x ∧
    (∀ t, 0 ≤ t → x t ∈ stateSpace p) ∧
    ∀ y : ℝ → State, y 0 = x₀ → IsSolution p y →
      (∀ t, 0 ≤ t → y t ∈ stateSpace p) → EqOn y x (Ici 0)

/-- The disease-free state `([S], [I], [SS], [SI], [II]) = (1, 0, n, 0, 0)`. -/
noncomputable def diseaseFree (p : Params) : State :=
  ![1, 0, (p.degree : ℝ), 0, 0]

/-- Instability relative to feasible states: arbitrarily close feasible initial conditions have a
forward solution which leaves one fixed neighbourhood. -/
def IsUnstable (p : Params) (e : State) : Prop :=
  ∃ η > 0, ∀ δ > 0, ∃ x₀ ∈ stateSpace p, dist x₀ e < δ ∧
    ∃ x : ℝ → State, x 0 = x₀ ∧ IsSolution p x ∧
      ∃ t : ℝ, 0 ≤ t ∧ η ≤ dist (x t) e

/-- The pairwise SIR basic reproduction number `R₀ = β(n - 2) / γ`. -/
noncomputable def pairwiseSIRR0 (p : Params) : ℝ :=
  p.transmission * ((p.degree : ℝ) - 2) / p.recovery

/-- The equivalent pairwise SIR edge threshold `R₁ = β(n - 1) / (β + γ)`. -/
noncomputable def pairwiseSIRR1 (p : Params) : ℝ :=
  p.transmission * ((p.degree : ℝ) - 1) / (p.transmission + p.recovery)

/-- The new-infection matrix `M` on the infected edge coordinates `[SI]`, `[II] / 2`, `[IR]`.
Only an `SI` edge produces new infected edges, at rate `β(n - 1)`. -/
noncomputable def nextGenF (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![p.transmission * ((p.degree : ℝ) - 1), 0, 0],
    ![0, 0, 0], ![0, 0, 0]]

/-- The transition matrix `V` on `[SI]`, `[II] / 2`, `[IR]`, so that the linearization at the
disease-free state is `M - V`. -/
noncomputable def nextGenV (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![p.recovery + p.transmission, 0, -p.waning],
    ![-p.transmission, 2 * p.recovery, 0],
    ![0, -2 * p.recovery, p.recovery + p.waning]]

/-- The spectral radius `ρ(M V⁻¹)` of the pairwise SIRS next-generation matrix. -/
noncomputable def edgeReproductionNumber (p : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (nextGenF p) (nextGenV p)

/-- The closed form
`β(n - 1)(γ + ε) / (γ(γ + β + ε))` of the SIRS edge reproduction number. -/
noncomputable def edgeReproductionFormula (p : Params) : ℝ :=
  p.transmission * ((p.degree : ℝ) - 1) * (p.recovery + p.waning) /
    (p.recovery * (p.recovery + p.transmission + p.waning))

/-- The leading susceptible coordinate of the endemic equilibrium as the waning rate tends to
zero. -/
noncomputable def endemicSusceptibleLeading (p : Params) : ℝ :=
  ((p.degree : ℝ) - 1) * (p.recovery + p.transmission) /
    ((((p.degree : ℝ) ^ 2 - p.degree - 1) * p.transmission) - p.recovery)

/-- The coefficient of the waning rate in the infected coordinate of the endemic equilibrium. -/
noncomputable def endemicInfectedLeading (p : Params) : ℝ :=
  (p.degree : ℝ) * (p.transmission * ((p.degree : ℝ) - 2) - p.recovery) /
    (p.recovery *
      ((((p.degree : ℝ) ^ 2 - p.degree - 1) * p.transmission) - p.recovery))

/-- **Pairwise SIRS equations and the edge reproduction number.** On a regular network of degree
`n > 2`, with positive transmission and recovery rates and nonnegative immunity-loss rate, the
closed pairwise system is globally well posed on its forward-invariant convex feasible set.

As the immunity-loss rate tends to zero from above, the edge reproduction number tends to the SIR
quantity `β(n - 1) / (β + γ)`. Its comparison with one agrees both with
`R₀ = β(n - 2) / γ` and with the comparison of `β(n - 2)` and `γ`. For every nonnegative
immunity-loss rate its value is `β(n - 1)(γ + ε) / (γ(γ + β + ε))`.

If `R₀ > 1`, then for every sufficiently small positive immunity-loss rate there are exactly two
feasible equilibria: the disease-free state, which is unstable, and one endemic state. Uniformly
for those rates, the endemic susceptible coordinate is its displayed leading constant up to
`O(ε)`, and its infected coordinate is `ε` times its displayed leading coefficient up to
`O(ε²)`.

Source: H. Jardón-Kojakhmetov, C. Kuehn, A. Pugliese and M. Sensi, "A geometric analysis of the
SIRS epidemiological model on a homogeneous network", Journal of Mathematical Biology 83 (2021),
equations (1)–(12), Remark 1, Proposition 1, Lemma 2, Proposition 4 with equation (31), and
Remark 6, https://doi.org/10.1007/s00285-021-01664-5. -/
public theorem_wanted pairwise_sirs_equations_and_edge_reproduction_number
    (p : Params) (hp : p.Admissible) :
    Convex ℝ (stateSpace p) ∧
    IsWellPosedOnStateSpace p ∧
    edgeReproductionNumber p = edgeReproductionFormula p ∧
    Tendsto (fun ε : ℝ => edgeReproductionNumber { p with waning := ε })
      (𝓝[>] 0) (𝓝 (pairwiseSIRR1 p)) ∧
    (pairwiseSIRR0 p < 1 ↔ pairwiseSIRR1 p < 1) ∧
    (pairwiseSIRR0 p = 1 ↔ pairwiseSIRR1 p = 1) ∧
    (1 < pairwiseSIRR0 p ↔ 1 < pairwiseSIRR1 p) ∧
    (pairwiseSIRR1 p < 1 ↔
      p.transmission * ((p.degree : ℝ) - 2) < p.recovery) ∧
    (pairwiseSIRR1 p = 1 ↔
      p.transmission * ((p.degree : ℝ) - 2) = p.recovery) ∧
    (1 < pairwiseSIRR1 p ↔
      p.recovery < p.transmission * ((p.degree : ℝ) - 2)) ∧
    (1 < pairwiseSIRR0 p →
      ∃ ε₀ > 0, ∃ CS ≥ 0, ∃ CI ≥ 0, ∃ endemic : ℝ → State,
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          let pε := { p with waning := ε }
          field pε (diseaseFree pε) = 0 ∧ diseaseFree pε ∈ stateSpace pε ∧
          field pε (endemic ε) = 0 ∧ endemic ε ∈ stateSpace pε ∧ 0 < endemic ε 1 ∧
          (∀ y ∈ stateSpace pε, field pε y = 0 →
            y = diseaseFree pε ∨ y = endemic ε) ∧
          IsUnstable pε (diseaseFree pε) ∧
          |endemic ε 0 - endemicSusceptibleLeading p| ≤ CS * ε ∧
          |endemic ε 1 - ε * endemicInfectedLeading p| ≤ CI * ε ^ 2)

end WantedExt.Biology.Epidemiology.PairwiseSIRSRegularNetworkWanted
