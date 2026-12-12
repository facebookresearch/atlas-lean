/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The discrete-time SEIR model as a regular quadratic stochastic operator

Let `x, y, u, v` be the population fractions of susceptible, exposed, infectious and recovered
individuals in a closed population, `x + y + u + v = 1`, with transmission rate `β ≥ 0`,
relative infectiousness `q ≥ 0` of exposed individuals, progression rate `a > 0` and removal rate
`b > 0`. The explicit Euler step of the SEIR system is the map `step` on the simplex (the state
order is `x, y, u, v`):

`x' = x - β x (u + q y)`, `y' = y - a y + β x (u + q y)`, `u' = u - b u + a y`, `v' = v + b u`.

A quadratic stochastic operator on the simplex is a map `x'_k = ∑_{i,j} P_{ij,k} x_i x_j` with
`P_{ij,k} = P_{ji,k} ≥ 0` and `∑_k P_{ij,k} = 1` (`IsQuadraticStochasticOperator`); it is regular if
`lim_{n → ∞} F^n(λ)` exists for every starting point `λ` of the simplex (`IsRegular`).

The step size of the explicit Euler scheme is `1`: this is how the discrete-time model is read here,
not the source's wording.

Source: U. A. Rozikov and S. K. Shoyimardonov, "An application of discrete-time SEIR model to the
COVID-19 spread", arXiv:2105.00238v1 (2021), Definition 1, Propositions 1 (invariance) and 2
(regularity), Proposition 3 (fixed points, display (11)) and Lemma 1, Lemmas 2–3, Theorem 1 and
Proposition 4 (limits of trajectories), <https://doi.org/10.48550/arXiv.2105.00238>; refereed
version, Journal of Applied Nonlinear Dynamics (2023), <https://doi.org/10.5890/jand.2023.06.010>
(numbering as in arXiv v1, not checked against the refereed version).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SEIRQuadraticOperatorWanted

open Filter Topology Polynomial Module

/-- The simplex `S³`: nonnegative states `(x, y, u, v)` with `x + y + u + v = 1`. -/
def simplex : Set (Fin 4 → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}

/-- The explicit Euler step `V` of the discrete-time SEIR model, on states `z = (x, y, u, v)`:
`x' = x - β x (u + q y)`, `y' = y - a y + β x (u + q y)`, `u' = u - b u + a y`,
`v' = v + b u`. -/
def step (a b β q : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 - β * z 0 * (z 2 + q * z 1),
    z 1 - a * z 1 + β * z 0 * (z 2 + q * z 1),
    z 2 - b * z 2 + a * z 1,
    z 3 + b * z 2]

/-- The point `Λ(α) = (α, 0, 0, 1 - α)` of the edge `{y = u = 0}`. -/
def edgePoint (α : ℝ) : Fin 4 → ℝ := ![α, 0, 0, 1 - α]

/-- The threshold `a b / (β (a + b q))` for the susceptible fraction, Lemma 1 and Theorem 1 of
Rozikov and Shoyimardonov. -/
noncomputable def threshold (a b β q : ℝ) : ℝ := a * b / (β * (a + b * q))

/-- The transverse block `[[1 - a + β α q, β α], [a, 1 - b]]` of the linearization at `Λ(α)`. -/
def transverseBlock (a b β q α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - a + β * α * q, β * α; a, 1 - b]

/-- A **quadratic stochastic operator** on the simplex `S³`: a map
`F(z)_k = ∑_{i,j} P_{ij,k} z_i z_j` with `P_{ij,k} = P_{ji,k} ≥ 0` and `∑_k P_{ij,k} = 1`. -/
def IsQuadraticStochasticOperator (F : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  ∃ P : Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ i j k, P i j k = P j i k) ∧ (∀ i j k, 0 ≤ P i j k) ∧
    (∀ i j, ∑ k, P i j k = 1) ∧
    ∀ z ∈ simplex, ∀ k, F z k = ∑ i, ∑ j, P i j k * z i * z j

/-- A map `F` is **regular** on the simplex when `lim_{n → ∞} F^n(λ)` exists for every
`λ` of the simplex. -/
def IsRegular (F : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  ∀ z ∈ simplex, ∃ L, Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝 L)

/-- **The discrete-time SEIR model is a regular quadratic stochastic operator** (Rozikov and
Shoyimardonov). Let `a, b > 0`, `β, q ≥ 0`.

1. (Invariance) `V` maps the simplex into itself if and only if `a, b, β ≤ 1` and `β q ≤ 1`.
2. Under these conditions `V` is a quadratic stochastic operator and is regular.
3. (Fixed points) The fixed points in the simplex are exactly the points `Λ(α)`, `α ∈ [0, 1]`.
4. (Linearization at `Λ(α)`) The Jacobian has the eigenvalue `1` (Proposition 3: the fixed points
   are non-hyperbolic), and its other eigenvalues are the two real eigenvalues `μ₁ ≤ μ₂` of the
   transverse block. The smaller has modulus at most `1`, and less than `1` unless
   `a = b = β = α = 1` and `q = 0`. The source's Lemma 1 states `|μ₁| < 1` for every `α`; that is
   false at this corner, where the transverse eigenvalues are `±1`, and the source does not prove
   the exception stated here. For `β > 0`, the larger has modulus less than, equal to or greater
   than `1` according as `α` is less than, equal to or greater than the threshold
   `a b / (β (a + b q))`.
5. (Epidemic burn-out) Every trajectory that does not start at a fixed point converges to a point
   `(x̄, 0, 0, 1 - x̄)` of the edge (Theorem 1), with `x̄` below the threshold for `β > 0`; for
   `β = 0` the limit is `x̄ = x⁰` (Proposition 4).

Source: Rozikov and Shoyimardonov (2021), Definition 1, Propositions 1–4, Lemmas 1–3 and
Theorem 1, <https://doi.org/10.48550/arXiv.2105.00238>; the exception to Lemma 1 is not in the
source. No definition of a quadratic stochastic operator on the simplex exists in the repository
(`MathlibExt.Probability.CentredQuadraticStochasticOperator` concerns a different operator on
probability measures). -/
theorem_wanted seir_regular_quadratic_stochastic_operator {a b β q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 ≤ β) (hq : 0 ≤ q) :
    ((∀ z ∈ simplex, step a b β q z ∈ simplex) ↔
      (a ≤ 1 ∧ b ≤ 1 ∧ β ≤ 1 ∧ β * q ≤ 1)) ∧
    (a ≤ 1 → b ≤ 1 → β ≤ 1 → β * q ≤ 1 →
      IsQuadraticStochasticOperator (step a b β q) ∧ IsRegular (step a b β q) ∧
      (∀ z ∈ simplex,
        step a b β q z = z ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, z = edgePoint α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        ∃ μ₁ μ₂ : ℝ, μ₁ ≤ μ₂ ∧
          (transverseBlock a b β q α).charpoly = (X - C μ₁) * (X - C μ₂) ∧
          Module.End.HasEigenvalue (fderiv ℝ (step a b β q) (edgePoint α)).toLinearMap 1 ∧
          Module.End.HasEigenvalue (fderiv ℝ (step a b β q) (edgePoint α)).toLinearMap μ₁ ∧
          Module.End.HasEigenvalue (fderiv ℝ (step a b β q) (edgePoint α)).toLinearMap μ₂ ∧
          (∀ c : ℝ, Module.End.HasEigenvalue
            (fderiv ℝ (step a b β q) (edgePoint α)).toLinearMap c → c = 1 ∨ c = μ₁ ∨ c = μ₂) ∧
          |μ₁| ≤ 1 ∧
          (a = 1 ∧ b = 1 ∧ β = 1 ∧ α = 1 ∧ q = 0 ∨ |μ₁| < 1) ∧
          (0 < β → (|μ₂| < 1 ↔ α < threshold a b β q) ∧ (|μ₂| = 1 ↔ α = threshold a b β q) ∧
            (1 < |μ₂| ↔ threshold a b β q < α))) ∧
      (∀ z ∈ simplex, step a b β q z ≠ z →
        ∃ xs : ℝ, Tendsto (fun n : ℕ => (step a b β q)^[n] z) atTop (𝓝 (edgePoint xs)) ∧
          (0 < β → xs < threshold a b β q) ∧ (β = 0 → xs = z 0)))

end WantedExt.Biology.Epidemiology.SEIRQuadraticOperatorWanted
