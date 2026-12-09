/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Producer.CostFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Economics.DistortedEquilibriumWanted

open scoped BigOperators

structure EquilibriumData (S : ℕ) where
  P : Fin S → ℝ
  W : ℝ
  Q : Fin S → ℝ
  Li : Fin S → ℝ
  M : Matrix (Fin S) (Fin S) ℝ
  Yi : Fin S → ℝ
  Y : ℝ
  C : ℝ

structure DerivedData (S : ℕ) where
  Ω : Matrix (Fin S) (Fin S) ℝ
  ωL : Fin S → ℝ
  β : Fin S → ℝ
  γ : Fin S → ℝ
  sigma : Matrix (Fin S) (Fin S) ℝ
  σL : Fin S → ℝ
  μ : Option (Fin S → ℝ)
  ξ : Option (Fin S → ℝ)
  Ωhat : Matrix (Fin S) (Fin S) ℝ
  ωFhat : Fin S → ℝ

structure DistortedEquilibriumSpecification (S : ℕ) where
  IsEquilibrium : EquilibriumData S → Prop
  derived : EquilibriumData S → DerivedData S

def unitRequirement {S : ℕ} (z : Fin S → ℝ)
    (Fi : Fin S → (Fin (S + 1) → ℝ) → ℝ) (i : Fin S) :
    Set (Fin (S + 1) → ℝ) :=
  {u | 0 ≤ u ∧ 1 ≤ z i * Fi i u}

def shadowPrices {S : ℕ} (χ : Matrix (Fin S) (Fin S) ℝ)
    (e : EquilibriumData S) (i : Fin S) : Fin (S + 1) → ℝ :=
  Fin.cons e.W (fun j => (1 + χ i j) * e.P j)

/-- **Distorted equilibrium.** There are finitely many sectors `Fin S` and labor supply
`L > 0`. On the nonnegative orthants, final production `F` is differentiable,
degree-one homogeneous, strictly increasing in each coordinate, and concave; sector
technologies `Fi i` are continuously differentiable, degree-one homogeneous, and concave.
Productivities satisfy `z i > 0`, and distortions satisfy `χ i j ≥ 0`.

An equilibrium has real prices `P`, wage `W > 0`, and nonnegative quantities, with
`Y = F Yi` and `Q i = z i * Fi i (Fin.cons (Li i) (M i))`. The final-good price is one.
For each sector, `P i` is the attained minimum unit cost at shadow prices
`(W, ((1 + χ i j) * P j)_j)` over nonnegative `u` with `z i * Fi i u ≥ 1`, and actual
inputs equal `Q i • u` for a minimizing bundle. Final marginal products equal prices,
`Q j = Yi j + ∑ i, M i j`, and `L = ∑ i, Li i`. Consumption is `C = W * L`, and
nonrebated distortion payments satisfy `∑ i, ∑ j, χ i j * P j * M i j = Y - W * L`.
Marginal products are derivatives within the nonnegative orthants.

For equilibria with every `Q i > 0`, the derived data satisfy
`Ω i j = P j * M i j / (P i * Q i)`, `ωL i = W * Li i / (P i * Q i)`,
`β j = P j * Yi j / Y`, and `γ i = P i * Q i / (W * L)`.
Production elasticities are literal derivatives of `log (Fi i)` with respect to the
logarithm of the selected input, represented by replacing that input by `exp t` and
differentiating at its logarithm. Their value at a zero input is defined to be zero.
Influence is `μᵀ = βᵀ (I - Σ)⁻¹` when `IsUnit (I - Σ).det`; influence and centrality
are `none` otherwise. Centrality is `ξ i = μ i / γ i` when influence is defined.
Demand shares are `Ωhat i j = M i j / Q j` and `ωFhat j = Yi j / Q j`.
All divisions use Lean's real division, including `a / 0 = 0`; no additional positivity
of prices or final output is imposed. The specification defines which data qualify;
it does not assert existence of an equilibrium for every economy.

Source: E. Liu, "Industrial policies in production networks", The Quarterly Journal of
Economics 134(4):1883–1948, 2019, https://doi.org/10.1093/qje/qjz024:
Section II, equations (2)–(4) and Definition 1 (pp. 1889–1892); Section II.C (p. 1893)
and Definition 2 (p. 1894); Section IV, the input-output demand matrix (p. 1908). -/
public def_wanted distortedEquilibrium
    (S : ℕ) (L : ℝ) (hL : 0 < L)
    (F : (Fin S → ℝ) → ℝ)
    (hFdiff : DifferentiableOn ℝ F (Set.Ici 0))
    (hFhom : ∀ t : ℝ, 0 < t → ∀ x : Fin S → ℝ, 0 ≤ x → F (t • x) = t * F x)
    (hFstrict : ∀ x : Fin S → ℝ, 0 ≤ x → ∀ j : Fin S,
      StrictMonoOn (fun t : ℝ => F (Function.update x j t)) (Set.Ici 0))
    (hFconcave : ConcaveOn ℝ (Set.Ici 0) F)
    (z : Fin S → ℝ) (hz : ∀ i, 0 < z i)
    (Fi : Fin S → (Fin (S + 1) → ℝ) → ℝ)
    (hFidiff : ∀ i, ContDiffOn ℝ 1 (Fi i) (Set.Ici 0))
    (hFihom : ∀ i, ∀ t : ℝ, 0 < t → ∀ u : Fin (S + 1) → ℝ,
      0 ≤ u → Fi i (t • u) = t * Fi i u)
    (hFiconcave : ∀ i, ConcaveOn ℝ (Set.Ici 0) (Fi i))
    (χ : Matrix (Fin S) (Fin S) ℝ) (hχ : ∀ i j, 0 ≤ χ i j) :
    { spec : DistortedEquilibriumSpecification S //
      (∀ e : EquilibriumData S, spec.IsEquilibrium e ↔
        0 < e.W ∧ 0 ≤ e.Q ∧ 0 ≤ e.Li ∧ (∀ i j, 0 ≤ e.M i j) ∧ 0 ≤ e.Yi ∧
        0 ≤ e.Y ∧ 0 ≤ e.C ∧
        e.Y = F e.Yi ∧
        (∀ i, e.Q i = z i * Fi i (Fin.cons (e.Li i) (e.M i))) ∧
        (∀ i, e.P i = MathlibExt.Economics.Producer.costFn
          (unitRequirement z Fi i) (shadowPrices χ e i) ∧
          ∃ u ∈ unitRequirement z Fi i,
            IsLeast ((fun v => shadowPrices χ e i ⬝ᵥ v) '' unitRequirement z Fi i)
              (e.P i) ∧
            shadowPrices χ e i ⬝ᵥ u = e.P i ∧
            Fin.cons (e.Li i) (e.M i) = e.Q i • u) ∧
        (∀ j, fderivWithin ℝ F (Set.Ici 0) e.Yi (Pi.single j 1) = e.P j) ∧
        (∀ j, e.Q j = e.Yi j + ∑ i, e.M i j) ∧
        L = ∑ i, e.Li i ∧
        e.C = e.W * L ∧
        (∑ i, ∑ j, χ i j * e.P j * e.M i j) = e.Y - e.W * L) ∧
      (∀ e : EquilibriumData S, spec.IsEquilibrium e → (∀ i, 0 < e.Q i) →
        let d := spec.derived e
        (∀ i j, d.Ω i j = e.P j * e.M i j / (e.P i * e.Q i)) ∧
        (∀ i, d.ωL i = e.W * e.Li i / (e.P i * e.Q i)) ∧
        (∀ j, d.β j = e.P j * e.Yi j / e.Y) ∧
        (∀ i, d.γ i = e.P i * e.Q i / (e.W * L)) ∧
        (∀ i j, d.sigma i j = if 0 < e.M i j then
          deriv (fun t : ℝ => Real.log
            (Fi i (Fin.cons (e.Li i) (Function.update (e.M i) j (Real.exp t)))))
              (Real.log (e.M i j)) else 0) ∧
        (∀ i, d.σL i = if 0 < e.Li i then
          deriv (fun t : ℝ => Real.log (Fi i (Fin.cons (Real.exp t) (e.M i))))
            (Real.log (e.Li i)) else 0) ∧
        (d.μ = none ↔ ¬ IsUnit (1 - d.sigma).det) ∧
        (IsUnit (1 - d.sigma).det → d.μ = some (Matrix.vecMul d.β (1 - d.sigma)⁻¹)) ∧
        d.ξ = d.μ.map (fun μ i => μ i / d.γ i) ∧
        (∀ i j, d.Ωhat i j = e.M i j / e.Q j) ∧
        (∀ j, d.ωFhat j = e.Yi j / e.Q j)) }

end WantedExt.Economics.DistortedEquilibriumWanted
