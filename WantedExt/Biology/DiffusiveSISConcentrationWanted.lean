/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Infection concentrates at the highest-risk points of the diffusive SIS model

On `(0, L)` with homogeneous Neumann boundary conditions, the mass-action SIS
reaction-diffusion system `S_t - dS S_xx = -β S I + γ I`,
`I_t - dI I_xx = β S I - γ I` has positive constants `dS, dI` and positive
Hölder continuous `β, γ` on `[0, L]`. The total population
`N = ∫₀ᴸ (S + I)` is conserved. An endemic equilibrium (EE) is a positive
solution of the steady-state system with `∫₀ᴸ (S + I) = N`. With the risk
function `k = γ / β`, its minimum `k_min` and the highest-risk set
`Θ_k = {x : k x = k_min}`, when `k` is non-constant and `k_min < N / L`, then
as `dI → 0` every EE satisfies `S → k_min` uniformly, while the infection mass
`N - L k_min` concentrates on `Θ_k`: weakly to a Dirac mass at `x₀` when
`Θ_k = {x₀}` (with locally uniform convergence to `0` away from `x₀`), and
uniformly to a Dirichlet logistic profile on `[ρ₁, ρ₂]` when
`Θ_k = [ρ₁, ρ₂]` (with uniform convergence to `0` outside).

Sources: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, "Novel spatial profiles of
some diffusive SIS epidemic models", J. Math. Biol. (2023),
https://doi.org/10.1007/s00285-023-02013-4; preprint arXiv:2301.01012. Journal
version: Theorem 1.1 (earlier result) and Theorem 2.1, equations (2.1)-(2.2).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.DiffusiveSISConcentrationWanted

open MeasureTheory Filter Topology

/-- Hölder continuity of `f` on `s`: `|f x - f y| ≤ C |x - y|^α` for some
`C > 0` and `α ∈ (0, 1]`. -/
def IsHolderOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
    ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * |x - y| ^ α

/-- The risk function `k = γ / β` of Peng–Wang–Zhang–Zhou (2023). -/
noncomputable def riskFun (β γ : ℝ → ℝ) : ℝ → ℝ := fun x => γ x / β x

/-- The minimum risk value `k_min` over `[0, L]`, as the infimum of the values
of `riskFun` there. Under the hypotheses of
`endemic_concentration_at_highest_risk` (`β, γ` continuous and positive on the
compact interval `[0, L]`) the infimum is attained, so this is the minimum. -/
noncomputable def riskMin (β γ : ℝ → ℝ) (L : ℝ) : ℝ :=
  sInf (riskFun β γ '' Set.Icc 0 L)

/-- The set `Θ_k` of highest-risk points: the `x ∈ [0, L]` where the risk
function attains its minimum. -/
def highestRiskSet (β γ : ℝ → ℝ) (L : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 L ∧ riskFun β γ x = riskMin β γ L}

/-- An endemic equilibrium (EE) of the diffusive SIS model with conserved
population: `S, I` are `C²` and strictly positive on `[0, L]`, satisfy
homogeneous Neumann boundary conditions (one-sided derivatives `0` at both
endpoints), solve the steady-state system `dS S_xx = β S I - γ I`,
`dI I_xx = γ I - β S I` on `(0, L)`, and have total mass
`∫₀ᴸ (S + I) = N`. -/
def IsEndemicEquilibrium (L dS dI N : ℝ) (β γ S I : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 S (Set.Icc 0 L) ∧
  ContDiffOn ℝ 2 I (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, 0 < S x) ∧
  (∀ x ∈ Set.Icc 0 L, 0 < I x) ∧
  HasDerivWithinAt S 0 (Set.Icc 0 L) 0 ∧
  HasDerivWithinAt S 0 (Set.Icc 0 L) L ∧
  HasDerivWithinAt I 0 (Set.Icc 0 L) 0 ∧
  HasDerivWithinAt I 0 (Set.Icc 0 L) L ∧
  (∀ x ∈ Set.Ioo 0 L,
    dS * deriv (deriv S) x = β x * S x * I x - γ x * I x ∧
    dI * deriv (deriv I) x = γ x * I x - β x * S x * I x) ∧
  (∫ x in (0 : ℝ)..L, (S x + I x)) = N

/-- The Dirichlet logistic limit profile on `[ρ₁, ρ₂]`: `Î` is `C²`, strictly
positive inside, vanishes at both endpoints, solves
`-Î_xx = (β / dS) (â - Î) Î` on `(ρ₁, ρ₂)` for a constant `â > 0`, and has
total mass `∫ Î = mass`. -/
def IsLimitProfile (β : ℝ → ℝ) (dS ρ₁ ρ₂ â : ℝ) (Î : ℝ → ℝ) (mass : ℝ) : Prop :=
  0 < â ∧
  ContDiffOn ℝ 2 Î (Set.Icc ρ₁ ρ₂) ∧
  (∀ x ∈ Set.Ioo ρ₁ ρ₂, 0 < Î x) ∧
  Î ρ₁ = 0 ∧ Î ρ₂ = 0 ∧
  (∀ x ∈ Set.Ioo ρ₁ ρ₂,
    -(deriv (deriv Î) x) = β x / dS * (â - Î x) * Î x) ∧
  (∫ x in ρ₁..ρ₂, Î x) = mass

/-- **Infection concentrates at the highest-risk points.** Peng–Wang–Zhang–Zhou
(2023), Theorem 2.1: let `L, dS, N > 0` and let `β, γ` be positive and Hölder
continuous on `[0, L]`. Assume the risk function `k = γ / β` is non-constant
and `k_min < N / L`. For every family of endemic equilibria indexed by the
infected diffusion rate `dI > 0`, as `dI → 0` the susceptibles `S` converge to
the constant `k_min` uniformly on `[0, L]`. Moreover, if
`Θ_k = {x₀}` then `I → (N - L k_min) δ_{x₀}` weakly (tested against every
`ζ` continuous on `[0, L]`) and `I → 0` locally uniformly on
`[0, L] \ {x₀}`; if `Θ_k = [ρ₁, ρ₂]` with `0 < ρ₁ < ρ₂ < L` then `I → 0`
uniformly on `[0, ρ₁] ∪ [ρ₂, L]` and `I → Î` uniformly on `[ρ₁, ρ₂]`, where
`Î` is the positive solution, unique on `[ρ₁, ρ₂]`, of the Dirichlet logistic
problem with mass `N - L k_min`, and the constant `â > 0` is thereby
determined. Uniqueness is agreement on `[ρ₁, ρ₂]` (`Set.EqOn`), since the
profile conditions constrain `Î` only there. The `C²`-up-to-the-boundary
regularity of the equilibria and the continuity of the test functions supply
the integrability of every integral stated.

Source: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, "Novel spatial profiles of
some diffusive SIS epidemic models", J. Math. Biol. (2023),
https://doi.org/10.1007/s00285-023-02013-4, Theorem 2.1. -/
theorem_wanted endemic_concentration_at_highest_risk
    {L dS N : ℝ} {β γ : ℝ → ℝ}
    (hL : 0 < L) (hdS : 0 < dS) (hN : 0 < N)
    (hβpos : ∀ x ∈ Set.Icc 0 L, 0 < β x)
    (hγpos : ∀ x ∈ Set.Icc 0 L, 0 < γ x)
    (hβ : ContinuousOn β (Set.Icc 0 L))
    (hγ : ContinuousOn γ (Set.Icc 0 L))
    (hβH : IsHolderOn β (Set.Icc 0 L))
    (hγH : IsHolderOn γ (Set.Icc 0 L))
    (hk_nonconst : ∃ x ∈ Set.Icc 0 L, ∃ y ∈ Set.Icc 0 L,
      riskFun β γ x ≠ riskFun β γ y)
    (hk_lt : riskMin β γ L < N / L)
    (S I : ℝ → ℝ → ℝ)
    (hEE : ∀ᶠ dI in 𝓝[>] (0 : ℝ),
      IsEndemicEquilibrium L dS dI N β γ (S dI) (I dI)) :
    TendstoUniformlyOn (fun dI x => S dI x) (fun _ => riskMin β γ L)
      (𝓝[>] (0 : ℝ)) (Set.Icc 0 L) ∧
    (∀ x₀ : ℝ, highestRiskSet β γ L = {x₀} →
      (∀ ζ : ℝ → ℝ, ContinuousOn ζ (Set.Icc 0 L) →
        Tendsto (fun dI => ∫ x in (0 : ℝ)..L, I dI x * ζ x) (𝓝[>] (0 : ℝ))
          (𝓝 ((N - L * riskMin β γ L) * ζ x₀))) ∧
      TendstoLocallyUniformlyOn (fun dI x => I dI x) 0 (𝓝[>] (0 : ℝ))
        (Set.Icc 0 L \ {x₀})) ∧
    ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ < L →
      highestRiskSet β γ L = Set.Icc ρ₁ ρ₂ →
      TendstoUniformlyOn (fun dI x => I dI x) 0 (𝓝[>] (0 : ℝ))
        (Set.Icc 0 ρ₁ ∪ Set.Icc ρ₂ L) ∧
      ∃ Î : ℝ → ℝ, ∃ â : ℝ,
        IsLimitProfile β dS ρ₁ ρ₂ â Î (N - L * riskMin β γ L) ∧
        TendstoUniformlyOn (fun dI x => I dI x) Î (𝓝[>] (0 : ℝ))
          (Set.Icc ρ₁ ρ₂) ∧
        ∀ Î' : ℝ → ℝ, ∀ â' : ℝ,
          IsLimitProfile β dS ρ₁ ρ₂ â' Î' (N - L * riskMin β γ L) →
            Set.EqOn Î' Î (Set.Icc ρ₁ ρ₂) ∧ â' = â

end WantedExt.Biology.DiffusiveSISConcentrationWanted
