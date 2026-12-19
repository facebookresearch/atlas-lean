/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WantedExt.Biology.ReactionNetworkSensitivityWanted

/-!
# Integral representation of second-order parameter sensitivities

For a stochastic reaction network whose propensities depend on a parameter vector
`θ : Fin d → ℝ`, the second-order sensitivity `∂²Ψ/∂θᵢ∂θⱼ` of the expected output is the
expectation of an explicit integral along a single path of the chain
(`secondOrderSensitivity_eq_expectation`, Badolle–Gupta–Khammash, Theorem 2.1). The
construction reuses the scalar-parameter declarations of
`WantedExt.Biology.ReactionNetworkSensitivityWanted` (`psi`, `holdRate`, `jumpPMF`, `jumpDiff`,
`polyGrowth`, `stateNorm`), applied to propensities frozen at the parameter value.
-/

@[expose] public section

namespace WantedExt.Biology.ReactionNetworkSecondOrderSensitivityWanted

open MeasureTheory ProbabilityTheory Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open WantedExt.Biology.ReactionNetworkSensitivityWanted

/-- The partial derivative `∂g/∂θᵢ` of a function `g` of a parameter vector `θ : Fin d → ℝ`,
as the derivative of `g` at `θ` along the `i`-th coordinate direction (`lineDeriv`); it is `0`
where that derivative does not exist. Iterating it gives `∂²g/∂θᵢ∂θⱼ`
(`partialDeriv i (partialDeriv j g) θ`, first `θⱼ`, then `θᵢ`) and the third-order partial
derivatives.

Source: Q. Badolle, A. Gupta and M. Khammash, "Unbiased estimation of second-order parameter
sensitivities for stochastic reaction networks", arXiv:2410.11471v1, Section 1.1, eqs. (5)–(6).
https://doi.org/10.48550/arXiv.2410.11471 -/
noncomputable def partialDeriv {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  lineDeriv ℝ g θ (Pi.single i 1)

/-- The propensities `λ k x θ` of a reaction network with parameter vector `θ : Fin d → ℝ`,
frozen at the parameter value `θ`: the same propensities as a family indexed by a scalar
parameter that they do not depend on. Applied with the scalar parameter `0`, it lets the
declarations of `ReactionNetworkSensitivityWanted`, which take propensities of a scalar
parameter, describe the chain with parameter `θ`.

Source: Q. Badolle, A. Gupta and M. Khammash, "Unbiased estimation of second-order parameter
sensitivities for stochastic reaction networks", arXiv:2410.11471v1, Section 1.1, the propensity
function `λ(x, θ)` and the chain `X_θ` with generator (1).
https://doi.org/10.48550/arXiv.2410.11471 -/
def frozenPropensity {N M d : ℕ} (lam : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) : Fin M → (Fin N → ℕ) → ℝ → ℝ :=
  fun k x _ => lam k x θ

/-- `Ψ_θ (x, f, t) = E_x [f (X_θ (t))]` for the chain `X_θ` with generator
`𝔸_θ g (x) = ∑ k, λ k x θ * Δ_{ζ k} g x` on `ℕ ^ N`, started at `x`: the expected output at
time `t`. It is the `psi` of `ReactionNetworkSensitivityWanted` for the propensities frozen at
`θ`; the path is that file's jump-hold construction, whose value on a path that explodes in
finite time is that file's convention.

Source: Q. Badolle, A. Gupta and M. Khammash, "Unbiased estimation of second-order parameter
sensitivities for stochastic reaction networks", arXiv:2410.11471v1, Section 1.1, eq. (4).
https://doi.org/10.48550/arXiv.2410.11471 -/
noncomputable def psiAt (N M d : ℕ) (ζ : Fin M → Fin N → ℤ)
    (lam : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ) : ℝ :=
  psi N M ζ (frozenPropensity lam θ) 0 x f t

/-- The first-order sensitivity `S^{(i)}_θ (x, f, t) = ∂Ψ_θ (x, f, t) / ∂θᵢ`.

Source: Q. Badolle, A. Gupta and M. Khammash, "Unbiased estimation of second-order parameter
sensitivities for stochastic reaction networks", arXiv:2410.11471v1, Section 1.1, eq. (5).
https://doi.org/10.48550/arXiv.2410.11471 -/
noncomputable def firstSensitivity (N M d : ℕ) (ζ : Fin M → Fin N → ℤ)
    (lam : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ) (i : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) : ℝ :=
  partialDeriv i (fun θ' => psiAt N M d ζ lam θ' x f t) θ

/-- The second-order sensitivity
`S^{(i,j)}_θ (x, f, t) = ∂²Ψ_θ (x, f, t) / ∂θᵢ ∂θⱼ`, taken as the partial derivative in `θᵢ`
of the partial derivative in `θⱼ`; it is `0` where that derivative does not exist.

Source: Q. Badolle, A. Gupta and M. Khammash, "Unbiased estimation of second-order parameter
sensitivities for stochastic reaction networks", arXiv:2410.11471v1, Section 1.1, eq. (6).
https://doi.org/10.48550/arXiv.2410.11471 -/
noncomputable def secondSensitivity (N M d : ℕ) (ζ : Fin M → Fin N → ℤ)
    (lam : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ) (i j : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) : ℝ :=
  partialDeriv i (fun θ' => partialDeriv j (fun θ'' => psiAt N M d ζ lam θ'' x f t) θ') θ

/-- The path functional `s^{(i,j)}_θ (f, T)` of the integral representation, along the path
`ω ↦ X_θ (·)` of the chain started at `x₀`, with `X = X_θ`:
`∑ k, (∫₀ᵀ ∂²λ_k/∂θᵢ∂θⱼ (X s, θ) Δ_{ζ k} Ψ_θ (X s, f, T - s) ds
  + ∫₀ᵀ ∂λ_k/∂θᵢ (X s, θ) Δ_{ζ k} S^{(j)}_θ (X s, f, T - s) ds
  + ∫₀ᵀ ∂λ_k/∂θⱼ (X s, θ) Δ_{ζ k} S^{(i)}_θ (X s, f, T - s) ds)`,
where `Δ_ζ g (y) = g (y + ζ) - g y` acts on the state `y`. The path is the jump-hold path of
`ReactionNetworkSensitivityWanted` for the propensities frozen at `θ`; an integral that does not
exist is `0`.

Source: Q. Badolle, A. Gupta and M. Khammash, "Unbiased estimation of second-order parameter
sensitivities for stochastic reaction networks", arXiv:2410.11471v1, Section 2, Theorem 2.1,
eq. (10). https://doi.org/10.48550/arXiv.2410.11471 -/
noncomputable def secondOrderSensitivityVar (N M d : ℕ) (ζ : Fin M → Fin N → ℤ)
    (lam : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ) (x₀ : Fin N → ℕ)
    (ω : ℕ → ((Fin N → ℕ) → (Fin N → ℕ)) × ℝ) : ℝ :=
  let X := JumpHold.path (fun x => holdRate N M (frozenPropensity lam θ) x 0) x₀ ω
  ∑ k, ((∫ s in (0)..T, partialDeriv i (partialDeriv j (lam k (X s))) θ *
      jumpDiff N (fun y => psiAt N M d ζ lam θ y f (T - s)) (ζ k) (X s)) +
    (∫ s in (0)..T, partialDeriv i (lam k (X s)) θ *
      jumpDiff N (fun y => firstSensitivity N M d ζ lam j θ y f (T - s)) (ζ k) (X s)) +
    (∫ s in (0)..T, partialDeriv j (lam k (X s)) θ *
      jumpDiff N (fun y => firstSensitivity N M d ζ lam i θ y f (T - s)) (ζ k) (X s)))

/-- **Integral representation of second-order parameter sensitivities** (Badolle–Gupta–
Khammash, Theorem 2.1). A stochastic reaction network has `N` species and `M` reactions with
stoichiometric vectors `ζ k ∈ ℤ ^ N` and propensities `lam k x θ` of the state `x ∈ ℕ ^ N` and a
parameter vector `θ ∈ ℝ ^ d`; `X_θ` is the chain on `ℕ ^ N` with generator
`𝔸_θ g (x) = ∑ k, λ k x θ * Δ_{ζ k} g x`. Fix a parameter value `θ`, an index pair `(i, j)` and an
output `f : ℕ ^ N → ℝ`. Suppose that
* (`hlam`) every propensity is nonnegative, at every parameter value (the source's propensities
  take values in `ℝ₊`; the chain at a parameter value other than `θ` needs it);
* (`hA`, stoichiometric admissibility) `λ k x θ > 0` implies `x + ζ k ≥ 0`, for all `k` and `x`;
* (`hP`, linear growth of net-producing reactions) there is `C_λ > 0` with
  `∑ k ∈ P, λ k x θ ≤ C_λ (1 + |x|)` for all `x`, where `P = {k | ∑ n, ζ k n > 0}` and `|x|` is
  the 1-norm (`stateNorm`);
* (`hC3`) for all `k` and `x`, `λ k x ·` is of class `C³` on `ℝ ^ d`;
* (`hB`) the function `x ↦ ∂²λ_k/∂θᵢ∂θⱼ (x, θ)` has polynomial growth, for all `k` (growth in the
  state, as in `polyGrowth`);
* (`hC`) for each `k` there is `ε > 0` such that
  `x ↦ sup {max {|∂³λ_k/∂θᵢ∂θᵢ∂θⱼ (x, ξ)|, |∂³λ_k/∂θᵢ∂θⱼ∂θⱼ (x, ξ)|} | ξ ∈ (θ - ε, θ + ε)}` has
  polynomial growth, the box `(θ - ε, θ + ε)` being the open ball of radius `ε` of `ℝ ^ d` in the
  maximum norm; stated as the existence of `C, r > 0` bounding the quantity inside the supremum by
  `C (1 + |x| ^ r)` for every `x` and every `ξ` in the box;
* (`hf`) the output `f` has polynomial growth.

Then for every initial state `x₀` and every `T > 0`, the second-order sensitivity
`S^{(i,j)}_θ (x₀, f, T)` exists, in the sense that `θ' ↦ Ψ_θ' (x₀, f, T)` has a partial
derivative in `θⱼ` at every parameter value near `θ` and the resulting function has a partial
derivative in `θᵢ` at `θ`; the path functional `s^{(i,j)}_θ (f, T)` (`secondOrderSensitivityVar`)
is integrable; and `S^{(i,j)}_θ (x₀, f, T) = E_{x₀} [s^{(i,j)}_θ (f, T)]`. The expectation is
over the input law of the jump-hold construction of `ReactionNetworkSensitivityWanted`, for the
propensities frozen at `θ`. Integrability of `s^{(i,j)}_θ (f, T)` is stated so that the
expectation is meaningful.

Source: Q. Badolle, A. Gupta and M. Khammash, "Unbiased estimation of second-order parameter
sensitivities for stochastic reaction networks", arXiv:2410.11471v1, Section 2, Assumptions
2.1–2.3 and Theorem 2.1, eq. (10). https://doi.org/10.48550/arXiv.2410.11471 -/
public theorem_wanted secondOrderSensitivity_eq_expectation (N M d : ℕ)
    (ζ : Fin M → Fin N → ℤ) (lam : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ)
    (f : (Fin N → ℕ) → ℝ) (θ : Fin d → ℝ) (i j : Fin d)
    (hlam : ∀ k x θ', 0 ≤ lam k x θ')
    (hA : ∀ k x, 0 < lam k x θ → ∀ n, 0 ≤ (x n : ℤ) + ζ k n)
    (hP : ∃ Cl > 0, ∀ x, ∑ k ∈ Finset.univ.filter (fun k => 0 < ∑ n, ζ k n),
      lam k x θ ≤ Cl * (1 + stateNorm N x))
    (hC3 : ∀ k x, ContDiff ℝ 3 (fun θ' => lam k x θ'))
    (hB : ∀ k, polyGrowth N (fun x => partialDeriv i (partialDeriv j (lam k x)) θ))
    (hC : ∀ k, ∃ ε : ℝ, 0 < ε ∧ ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ x ξ, ξ ∈ Metric.ball θ ε →
      max |partialDeriv i (partialDeriv i (partialDeriv j (lam k x))) ξ|
        |partialDeriv i (partialDeriv j (partialDeriv j (lam k x))) ξ| ≤
          C * (1 + stateNorm N x ^ r))
    (hf : polyGrowth N f) :
    ∀ (x₀ : Fin N → ℕ) (T : ℝ), 0 < T →
      (∀ᶠ θ' in 𝓝 θ, LineDifferentiableAt ℝ (fun θ'' => psiAt N M d ζ lam θ'' x₀ f T) θ'
        (Pi.single j 1)) ∧
      LineDifferentiableAt ℝ (fun θ' => firstSensitivity N M d ζ lam j θ' x₀ f T) θ
        (Pi.single i 1) ∧
      Integrable (fun ω => secondOrderSensitivityVar N M d ζ lam i j θ f T x₀ ω)
        (JumpHold.inputMeasure (jumpPMF N M ζ (frozenPropensity lam θ) 0)) ∧
      secondSensitivity N M d ζ lam i j θ x₀ f T =
        ∫ ω, secondOrderSensitivityVar N M d ζ lam i j θ f T x₀ ω
          ∂(JumpHold.inputMeasure (jumpPMF N M ζ (frozenPropensity lam θ) 0))

end WantedExt.Biology.ReactionNetworkSecondOrderSensitivityWanted
