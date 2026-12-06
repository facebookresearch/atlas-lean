/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential

/-!
# Stability of delayed rest-length remodelling with substrate friction

The linear standard-solid model is
`-η l'(t) = k₁ (l(t) - l₀) + k₂ (l(t) - L(t))` and
`L'(t) = γ (l(t - τ) - L(t - τ))` for `t > 0`, with constant histories
`l = l₀`, `L = L₀` on `[-τ, 0]`. Perturbations about `l = L = l₀` have the
characteristic function below, independent of the history values.
-/

@[expose] public section

namespace WantedExt.Biology.DelayedViscoelasticWanted

/-- Division-free characteristic function of the linear delayed visco-elastic model,
$\chi(z) = \eta z^2 + (k_1 + k_2) z + \gamma e^{-z \tau} (\eta z + k_1)$ for $z \in \mathbb{C}$.
It also covers zero substrate friction, where the length balance is algebraic. -/
noncomputable def charFun (k₁ k₂ γ η τ : ℝ) (z : ℂ) : ℂ :=
  (η : ℂ) * z ^ 2 + ((k₁ + k₂ : ℝ) : ℂ) * z +
    (γ : ℂ) * Complex.exp (-z * (τ : ℂ)) * ((η : ℂ) * z + (k₁ : ℂ))

/-- **Sufficient stability bound** for the linear delayed visco-elastic model:
if `k₁, k₂, γ > 0`, `η, τ ≥ 0` and `k₁ + k₂ - γ η - k₁ γ τ > 0`, every
characteristic root has strictly negative real part (spectral asymptotic stability).
The division-free formulation includes `η = 0` and `τ = 0`.

Increasing delay, remodelling rate or substrate friction decreases the sufficient
stability margin (weakly for the rate when `η = τ = 0`); the bound is not necessary.

Source: M. A. Dawi and J. J. Muñoz, "Stability bounds of a delay visco-elastic
rheological model with substrate friction", Journal of Mathematical Biology 83 (2021),
article 71, https://doi.org/10.1007/s00285-021-01699-8; preprint arXiv:2101.07372 (2021),
§2 and §3.1, Proposition 1 (the preprint's numbering),
https://doi.org/10.48550/arXiv.2101.07372. -/
theorem_wanted re_neg_of_charFun_eq_zero {k₁ k₂ γ η τ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ : 0 < γ) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hbound : 0 < k₁ + k₂ - γ * η - k₁ * γ * τ) :
    ∀ z : ℂ, charFun k₁ k₂ γ η τ z = 0 → z.re < 0

end WantedExt.Biology.DelayedViscoelasticWanted
