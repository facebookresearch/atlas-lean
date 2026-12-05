/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Real.Sqrt

/-! # Quasi-steady-state error in autocatalytic zymogen activation -/

@[expose] public section

namespace WantedExt.Biology.AutocatalyticZymogenActivationWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- A solution of `Z + E ⇌ C → 2E` in conservation coordinates on `[0, ∞)`.
The free concentrations are `z = z₀ - w - c` and `e = e₀ + w - c`, so
`z + c + w = z₀` and `z + e + 2c = z₀ + e₀`. The constants `z₀, e₀` describe
the conservation class; the initial point `(w 0, c 0)` may be nonzero. -/
def IsReducedSolution (k₁ kb k₂ z₀ e₀ : ℝ) (w c : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt w (k₂ * c t) (Set.Ici 0) t ∧
      HasDerivWithinAt c
        (complexRate k₁ kb k₂ (z₀ - w t - c t) (c t) (e₀ + w t - c t)) (Set.Ici 0) t

/-- The lower complex-nullcline branch `h⁻(w)`, the QSS manifold.
Here `KM` is the Michaelis constant and `z₀ + e₀` is the total concentration.
As usual in Lean, `Real.sqrt` is zero on negative arguments. -/
noncomputable def lowerNullcline (KM z₀ e₀ w : ℝ) : ℝ :=
  (KM + (z₀ + e₀) -
    Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * (e₀ + w) * (z₀ - w))) / 2

/-- The nullcline separation bound `φ`, for Michaelis constant `KM`.
The first branch includes `e₀ = z₀`. -/
noncomputable def phi (KM z₀ e₀ : ℝ) : ℝ :=
  if e₀ ≤ z₀ then Real.sqrt (KM * (KM + 2 * (z₀ + e₀)))
  else Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀)

/-- The maximum QSS complex concentration `λ_Z`, for Michaelis constant `KM`.
The second branch includes `e₀ = z₀`. -/
noncomputable def lambdaZ (KM z₀ e₀ : ℝ) : ℝ :=
  if e₀ < z₀ then
    (KM + (z₀ + e₀) - Real.sqrt (KM * (KM + 2 * (z₀ + e₀)))) / 2
  else
    (KM + (z₀ + e₀) - Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀)) / 2

/-- The physical region `Λ` in the `(w,c)` plane. -/
def physicalRegion (z₀ e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (z₀ + e₀) / 2 ∧
    p.2 ≤ e₀ + p.1 ∧ p.2 ≤ z₀ - p.1}

/-- The invariant subregion `Λ* = Λ ∩ {c ≤ λ_Z}`. -/
noncomputable def refinedRegion (KM z₀ e₀ : ℝ) : Set (ℝ × ℝ) :=
  physicalRegion z₀ e₀ ∩ {p | p.2 ≤ lambdaZ KM z₀ e₀}

/-- The dimensionless parameter `ε = E_T / (K_M + E_T) * (k₂ / k₁) / φ`.
Division is totalized; the estimate below uses positive rate constants. -/
noncomputable def singularPerturbationParameter (k₁ kb k₂ z₀ e₀ : ℝ) : ℝ :=
  let KM := michaelisConstant k₁ kb k₂
  (z₀ + e₀) / (KM + (z₀ + e₀)) * ((k₂ / k₁) / phi KM z₀ e₀)

/-- For intermolecular autocatalytic zymogen activation with positive mass-action rate
constants and nonnegative concentration totals, every solution initially in `Λ*` satisfies
`(c(t) - h⁻(w(t)))² ≤ (c(0) - h⁻(w(0)))² exp(-k₁ φ t) + ε² λ_Z²` for every `t ≥ 0`.
The error is the vertical complex-coordinate deviation from the QSS manifold. No smallness
assumption on `ε`, zero initial complex, or subsequent region-membership hypothesis is needed.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x;
preprint arXiv:2109.03957 (2021), https://doi.org/10.48550/arXiv.2109.03957. -/
public theorem_wanted qss_error_sq_le (k₁ kb k₂ z₀ e₀ : ℝ) (w c : ℝ → ℝ)
    (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    (hsol : IsReducedSolution k₁ kb k₂ z₀ e₀ w c)
    (hinit : (w 0, c 0) ∈ refinedRegion (michaelisConstant k₁ kb k₂) z₀ e₀) :
    let KM := michaelisConstant k₁ kb k₂
    let φ := phi KM z₀ e₀
    let bound := lambdaZ KM z₀ e₀
    let ε := singularPerturbationParameter k₁ kb k₂ z₀ e₀
    ∀ t : ℝ, 0 ≤ t →
      (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2 ≤
        (c 0 - lowerNullcline KM z₀ e₀ (w 0)) ^ 2 * Real.exp (-(k₁ * φ) * t) +
          ε ^ 2 * bound ^ 2

end WantedExt.Biology.AutocatalyticZymogenActivationWanted
