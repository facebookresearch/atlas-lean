/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Threshold and Belyakov transition of the logistic SIR model without vaccination

For positive parameters `A, β, μ, d, g` with `σ = μ + d`, the SIR system with
logistically growing susceptibles and no vaccination, reduced to the `(S, I)` plane, is
`Ṡ = S (A - S) - β I S` and `İ = β I S - (σ + g) I`, with basic reproduction number
`R₀ = A β / (σ + g)`. Its equilibria are `E₀ = (0, 0)`, `E₁ = (A, 0)` and
`E₂ = (A / R₀, A / β (1 - 1 / R₀))`, and `E₂` lies in the open first quadrant exactly
when `R₀ > 1`.

Carvalho and Rodrigues (Section 5, Lemma 2) show: `E₀` is a saddle for every `R₀ > 0`;
`E₁` is a sink if `R₀ < 1` and a saddle if `R₀ > 1`, undergoing a transcritical
bifurcation with `E₂` at `R₀ = 1`; and `E₂` is a stable node if
`1 < R₀ < 1 + 1 / (4 β)` and a stable focus if `R₀ > 1 + 1 / (4 β)`, undergoing a
Belyakov transition (eigenvalues passing from real to complex) at
`R₀ = 1 + 1 / (4 β)`. Hence the transcritical bifurcation at `R₀ = 1` is the threshold
for endemicity: for `R₀ < 1` the disease-free state `E₁` is the only stable equilibrium,
while for `R₀ > 1` the endemic equilibrium `E₂` is the stable one.

The linear stability vocabulary is `MathlibExt.Biology.Dynamics.PlanarStability`:
"sink" (both eigenvalues with negative real part) is `IsLinearlyStable`, while "saddle",
"stable node" and "stable focus" are the corresponding `linearType` classes of the
Jacobian. The transcritical bifurcation is recorded as the collision `E₂ = E₁` at
`R₀ = 1` together with the exchange of stability on either side; the Belyakov transition
as the vanishing of the discriminant `τ² = 4 Δ` of the Jacobian at `E₂` at the threshold,
with real spectrum below (the node regime) and nonreal spectrum above (the focus regime).

Sources: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "SIR model with vaccination:
bifurcation analysis", arXiv:2211.16339 (2022), Section 5 (the case without vaccination),
Lemma 2, https://doi.org/10.48550/arXiv.2211.16339. Published version: Qualitative Theory
of Dynamical Systems 22(3) (2023), article 105,
https://doi.org/10.1007/s12346-023-00802-2; locators above refer to the arXiv version.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PlanarStability

@[expose] public section

namespace WantedExt.Biology.Epidemiology.LogisticSIRThresholdBelyakovWanted

open MathlibExt.Biology.Dynamics.PlanarStability

/-- Parameters `A, β, μ, d, g > 0` of the logistic SIR model without vaccination: the carrying
capacity `A` of the susceptibles, the transmission rate `β`, the natural death rate `μ`, the
disease-induced death rate `d` and the recovery rate `g` (Carvalho–Rodrigues hypothesis (C1)). -/
structure Params where
  /-- Carrying capacity of susceptibles in the absence of disease. -/
  A : ℝ
  /-- Transmission rate. -/
  β : ℝ
  /-- Natural death rate. -/
  μ : ℝ
  /-- Disease-induced death rate. -/
  d : ℝ
  /-- Recovery rate. -/
  g : ℝ
  /-- The carrying capacity is positive. -/
  A_pos : 0 < A
  /-- The transmission rate is positive. -/
  β_pos : 0 < β
  /-- The natural death rate is positive. -/
  μ_pos : 0 < μ
  /-- The disease-induced death rate is positive. -/
  d_pos : 0 < d
  /-- The recovery rate is positive. -/
  g_pos : 0 < g

namespace Params

/-- Total death rate `σ = μ + d`. -/
def sigma (p : Params) : ℝ := p.μ + p.d

/-- Basic reproduction number `R₀ = A β / (σ + g)`. -/
noncomputable def R₀ (p : Params) : ℝ := p.A * p.β / (p.sigma + p.g)

/-- Vector field of the system on the `(S, I)` plane:
`(S (A - S) - β I S, β I S - (σ + g) I)`. -/
def field (p : Params) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (p.A - z.1) - p.β * z.2 * z.1, p.β * z.2 * z.1 - (p.sigma + p.g) * z.2)

/-- The trivial equilibrium `E₀ = (0, 0)`. -/
def trivialEq (_ : Params) : ℝ × ℝ := (0, 0)

/-- The disease-free equilibrium `E₁ = (A, 0)`. -/
def diseaseFreeEq (p : Params) : ℝ × ℝ := (p.A, 0)

/-- The endemic equilibrium `E₂ = (A / R₀, A / β (1 - 1 / R₀))`. -/
noncomputable def endemicEq (p : Params) : ℝ × ℝ :=
  (p.A / p.R₀, p.A / p.β * (1 - 1 / p.R₀))

/-- Jacobian of the vector field at `(S, I)`:
`[[A - 2 S - β I, -β S], [β I, β S - (σ + g)]]`. -/
def jacobian (p : Params) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.A - 2 * z.1 - p.β * z.2, -p.β * z.1;
     p.β * z.2, p.β * z.1 - (p.sigma + p.g)]

/-- **Threshold and Belyakov transition of the logistic SIR model without vaccination.**
For positive parameters, with `σ = μ + d` and `R₀ = A β / (σ + g)`: `E₀`, `E₁` and `E₂`
are the equilibria of the `(S, I)` system (each annihilates `field`, and every zero of
`field` is one of them); `E₂` lies in the open first quadrant exactly when `R₀ > 1`.
`E₀` is a saddle for every `R₀ > 0`. `E₁` is a sink (`IsLinearlyStable`) if `R₀ < 1`
and a saddle if `R₀ > 1`, and coincides with `E₂` at `R₀ = 1` (transcritical
bifurcation). `E₂` is a stable node if `1 < R₀ < 1 + 1 / (4 β)` and a stable focus if
`R₀ > 1 + 1 / (4 β)`; at `R₀ = 1 + 1 / (4 β)` its Jacobian has vanishing discriminant
`τ² = 4 Δ` (Belyakov transition, eigenvalues passing from real to complex). Consequently
the transcritical bifurcation at `R₀ = 1` is the threshold for endemicity: for `R₀ < 1`
the disease-free equilibrium `E₁` is the only linearly stable equilibrium, while for
`R₀ > 1` the endemic equilibrium `E₂` is the stable one.

"Saddle", "stable node" and "stable focus" are the `linearType` classes of the Jacobian;
"sink" (both eigenvalues with negative real part) is `IsLinearlyStable`.

Source: Carvalho and Rodrigues, Section 5, Lemma 2. -/
public theorem_wanted threshold_belyakov (p : Params) :
    p.field p.trivialEq = 0
      ∧ p.field p.diseaseFreeEq = 0
      ∧ p.field p.endemicEq = 0
      ∧ (∀ z : ℝ × ℝ, p.field z = 0 →
          z = p.trivialEq ∨ z = p.diseaseFreeEq ∨ z = p.endemicEq)
      ∧ ((0 < p.endemicEq.1 ∧ 0 < p.endemicEq.2) ↔ 1 < p.R₀)
      ∧ (0 < p.R₀ →
        linearType (p.jacobian p.trivialEq).trace (p.jacobian p.trivialEq).det = .saddle)
      ∧ (p.R₀ < 1 →
        IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
          (p.jacobian p.diseaseFreeEq).det)
      ∧ (1 < p.R₀ →
        linearType (p.jacobian p.diseaseFreeEq).trace (p.jacobian p.diseaseFreeEq).det
          = .saddle)
      ∧ (p.R₀ = 1 → p.endemicEq = p.diseaseFreeEq)
      ∧ ((1 < p.R₀ ∧ p.R₀ < 1 + 1 / (4 * p.β)) →
        linearType (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det
          = .stableNode)
      ∧ (1 + 1 / (4 * p.β) < p.R₀ →
        linearType (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det
          = .stableFocus)
      ∧ (p.R₀ = 1 + 1 / (4 * p.β) →
        (p.jacobian p.endemicEq).trace ^ 2 = 4 * (p.jacobian p.endemicEq).det)
      ∧ (p.R₀ < 1 →
        IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
            (p.jacobian p.diseaseFreeEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.trivialEq).trace
            (p.jacobian p.trivialEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.endemicEq).trace
            (p.jacobian p.endemicEq).det)
      ∧ (1 < p.R₀ →
        IsLinearlyStable (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.trivialEq).trace
            (p.jacobian p.trivialEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
            (p.jacobian p.diseaseFreeEq).det)

end Params

end WantedExt.Biology.Epidemiology.LogisticSIRThresholdBelyakovWanted
