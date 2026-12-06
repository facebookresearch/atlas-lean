/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LinearizedStability
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.GliomaFreeEquilibriumStabilityWanted

open Filter Topology

/-- Parameters of the nondimensional combined-therapy model. Each `dᵢ` lists the
coefficients `(dᵢ₀, dᵢ₁, dᵢ₂)` of its affine chemotherapy response. -/
structure Parameters where
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ
  p4 : ℝ
  β1 : ℝ
  β2 : ℝ
  β3 : ℝ
  a1 : ℝ
  a2 : ℝ
  a4 : ℝ
  a5 : ℝ
  c1 : ℝ
  c2 : ℝ
  c4 : ℝ
  c5 : ℝ
  d1 : Fin 3 → ℝ
  d2 : Fin 3 → ℝ
  d5 : Fin 3 → ℝ
  d4 : ℝ
  τ : ℝ
  u : ℝ
  ρ : ℝ
  μ : ℝ
  α : ℝ
  φ : ℝ
  ψ : ℝ
  δ : ℝ
  γ : ℝ

/-- The Heaviside function, with value zero at zero. -/
noncomputable def heaviside : ℝ → ℝ :=
  (Set.Ioi 0).indicator (fun _ => 1)

/-- The affine response `dᵢ(g₄, y) = dᵢ₀ + dᵢ₁ g₄ + dᵢ₂ y`. -/
noncomputable def response (d : Fin 3 → ℝ) (g4 y : ℝ) : ℝ :=
  d 0 + d 1 * g4 + d 2 * y

/-- The model on coordinates `(g₁, g₂, g₃, g₄, g₅, q, y)`, in that order. -/
noncomputable def gliomaField (P : Parameters) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let g1 := x 0
  let g2 := x 1
  let g3 := x 2
  let g4 := x 3
  let g5 := x 4
  let q := x 5
  let y := x 6
  let v1 := P.p1 * g1 * (1 - g1) - P.β1 * g1 * (g2 + g3) -
    response P.d1 g4 y * (g1 * q) / (P.a1 + g1)
  ![v1,
    P.p2 * g2 * (1 - (g2 + g3) / (1 + P.τ * g4)) - P.β2 * g1 * g2 -
      P.u * heaviside q * g2 - P.ρ * heaviside y * g2 -
      response P.d2 g4 y * (g2 * q) / (P.a2 + g2),
    P.p3 * g3 * (1 - (g2 + g3) / (1 + P.τ * g4)) - P.β3 * g1 * g3 +
      P.u * heaviside q * g2 - P.ρ * heaviside y * g3,
    P.μ * (g2 + g3) + P.p4 * g4 * (1 - g4) - P.d4 * (g4 * y) / (P.a4 + g4),
    P.α * v1 * heaviside (-v1) * g5 - response P.d5 g4 y * (g5 * q) / (P.a5 + g5),
    P.φ - (P.ψ + P.c1 * g1 / (P.a1 + g1) + P.c2 * g2 / (P.a2 + g2) +
      P.c5 * g5 / (P.a5 + g5)) * q,
    P.δ - (P.γ + P.c4 * g4 / (P.a4 + g4)) * y]

/-- The cell-free equilibrium `E₀`, with `q₀ = φ / ψ` and `y₀ = δ / γ`. -/
noncomputable def cellFreeEquilibrium (P : Parameters) : Fin 7 → ℝ :=
  ![0, 0, 0, 0, 0, P.φ / P.ψ, P.δ / P.γ]

/-- Local asymptotic stability: an equilibrium, forward solutions from every sufficiently
close initial state, Lyapunov stability, and attraction of every sufficiently close forward
solution. The derivative at time zero is taken within the forward time interval. -/
def IsLocallyAsymptoticallyStable (f : (Fin 7 → ℝ) → Fin 7 → ℝ)
    (e : Fin 7 → ℝ) : Prop :=
  f e = 0 ∧
  (∃ r > 0, ∀ x0 : Fin 7 → ℝ, ‖x0 - e‖ < r →
    ∃ x : ℝ → Fin 7 → ℝ, x 0 = x0 ∧ IsIntegralCurveOn x (fun _ => f) (Set.Ici 0)) ∧
  (∀ ε > 0, ∃ r > 0, ∀ x : ℝ → Fin 7 → ℝ,
    IsIntegralCurveOn x (fun _ => f) (Set.Ici 0) → ‖x 0 - e‖ < r →
      ∀ t, 0 ≤ t → ‖x t - e‖ < ε) ∧
  ∃ r > 0, ∀ x : ℝ → Fin 7 → ℝ,
    IsIntegralCurveOn x (fun _ => f) (Set.Ici 0) → ‖x 0 - e‖ < r → Tendsto x atTop (𝓝 e)

/-- The cell-free equilibrium is locally asymptotically stable under the four strict
therapy thresholds. The endothelial threshold is equivalently `δ > p₄ γ a₄ / d₄`.
Positive infusion and clearance rates, saturation constants and endothelial toxicity are
explicit. Positive neuronal toxicity at `E₀` is also explicit: without it the four thresholds
allow a neutral neuronal direction and do not imply attraction to this cell-free equilibrium.
No smoothness across the neuronal Heaviside switch is assumed. An indirect-method proof may
use `MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt` together
with local solution existence; the conclusion here includes that existence.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, "Mathematical Model of the Impact of
Chemotherapy and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth" (2023),
Sections 2–3, Teorema 3.1 and 3.2, https://doi.org/10.48550/arXiv.2308.11212. -/
theorem_wanted cellFreeEquilibrium_locallyAsymptoticallyStable (P : Parameters)
    (hφ : 0 < P.φ) (hψ : 0 < P.ψ) (hδ : 0 < P.δ) (hγ : 0 < P.γ)
    (ha1 : 0 < P.a1) (ha2 : 0 < P.a2) (ha4 : 0 < P.a4) (ha5 : 0 < P.a5)
    (hd4 : 0 < P.d4) (hneurons : 0 < response P.d5 0 (P.δ / P.γ))
    (hglia : P.p1 < response P.d1 0 (P.δ / P.γ) * (P.φ / P.ψ) / P.a1)
    (hsensitive : P.p2 - P.u - P.ρ <
      response P.d2 0 (P.δ / P.γ) * (P.φ / P.ψ) / P.a2)
    (hresistant : P.p3 < P.ρ)
    (hendothelial : P.p4 < P.d4 * (P.δ / P.γ) / P.a4) :
    IsLocallyAsymptoticallyStable (gliomaField P) (cellFreeEquilibrium P) ∧
      (P.p4 < P.d4 * (P.δ / P.γ) / P.a4 ↔ P.p4 * P.γ * P.a4 / P.d4 < P.δ)

end WantedExt.Biology.GliomaFreeEquilibriumStabilityWanted
