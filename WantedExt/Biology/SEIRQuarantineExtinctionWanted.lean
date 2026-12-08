/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Extinction for a closed SEIR model with exposed-stage transmission and quarantine
-/

@[expose] public section

namespace WantedExt.Biology.SEIRQuarantineExtinctionWanted

open Filter Topology

/-- For real parameters and x=(S,E,I,E_r,R,D,Q), set c=(λ₁/N)SE+(λ₂/N)SI, with division by zero
equal to zero. The field sends x to (−c−λ₃S, c−(α₁+α₂)E, α₁E−(β₁+β₂)I, α₂E, β₁I, β₂I, λ₃S).
Source: Ben Fredj and Chérif (2020), Section 2. -/
noncomputable def field (N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 : ℝ)
    (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![-(lambda1 / N) * x 0 * x 1 - (lambda2 / N) * x 0 * x 2 - lambda3 * x 0,
    (lambda1 / N) * x 0 * x 1 + (lambda2 / N) * x 0 * x 2 - (alpha1 + alpha2) * x 1,
    alpha1 * x 1 - (beta1 + beta2) * x 2,
    alpha2 * x 1,
    beta1 * x 2,
    beta2 * x 2,
    lambda3 * x 0]

/--
**Extinction threshold of an SEIR model with exposed-stage transmission and susceptible quarantine**
**Model.** A closed population of size $N=S+E+I+E_r+R+D+Q$ is split into susceptible $S$, exposed
(latent but infectious) $E$, symptomatic infected $I$, unreported recovered-from-exposed $E_r$,
recovered $R$, dead $D$ and home-quarantined $Q$:

$$\begin{aligned}\dot S&=-\frac{\lambda_1}{N}SE-\frac{\lambda_2}{N}SI-\lambda_3S, & \dot
E&=\frac{\lambda_1}{N}SE+\frac{\lambda_2}{N}SI-(\alpha_1+\alpha_2)E,\\ \dot
I&=\alpha_1E-(\beta_1+\beta_2)I, & \dot E_r&=\alpha_2E,\quad \dot R=\beta_1I,\quad \dot
D=\beta_2I,\quad \dot Q=\lambda_3S,\end{aligned}$$

with contact rates $\lambda_1$ (with exposed) and $\lambda_2$ (with infected), quarantine rate
$\lambda_3\ge0$, incubation rate $\alpha_1$, recovery rate of exposed $\alpha_2$, recovery rate
$\beta_1$ and death rate $\beta_2$, all positive except possibly $\lambda_3$.

Assume N>0. Let x be a solution on [0,∞) with nonnegative initial coordinates whose sum at time zero
is N. For F=((λ₁,λ₂),(0,0)) and V=((α₁+α₂,0),(−α₁,β₁+β₂)), let
[R₀](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) be the
spectral radius of FV⁻¹. If R₀<1, then E(t)→0 and I(t)→0 as t→∞.

Source: H. Ben Fredj and F. Chérif, *Novel Corona virus disease infection in Tunisia: mathematical
model and the impact of the quarantine strategy*, arXiv:2004.10321 (2020), Section 2 (model) and
Sections 3.2–3.3 (reproduction number, extinction theorem, quarantine).
<https://doi.org/10.48550/arXiv.2004.10321> -/
theorem_wanted tendsto_zero_of_R0_lt_one (N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 : ℝ)
    (hN : 0 < N) (hlambda1 : 0 < lambda1) (hlambda2 : 0 < lambda2) (hlambda3 : 0 ≤ lambda3)
    (halpha1 : 0 < alpha1) (halpha2 : 0 < alpha2) (hbeta1 : 0 < beta1) (hbeta2 : 0 < beta2)
    (x : ℝ → Fin 7 → ℝ)
    (hsolution : IsIntegralCurveOn x
      (fun _ => field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2) (Set.Ici 0))
    (hinitial : ∀ j : Fin 7, 0 ≤ x 0 j) (hpopulation : ∑ j : Fin 7, x 0 j = N)
    (hR0 : MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (!![lambda1, lambda2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      !![alpha1 + alpha2, 0; -alpha1, beta1 + beta2] < 1) :
    Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0)

end WantedExt.Biology.SEIRQuarantineExtinctionWanted
