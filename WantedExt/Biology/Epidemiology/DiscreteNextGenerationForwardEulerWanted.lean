/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DiscreteTreatmentCOVID
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The discrete-time next-generation theorem, and a forward-Euler COVID-19 model

For a difference-equation epidemic model $X_{n+1} = G(X_n)$ whose Jacobian at a disease-free
equilibrium is block lower triangular with infected block $\Phi + H$, Allen and van den
Driessche read the basic reproduction number off the next-generation matrix
$\Phi (I - H)^{-1}$: the equilibrium is locally asymptotically stable when
$R_0 = \rho(\Phi (I - H)^{-1}) < 1$ and unstable when $R_0 > 1$. For the forward-Euler
discretization of Ghosh, Santra, Mahapatra, Elsonbaty and Elsadany
(`Domains.Biology.Epidemiology.DiscreteTreatmentCOVID`), the blocks are $\Phi = h\mathcal F$ and
$H = I - h\mathcal V$, the factors of $h$ cancel in the next-generation matrix, and the
reproduction number is the one of the continuous model,
$\alpha\Lambda/((\gamma_1 + d_1)(\beta + d_1))$, whatever the step.

The reproduction number is `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0`, which is
$\rho(F V^{-1})$ for matrices $F$ and $V$, here $\Phi$ and $I - H$; stability of a fixed point
of a map is `MathlibExt.Dynamics.FixedPointStability.IsLocallyAsymptoticallyStableOn`, relative
to the nonnegative orthant of the states. The map is asked to be of class $C^1$ at the
equilibrium alone, since the saturated incidence of the model below is undefined where
$1 + \delta T$ vanishes, and both halves are statements about the map near the equilibrium.
The model's own stability statements stand apart from the general theorem, whose irreducibility
hypothesis its infected block does not satisfy: the treated class produces no new infections,
so that block is lower triangular with a zero entry.

## References

* L. J. S. Allen and P. van den Driessche, "The basic reproduction number in some discrete-time
  epidemic models", *Journal of Difference Equations and Applications* 14 (2008) 1127–1147,
  <https://doi.org/10.1080/10236190802332308>, Theorem 2.1.
* D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A discrete-time
  epidemic model for the analysis of transmission of COVID19 based upon data of epidemiological
  parameters", *The European Physical Journal Special Topics* (2022),
  <https://doi.org/10.1140/epjs/s11734-022-00537-2>, Eqs. (2)–(5), Theorem 1, Theorem 3 and the
  subsection "Computations of basic reproduction number".
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DiscreteNextGenerationForwardEulerWanted

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open MathlibExt.Dynamics.FixedPointStability
open Domains.Biology.Epidemiology.DiscreteTreatmentCOVID

/-! ### The discrete-time next-generation theorem -/

section General

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Discrete-time next-generation theorem, stability half** (Allen and van den Driessche,
Theorem 2.1). Let $G$ be a map of the states $(\iota \oplus \kappa \to \mathbb R)$, whose first
block of coordinates holds the infected compartments, continuously differentiable on a
neighbourhood of a disease-free equilibrium $x_0$ that lies in the nonnegative orthant and at
which the Jacobian is

$$J(x_0) = \begin{pmatrix} \Phi + H & 0 \\ A & C\end{pmatrix},$$

where $\Phi$ (new infections) and $H$ (survival and transfers within the infected compartments)
are entrywise nonnegative, $\Phi + H$ is irreducible and the spectral radii of $H$ and of $C$
are below $1$. If the basic reproduction number $R_0 = \rho(\Phi (I - H)^{-1})$ is below $1$,
then $x_0$ is locally asymptotically stable for $G$, relative to the nonnegative orthant. Unlike
the source's theorem, $G$ is not asked to map the nonnegative orthant into itself, to be
continuously differentiable away from $x_0$, or to have $x_0$ as its only disease-free
equilibrium: the conclusion comes from the linearization at $x_0$ alone.

Source: L. J. S. Allen and P. van den Driessche, "The basic reproduction number in some
discrete-time epidemic models", *Journal of Difference Equations and Applications* 14 (2008)
1127–1147, Theorem 2.1, as cited by D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and
A. A. Elsadany, "A discrete-time epidemic model for the analysis of transmission of COVID19
based upon data of epidemiological parameters", *The European Physical Journal Special Topics*
(2022), Theorem 1. -/
theorem_wanted isLocallyAsymptoticallyStableOn_of_R0_lt_one
    {G : (ι ⊕ κ → ℝ) → ι ⊕ κ → ℝ} {x₀ : ι ⊕ κ → ℝ} {Φ H : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {C : Matrix κ κ ℝ} (hG : ContDiffAt ℝ 1 G x₀) (hfix : Function.IsFixedPt G x₀)
    (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hJ : HasFDerivAt G
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.fromBlocks (Φ + H) 0 A C))) x₀)
    (hΦ : ∀ i j, 0 ≤ Φ i j) (hH : ∀ i j, 0 ≤ H i j) (hirr : (Φ + H).IsIrreducible)
    (hρH : spectralRadius ℂ (H.map (algebraMap ℝ ℂ)) < 1)
    (hρC : spectralRadius ℂ (C.map (algebraMap ℝ ℂ)) < 1)
    (hR0 : R0 Φ (1 - H) < 1) :
    IsLocallyAsymptoticallyStableOn G {x : ι ⊕ κ → ℝ | ∀ i, 0 ≤ x i} x₀

/-- **Discrete-time next-generation theorem, instability half** (Allen and van den Driessche,
Theorem 2.1). Under the hypotheses of the stability half, $G$ being continuously differentiable
on a neighbourhood of $x_0$ and nothing more, if the basic reproduction number
$R_0 = \rho(\Phi (I - H)^{-1})$ exceeds $1$, then the disease-free equilibrium is unstable: it
is not Lyapunov stable for $G$ relative to the nonnegative orthant.

Source: L. J. S. Allen and P. van den Driessche, "The basic reproduction number in some
discrete-time epidemic models", *Journal of Difference Equations and Applications* 14 (2008)
1127–1147, Theorem 2.1, as cited by D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and
A. A. Elsadany, "A discrete-time epidemic model for the analysis of transmission of COVID19
based upon data of epidemiological parameters", *The European Physical Journal Special Topics*
(2022), Theorem 1. -/
theorem_wanted not_isLyapunovStableOn_of_one_lt_R0
    {G : (ι ⊕ κ → ℝ) → ι ⊕ κ → ℝ} {x₀ : ι ⊕ κ → ℝ} {Φ H : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {C : Matrix κ κ ℝ} (hG : ContDiffAt ℝ 1 G x₀) (hfix : Function.IsFixedPt G x₀)
    (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hJ : HasFDerivAt G
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.fromBlocks (Φ + H) 0 A C))) x₀)
    (hΦ : ∀ i j, 0 ≤ Φ i j) (hH : ∀ i j, 0 ≤ H i j) (hirr : (Φ + H).IsIrreducible)
    (hρH : spectralRadius ℂ (H.map (algebraMap ℝ ℂ)) < 1)
    (hρC : spectralRadius ℂ (C.map (algebraMap ℝ ℂ)) < 1)
    (hR0 : 1 < R0 Φ (1 - H)) :
    ¬ IsLyapunovStableOn G {x : ι ⊕ κ → ℝ | ∀ i, 0 ≤ x i} x₀

end General

/-! ### The forward-Euler COVID-19 model -/

/-- **The disease-free equilibrium of the discretized model.** The state $(S_0, 0, 0)$, with
$S_0 = \Lambda/(\gamma_1 + d_1)$, is a fixed point of the forward-Euler map.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number". -/
theorem_wanted isFixedPt_dfe (p : Params) : Function.IsFixedPt (step p) (dfe p)

/-- **The Jacobian of the discretized model at the disease-free equilibrium.** The forward-Euler
map is differentiable at $(S_0, 0, 0)$ with derivative the matrix

$$\begin{pmatrix} 1 - h(\gamma_1 + d_1) & -h\alpha S_0 & 0\\ 0 & 1 + h(\alpha S_0 - (\beta +
d_1)) & 0\\ 0 & h\beta & 1 - h(\gamma_2 + d_1 + d_2)\end{pmatrix},$$

whose infected block, on the classes $(I, T)$, is $\Phi + H$ for $\Phi = h\mathcal F$ and
$H = I - h\mathcal V$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), Theorem 3
and the subsection "Computations of basic reproduction number". -/
theorem_wanted hasFDerivAt_step_dfe (p : Params) :
    HasFDerivAt (step p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian p))) (dfe p) ∧
      (jacobian p).submatrix ![1, 2] ![1, 2]
        = infectedNewMatrix p + infectedSurvivalMatrix p

/-- **The step does not change the reproduction number.** If the step satisfies
$h(\beta + d_1) \le 1$ and $h(\gamma_2 + d_1 + d_2) \le 1$, so that $H = I - h\mathcal V$ is
entrywise nonnegative, then the spectral radius of $H$ is below $1$, the inverse of $I - H$ is
$h^{-1}\mathcal V^{-1}$, and the reproduction number of the discretized model is the one of the
continuous model,

$$\rho\big(h\mathcal F\,(h\mathcal V)^{-1}\big) = \rho(\mathcal F\mathcal V^{-1})
= \frac{\alpha\Lambda}{(\gamma_1 + d_1)(\beta + d_1)},$$

whatever the step is.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number". -/
theorem_wanted R0_infectedNewMatrix_eq (p : Params) (h₁ : p.h * (p.β + p.d₁) ≤ 1)
    (h₂ : p.h * (p.γ₂ + p.d₁ + p.d₂) ≤ 1) :
    spectralRadius ℂ ((infectedSurvivalMatrix p).map (algebraMap ℝ ℂ)) < 1 ∧
      (1 - infectedSurvivalMatrix p)⁻¹ = p.h⁻¹ • (transitionMatrix p)⁻¹ ∧
      R0 (infectedNewMatrix p) (1 - infectedSurvivalMatrix p)
        = R0 (newInfectionMatrix p) (transitionMatrix p) ∧
      R0 (newInfectionMatrix p) (transitionMatrix p)
        = p.α * p.Λ / ((p.γ₁ + p.d₁) * (p.β + p.d₁))

/-- **The eigenvalues at the disease-free equilibrium.** The Jacobian of the forward-Euler map
at $(S_0, 0, 0)$ has the three eigenvalues $1 - h(\gamma_1 + d_1)$,
$1 + h(\alpha S_0 - (\beta + d_1))$ and $1 - h(\gamma_2 + d_1 + d_2)$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), Theorem 3. -/
theorem_wanted spectrum_jacobian (p : Params) :
    spectrum ℂ ((jacobian p).map (algebraMap ℝ ℂ)) =
      {((1 - p.h * (p.γ₁ + p.d₁) : ℝ) : ℂ),
       ((1 + p.h * (p.α * susceptibleDFE p - (p.β + p.d₁)) : ℝ) : ℂ),
       ((1 - p.h * (p.γ₂ + p.d₁ + p.d₂) : ℝ) : ℂ)}

/-- **The step-size conditions make the threshold exact.** If the step satisfies
$h(\gamma_1 + d_1) < 2$, $h(\gamma_2 + d_1 + d_2) < 2$ and
$h(\beta + d_1 - \alpha S_0) < 2$, then every eigenvalue of the Jacobian at the disease-free
equilibrium has modulus below $1$ exactly when the reproduction number is below $1$. The
condition on the eigenvalue $1 - h(\gamma_1 + d_1)$ of the uninfected class is a condition on
the step that the continuous model does not impose.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), Theorem 3,
whose equivalence is read here with the step-size conditions its eigenvalues need. -/
theorem_wanted spectralRadius_jacobian_lt_one_iff (p : Params)
    (h₁ : p.h * (p.γ₁ + p.d₁) < 2) (h₂ : p.h * (p.γ₂ + p.d₁ + p.d₂) < 2)
    (h₃ : p.h * (p.β + p.d₁ - p.α * susceptibleDFE p) < 2) :
    spectralRadius ℂ ((jacobian p).map (algebraMap ℝ ℂ)) < 1 ↔
      R0 (newInfectionMatrix p) (transitionMatrix p) < 1

/-- **Stability of the disease-free equilibrium of the discretized model** (Ghosh, Santra,
Mahapatra, Elsonbaty and Elsadany, Theorem 3, stability half). Under the step-size conditions
$h(\gamma_1 + d_1) < 2$, $h(\gamma_2 + d_1 + d_2) < 2$ and
$h(\beta + d_1 - \alpha S_0) < 2$, if the reproduction number is below $1$ then the
disease-free equilibrium $(S_0, 0, 0)$ is locally asymptotically stable for the forward-Euler
map, relative to the nonnegative states. The step-size conditions are not in the source; they
are needed because an eigenvalue $1 - hc$ with $hc > 2$ falls below $-1$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), Theorem 3
("locally asymptotically stable at $R_0 < 1$"), read with the step-size conditions its
eigenvalues need. -/
theorem_wanted isLocallyAsymptoticallyStableOn_dfe (p : Params)
    (h₁ : p.h * (p.γ₁ + p.d₁) < 2) (h₂ : p.h * (p.γ₂ + p.d₁ + p.d₂) < 2)
    (h₃ : p.h * (p.β + p.d₁ - p.α * susceptibleDFE p) < 2)
    (hR0 : R0 (newInfectionMatrix p) (transitionMatrix p) < 1) :
    IsLocallyAsymptoticallyStableOn (step p) {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} (dfe p)

/-- **Instability of the disease-free equilibrium of the discretized model** (Ghosh, Santra,
Mahapatra, Elsonbaty and Elsadany, Theorem 3, instability half). If the reproduction number
exceeds $1$, then the disease-free equilibrium $(S_0, 0, 0)$ is not Lyapunov stable for the
forward-Euler map, relative to the nonnegative states. No step-size condition is needed: the
eigenvalue $1 + h(\alpha S_0 - (\beta + d_1))$ then exceeds $1$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), Theorem 3
("unstable at $R_0 > 1$"). -/
theorem_wanted not_isLyapunovStableOn_dfe (p : Params)
    (hR0 : 1 < R0 (newInfectionMatrix p) (transitionMatrix p)) :
    ¬ IsLyapunovStableOn (step p) {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} (dfe p)

end WantedExt.Biology.Epidemiology.DiscreteNextGenerationForwardEulerWanted
