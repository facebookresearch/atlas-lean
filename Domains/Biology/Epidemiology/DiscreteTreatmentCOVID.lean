/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A forward-Euler discrete-time COVID-19 model with treatment

Ghosh, Santra, Mahapatra, Elsonbaty and Elsadany discretize a continuous epidemic model with a
susceptible class $S$, an untreated infectious class $I$ and an isolated treated class $T$ by
the forward-Euler scheme with step $h > 0$:

$$S_{n+1} = S_n + h\Big[\Lambda - \frac{\alpha S_n I_n}{1 + \delta T_n} - (\gamma_1 + d_1) S_n\Big],
\qquad T_{n+1} = T_n + h\big[\beta I_n - (\gamma_2 + d_1 + d_2) T_n\big],$$

$$I_{n+1} = I_n + h\Big[\frac{\alpha S_n I_n}{1 + \delta T_n} - (\beta + d_1) I_n\Big].$$

Here $\Lambda$ is the recruitment rate, $\alpha$ the transmission rate, $\delta$ the saturation
of the incidence by treated individuals, $\beta$ the rate at which infectious individuals are
treated and isolated, $\gamma_1$ and $\gamma_2$ the rates at which susceptible and treated
individuals leave their classes, $d_1$ the natural death rate and $d_2$ the disease death rate.
The disease-free equilibrium is $(S_0, 0, 0)$ with $S_0 = \Lambda/(\gamma_1 + d_1)$.

## Main definitions

* `Params`: the positive parameters of the model, the step $h$ included;
* `step`, `susceptibleDFE`, `dfe`: the forward-Euler map on $(S, I, T)$, the susceptible level
  of the disease-free equilibrium, and that equilibrium;
* `newInfectionMatrix`, `transitionMatrix`: the continuous-time blocks $\mathcal F$ and
  $\mathcal V$ of the infected classes $(I, T)$ at the disease-free equilibrium;
* `infectedNewMatrix`, `infectedSurvivalMatrix`: the blocks $\Phi = h\mathcal F$ and
  $H = I - h\mathcal V$ of the discretized map;
* `jacobian`: the Jacobian matrix of `step` at the disease-free equilibrium.

What these matrices are, and that the reproduction number they give does not depend on the step,
is stated in
`WantedExt.Biology.Epidemiology.DiscreteNextGenerationForwardEulerWanted`.

## References

* D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A discrete-time
  epidemic model for the analysis of transmission of COVID19 based upon data of epidemiological
  parameters", *The European Physical Journal Special Topics* (2022),
  <https://doi.org/10.1140/epjs/s11734-022-00537-2>, Eqs. (2)–(5) and the subsection
  "Computations of basic reproduction number".
* L. J. S. Allen and P. van den Driessche, "The basic reproduction number in some discrete-time
  epidemic models", *Journal of Difference Equations and Applications* 14 (2008) 1127–1147,
  <https://doi.org/10.1080/10236190802332308>, Theorem 2.1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.DiscreteTreatmentCOVID

/-- **Parameters of the discrete-time COVID-19 model with treatment.** The recruitment rate
$\Lambda$, the transmission rate $\alpha$, the saturation $\delta$ of the incidence by treated
individuals, the treatment rate $\beta$, the rates $\gamma_1$ and $\gamma_2$ at which
susceptible and treated individuals leave their classes, the natural death rate $d_1$, the
disease death rate $d_2$ and the step $h$ of the forward-Euler scheme, all positive.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022),
Eqs. (2)–(5). -/
structure Params where
  /-- The recruitment rate $\Lambda$. -/
  Λ : ℝ
  /-- The transmission rate $\alpha$. -/
  α : ℝ
  /-- The saturation $\delta$ of the incidence by treated individuals. -/
  δ : ℝ
  /-- The rate $\beta$ at which infectious individuals are treated and isolated. -/
  β : ℝ
  /-- The rate $\gamma_1$ at which susceptible individuals leave their class. -/
  γ₁ : ℝ
  /-- The rate $\gamma_2$ at which treated individuals leave their class. -/
  γ₂ : ℝ
  /-- The natural death rate $d_1$. -/
  d₁ : ℝ
  /-- The disease death rate $d_2$. -/
  d₂ : ℝ
  /-- The step $h$ of the forward-Euler scheme. -/
  h : ℝ
  /-- The recruitment rate is positive. -/
  recruitment_pos : 0 < Λ
  /-- The transmission rate is positive. -/
  transmission_pos : 0 < α
  /-- The saturation of the incidence is positive. -/
  saturation_pos : 0 < δ
  /-- The treatment rate is positive. -/
  treatment_pos : 0 < β
  /-- The rate at which susceptible individuals leave their class is positive. -/
  susceptible_exit_pos : 0 < γ₁
  /-- The rate at which treated individuals leave their class is positive. -/
  treated_exit_pos : 0 < γ₂
  /-- The natural death rate is positive. -/
  natural_death_pos : 0 < d₁
  /-- The disease death rate is positive. -/
  disease_death_pos : 0 < d₂
  /-- The step is positive. -/
  step_pos : 0 < h

/-- **One step of the forward-Euler discretization.** The state $(S, I, T)$ of susceptible,
untreated infectious and isolated treated individuals is sent to

$$\Big(S + h\big[\Lambda - \tfrac{\alpha S I}{1 + \delta T} - (\gamma_1 + d_1) S\big],\
I + h\big[\tfrac{\alpha S I}{1 + \delta T} - (\beta + d_1) I\big],\
T + h\big[\beta I - (\gamma_2 + d_1 + d_2) T\big]\Big).$$

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022),
Eqs. (2)–(5). -/
noncomputable def step (p : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 + p.h * (p.Λ - p.α * x 0 * x 1 / (1 + p.δ * x 2) - (p.γ₁ + p.d₁) * x 0),
    x 1 + p.h * (p.α * x 0 * x 1 / (1 + p.δ * x 2) - (p.β + p.d₁) * x 1),
    x 2 + p.h * (p.β * x 1 - (p.γ₂ + p.d₁ + p.d₂) * x 2)]

/-- **The susceptible level of the disease-free equilibrium.** The value
$S_0 = \Lambda/(\gamma_1 + d_1)$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number". -/
noncomputable def susceptibleDFE (p : Params) : ℝ := p.Λ / (p.γ₁ + p.d₁)

/-- **The disease-free equilibrium.** The state $(S_0, 0, 0)$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number". -/
noncomputable def dfe (p : Params) : Fin 3 → ℝ := ![susceptibleDFE p, 0, 0]

/-- **New infections at the disease-free equilibrium.** The matrix
$\mathcal F = \begin{pmatrix} \alpha S_0 & 0 \\ 0 & 0\end{pmatrix}$ of the continuous-time model
for the infected classes $(I, T)$: only untreated infectious individuals produce new infections,
and the incidence has derivative zero in $T$ at the equilibrium.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number". -/
noncomputable def newInfectionMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.α * susceptibleDFE p, 0; 0, 0]

/-- **Transfers between the infected classes.** The matrix
$\mathcal V = \begin{pmatrix} \beta + d_1 & 0 \\ -\beta & \gamma_2 + d_1 + d_2\end{pmatrix}$ of
the continuous-time model for the infected classes $(I, T)$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number". -/
noncomputable def transitionMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.β + p.d₁, 0; -p.β, p.γ₂ + p.d₁ + p.d₂]

/-- **New infections of the discretized map.** The block $\Phi = h\mathcal F$ of the Jacobian of
`step` at the disease-free equilibrium.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number", read with the forward-Euler scheme of
Eqs. (2)–(5). -/
noncomputable def infectedNewMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  p.h • newInfectionMatrix p

/-- **Survival and transfers of the discretized map.** The block $H = I - h\mathcal V$ of the
Jacobian of `step` at the disease-free equilibrium.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), the
subsection "Computations of basic reproduction number", read with the forward-Euler scheme of
Eqs. (2)–(5). -/
noncomputable def infectedSurvivalMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - p.h • transitionMatrix p

/-- **The Jacobian at the disease-free equilibrium.** The matrix

$$\begin{pmatrix} 1 - h(\gamma_1 + d_1) & -h\alpha S_0 & 0\\ 0 & 1 + h(\alpha S_0 - (\beta +
d_1)) & 0\\ 0 & h\beta & 1 - h(\gamma_2 + d_1 + d_2)\end{pmatrix}$$

of partial derivatives of `step` at $(S_0, 0, 0)$, in the order $(S, I, T)$.

Source: D. Ghosh, P. K. Santra, G. S. Mahapatra, A. Elsonbaty and A. A. Elsadany, "A
discrete-time epidemic model for the analysis of transmission of COVID19 based upon data of
epidemiological parameters", *The European Physical Journal Special Topics* (2022), Theorem 3
and the subsection "Computations of basic reproduction number". -/
noncomputable def jacobian (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - p.h * (p.γ₁ + p.d₁), -(p.h * p.α * susceptibleDFE p), 0;
     0, 1 + p.h * (p.α * susceptibleDFE p - (p.β + p.d₁)), 0;
     0, p.h * p.β, 1 - p.h * (p.γ₂ + p.d₁ + p.d₂)]

end Domains.Biology.Epidemiology.DiscreteTreatmentCOVID
