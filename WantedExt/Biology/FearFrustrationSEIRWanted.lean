/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.ODE.LinearizedStability
public import MathlibExt.Analysis.ODE.LinearizedInstability
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public noncomputable section

namespace WantedExt.Biology.FearFrustrationSEIRWanted

open Filter Set Topology

/-- The fast-perception, early-outbreak vector field on `x = (E, I)`:
`(β (1 − (κE)^q / (M^q + (1 + ω)(κE)^q)) I − κE, κE − γI)`, with transmission rate `β`, incubation
rate `κ`, recovery rate `γ`, threshold `M`, Hill exponent `q` and maximal frustration `ω`; `(κE)^q`
is the real power, which for `κE < 0` equals `|κE|^q cos(qπ)`, and a quotient with zero denominator
is read as `0`. -/
def field (β κ γ M q ω : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![β * (1 - (κ * x 0) ^ q / (M ^ q + (1 + ω) * (κ * x 0) ^ q)) * x 1 - κ * x 0,
    κ * x 0 - γ * x 1]

/-- The endemic equilibrium formula `(M/κ · Θ^(1/q), M/γ · Θ^(1/q))` with
`Θ = (β − γ)/(γ − ω(β − γ))`, interpreted as an endemic state only when `0 < β − γ` and
`ω(β − γ) < γ`; outside that regime the quotient is read as `0` when its denominator vanishes, and a
real power of a negative `Θ` is `|Θ|^(1/q) cos(π/q)`. -/
def endemicState (β κ γ M q ω : ℝ) : Fin 2 → ℝ :=
  let Θ := (β - γ) / (γ - ω * (β - γ))
  ![M / κ * Θ ^ (1 / q), M / γ * Θ ^ (1 / q)]

/-- Matrix of the Fréchet derivative of the reduced vector field. -/
def jacobian (β κ γ M q ω : ℝ) (e : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ (field β κ γ M q ω) e (fun k => if k = j then 1 else 0) i

/-- **Fear and frustration feedback in early-epidemic SEIR dynamics.** **Model.** Early in an
outbreak ($S\approx N$), social distancing responds to perceived risk: fear of infection rises as a
Hill function of new daily infections $\lambda E$ with threshold $M>0$ and steepness $q\ge1$, while
frustration with distancing reduces compliance by at most a fraction $\omega^*\in[0,1]$. Assuming
perception equilibrates fast, the reduced system is

$$ E'=\beta\Big(1-\frac{(\lambda E)^q}{M^q+(1+\omega^*)(\lambda E)^q}\Big)I-\lambda E,\qquad
I'=\lambda E-\gamma I, $$

with transmission rate $\beta\ge0$, incubation rate $\lambda>0$ and recovery rate $\gamma>0$;
$\omega^*=0$ is the case without frustration. Besides the disease-free state $(0,0)$, there is the
endemic state

$$ (\bar E,\bar I)=\Big(\frac M\lambda\,\Theta^{1/q},\ \frac M\gamma\,\Theta^{1/q}\Big),\qquad
\Theta=\frac{\beta-\gamma}{\gamma-\omega^*(\beta-\gamma)}, $$

which is a positive equilibrium iff $0<\beta-\gamma$ and $\omega^*(\beta-\gamma)<\gamma$. An
equilibrium $a$ is called stable if nearby nonnegative starts give global nonnegative solutions
with $\|x(t)-a\|\le Ce^{-\alpha t}\|x(0)-a\|$, for some constants $C,\alpha>0$.

**Theorem.**
1.  If $\beta<\gamma$, the disease-free state is the only nonnegative equilibrium and it is stable.
2.  If $0<\beta-\gamma$ and $\omega^*(\beta-\gamma)<\gamma$, the disease-free state is unstable, and
   the disease-free and endemic states are the only nonnegative equilibria; the endemic state is
   positive and stable, its Jacobian is that of a stable node, and every global nonnegative
   solution starting near it converges to it with each coordinate eventually monotone.
3.  If $\gamma<\omega^*(\beta-\gamma)$, the disease-free state is the only nonnegative equilibrium
   and it is unstable; every nonnegative initial state with $E+I>0$ starts a global solution,
   along which $E\to\infty$ and $I\to\infty$.

Source: Matthew D. Johnston, Bruce Pell, "A Dynamical Framework for Modeling Fear of Infection and
Frustration with Social Distancing in COVID-19 Spread", arXiv:2008.06023: Section 2
(behaviour–perception SEIR model); Section 3.1 (reduced models); Appendix A: reduced direct system,
endemic steady state and Theorem A.1.
<https://doi.org/10.48550/arXiv.2008.06023> -/
theorem_wanted fear_frustration_seir_regimes (β κ γ M q ω : ℝ)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hq : 1 ≤ q) (hω : ω ∈ Icc (0 : ℝ) 1) :
    let F := field β κ γ M q ω
    let Q : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let e := endemicState β κ γ M q ω
    let solutionOn := fun (x : ℝ → Fin 2 → ℝ) (D : Set ℝ) =>
      IsIntegralCurveOn x (fun _ => F) D ∧ MapsTo x D Q
    let stable := fun (a : Fin 2 → ℝ) =>
      ∃ r C α : ℝ, 0 < r ∧ 0 < C ∧ 0 < α ∧
        (∀ x₀ ∈ Q, ‖x₀ - a‖ < r →
          ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ solutionOn x (Ici 0)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
          solutionOn x (Icc 0 T) → ‖x 0 - a‖ < r →
          ∀ t ∈ Icc 0 T, ‖x t - a‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - a‖)
    let unstable :=
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → Fin 2 → ℝ,
          solutionOn x (Icc 0 T) ∧ ‖x 0‖ < δ ∧ ε ≤ ‖x T‖
    F 0 = 0 ∧
    ((0 < e 0 ∧ 0 < e 1 ∧ F e = 0) ↔ 0 < β - γ ∧ ω * (β - γ) < γ) ∧
    (β < γ →
      (∀ a ∈ Q, F a = 0 → a = 0) ∧ stable 0) ∧
    (0 < β - γ → ω * (β - γ) < γ →
      unstable ∧ stable e ∧
      (∀ a ∈ Q, F a = 0 → a = 0 ∨ a = e) ∧
      DifferentiableAt ℝ F e ∧
      MathlibExt.Biology.Dynamics.PlanarStability.linearType
        (jacobian β κ γ M q ω e).trace (jacobian β κ γ M q ω e).det =
          MathlibExt.Biology.Dynamics.PlanarStability.LinearType.stableNode ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ → Fin 2 → ℝ,
        solutionOn x (Ici 0) → ‖x 0 - e‖ < r →
        Tendsto x atTop (𝓝 e) ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∀ i : Fin 2,
          MonotoneOn (fun t => x t i) (Ici T) ∨ AntitoneOn (fun t => x t i) (Ici T)) ∧
    (γ < ω * (β - γ) →
      (∀ a ∈ Q, F a = 0 → a = 0) ∧ unstable ∧
      (∀ x₀ ∈ Q, 0 < x₀ 0 + x₀ 1 →
        ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ solutionOn x (Ici 0)) ∧
      (∀ x : ℝ → Fin 2 → ℝ, solutionOn x (Ici 0) → 0 < x 0 0 + x 0 1 →
        ∀ i : Fin 2, Tendsto (fun t => x t i) atTop atTop))

end WantedExt.Biology.FearFrustrationSEIRWanted
