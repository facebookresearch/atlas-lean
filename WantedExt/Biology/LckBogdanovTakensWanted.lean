/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Ring.Periodic

/-! # Bogdanov–Takens bifurcation in wild-type Lck -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Matrix

namespace WantedExt.Biology.LckBogdanovTakensWanted

/-- Concentrations `(x₁, x₂)`, with the sup norm. -/
abbrev State := Fin 2 → ℝ

/-- The unfolding parameters `(δ, k₃)`. -/
abbrev Parameter := Fin 2 → ℝ

/-- The positive unfolding parameters; all other constants are fixed below. -/
def Admissible (p : Parameter) : Prop := 0 < p 0 ∧ 0 < p 1

/-- The conserved total `X = x₁ + x₂ + y`, fixed to `X = 3/2` as in Kreusser and Rendall's
explicit example (Section 5). -/
def total : ℝ := 3 / 2

/-- Remaining concentration, so `x₁ + x₂ + y = X`. -/
def remaining (x : State) : ℝ := total - x 0 - x 1

/-- Positive concentrations of all reduced species. -/
def physical : Set State := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < remaining x}

/-- Rates `(k₁, …, k₇) = (8, 1, k₃, 16384/819, 1, 1, 8)` of Kreusser and Rendall's explicit
example (Section 5), where `k₃` is the second unfolding parameter. The choice `k₅ = k₆ = 1`
realizes the example's fixed ratio `ξ = 1`. -/
def rates (p : Parameter) : Fin 7 → ℝ := ![8, 1, p 1, 16384 / 819, 1, 1, 8]

/-- `β = 11/936`, the Michaelis constant of the `S_a1` dephosphorylation term in Kreusser and
Rendall's explicit example (Section 5). -/
def beta : ℝ := 11 / 936

/-- The ratio `ξ = k₆ / k₅` of the two fast phospho-transition rates. -/
def xi (p : Parameter) : ℝ := rates p 5 / rates p 4

/-- The quantity `y / (1 + ξ)`, where `y = X - x₁ - x₂` is the remaining concentration. -/
def fastComplex (p : Parameter) (x : State) : ℝ := remaining x / (1 + xi p)

/-- The reduced planar system (48)–(49) of Kreusser and Rendall, with the constants of their
explicit example (Section 5) and `y = 3/2 - x₁ - x₂`:
`x₁' = -x₁ + 8 x₂ + (16384/819) y / (11/468 + y) - k₃ x₁ (y + δ x₁)` and
`x₂' = x₁ - 8 x₂ + 4 y`.
Real division is totalized; the statement uses positive parameters and `physical`,
where both denominators are positive. -/
def vectorField (p : Parameter) (x : State) : State :=
  let k := rates p
  let y := remaining x
  ![-k 1 * x 0 + k 0 * x 1 + k 3 * (xi p * y) / (beta * (xi p + 1) + xi p * y)
      - k 2 * x 0 * (y + p 0 * x 0),
    k 1 * x 0 - k 0 * x 1 + k 6 / (xi p + 1) * y]

/-- The unfolding parameter `(δ, k₃) = (1/6, 324/7)` at the bifurcation in Kreusser and
Rendall's explicit example (Section 5). -/
def bifurcationParameter : Parameter := ![1 / 6, 324 / 7]

/-- The positive steady state `(x₁, x₂) = (1, 1/4)` at the bifurcation. -/
def bifurcationState : State := ![1, 1 / 4]

/-- A steady state in the physical concentration domain. -/
def SteadyState (p : Parameter) (x : State) : Prop :=
  x ∈ physical ∧ vectorField p x = 0

/-- State Jacobian, expressed in the standard coordinate basis. -/
def jacobian (p : Parameter) (x : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (fderiv ℝ (vectorField p) x (Pi.single j 1)) i

/-- A physical hyperbolic saddle: the planar Jacobian has negative determinant. -/
def Saddle (p : Parameter) (x : State) : Prop :=
  SteadyState p x ∧ (jacobian p x).det < 0

/-- Inverse of the source's affine Jordan coordinates
`y₁ = -x₂/3 + 1/12`, `y₂ = x₁ + 4x₂ - 2`. -/
def fromJordan (y : State) : State := ![1 + 12 * y 0 + y 1, 1 / 4 - 3 * y 0]

/-- Vector field in the affine Jordan coordinates. -/
def jordanField (p : Parameter) (y : State) : State :=
  let f := vectorField p (fromJordan y)
  ![-f 1 / 3, f 0 + 4 * f 1]

/-- Coefficient of `y₁²` in component `i` of the quadratic Taylor expansion. -/
def quadratic20 (p : Parameter) (i : Fin 2) : ℝ :=
  deriv (deriv (fun u : ℝ => jordanField p ![u, 0] i)) 0 / 2

/-- Coefficient of `y₁ y₂` in the second component of the quadratic Taylor expansion. -/
def quadratic11 (p : Parameter) : ℝ :=
  deriv (fun u : ℝ => deriv (fun v : ℝ => jordanField p ![u, v] 1) 0) 0

/-- The augmented map `(x₁, x₂, δ, k₃) ↦ (f₁, f₂, tr J, det J)` of BT.3. -/
def unfoldingMap (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p : Parameter := ![w 2, w 3]
  let x : State := ![w 0, w 1]
  ![vectorField p x 0, vectorField p x 1, (jacobian p x).trace, (jacobian p x).det]

/-- BT.0–BT.3 at the explicit point: a nonzero nilpotent linearization, nondegenerate
quadratic terms, and a nonsingular unfolding derivative. Here `a₂₀ = 0`, so BT.1
and BT.2 reduce to `b₁₁ ≠ 0` and `b₂₀ ≠ 0`. Their positive signs specify the
subcritical case that produces unstable periodic orbits. -/
def GenericSubcriticalBT : Prop :=
  let p := bifurcationParameter
  let w : Fin 4 → ℝ := ![1, 1 / 4, p 0, p 1]
  SteadyState p bifurcationState ∧
    ContDiffAt ℝ 3 (fun z : Fin 4 → ℝ =>
      vectorField ![z 2, z 3] ![z 0, z 1]) w ∧
    (∀ v : State, fderiv ℝ (jordanField p) 0 v = ![v 1, 0]) ∧
    quadratic20 p 0 = 0 ∧ 0 < quadratic20 p 1 ∧ 0 < quadratic11 p ∧
    DifferentiableAt ℝ unfoldingMap w ∧ Function.Bijective (fderiv ℝ unfoldingMap w)

/-- A forward solution that stays in the physical concentration domain. -/
def ForwardSolution (p : Parameter) (γ : ℝ → State) : Prop :=
  IsIntegralCurveOn γ (fun _ => vectorField p) (Ici 0) ∧
    ∀ t, 0 ≤ t → γ t ∈ physical

/-- Local asymptotic stability relative to physical concentrations: forward solutions
exist near the equilibrium, every sufficiently close solution stays close, and all
sufficiently close solutions converge to it. -/
def AsymptoticallyStable (p : Parameter) (x : State) : Prop :=
  SteadyState p x ∧
    (∃ r > 0, ∀ z ∈ physical, dist z x < r →
      ∃ γ : ℝ → State, ForwardSolution p γ ∧ γ 0 = z) ∧
    (∀ ε > 0, ∃ r > 0, ∀ γ : ℝ → State, ForwardSolution p γ →
      dist (γ 0) x < r → ∀ t, 0 ≤ t → dist (γ t) x < ε) ∧
    (∃ r > 0, ∀ γ : ℝ → State, ForwardSolution p γ →
      dist (γ 0) x < r → Tendsto γ atTop (𝓝 x))

/-- A nonconstant, positive-period, global integral curve in the physical domain. -/
def PeriodicSolution (p : Parameter) (γ : ℝ → State) : Prop :=
  IsIntegralCurve γ (fun _ => vectorField p) ∧ (∀ t, γ t ∈ physical) ∧
    (∃ T > 0, Function.Periodic γ T) ∧ ∃ s t, γ s ≠ γ t

/-- Failure of Lyapunov stability of the orbit as a set: arbitrarily close initial
conditions have forward trajectories that leave a fixed neighborhood of the orbit.
Distance is to the whole orbit, so changing phase alone does not witness instability. -/
def UnstableOrbit (p : Parameter) (γ : ℝ → State) : Prop :=
  ∃ ε > 0, ∀ r > 0, ∃ η : ℝ → State, ∃ t ≥ 0,
    ForwardSolution p η ∧ Metric.infDist (η 0) (range γ) < r ∧
      ε ≤ Metric.infDist (η t) (range γ)

/-- A nonconstant physical orbit returning to the same hyperbolic saddle in both
time directions. -/
def HomoclinicOrbit (p : Parameter) (s : State) (γ : ℝ → State) : Prop :=
  Saddle p s ∧ IsIntegralCurve γ (fun _ => vectorField p) ∧
    (∀ t, γ t ∈ physical) ∧ (∃ t, γ t ≠ s) ∧
    Tendsto γ atTop (𝓝 s) ∧ Tendsto γ atBot (𝓝 s)

/-- Two distinct locally asymptotically stable steady states and a third, saddle
steady state, exhausting the physical equilibria. -/
def BistableWithSaddle (p : Parameter) : Prop :=
  ∃ a b s : State, a ≠ b ∧ a ≠ s ∧ b ≠ s ∧
    AsymptoticallyStable p a ∧ AsymptoticallyStable p b ∧ Saddle p s ∧
    ∀ x ∈ physical, vectorField p x = 0 ↔ x = a ∨ x = b ∨ x = s

/-- The reduced model (48)–(49) of wild-type Lck has a generic subcritical Bogdanov–Takens
bifurcation, unstable periodic solutions and homoclinic orbits at arbitrarily nearby
admissible parameters, and two stable steady states and one saddle in the nearby
unstable-periodic regime.

This is the source's explicit instance: `X = 3/2`, `β = 11/936`, `k₁ = 8`,
`k₂ = 1`, `k₄ = 16384/819`, `k₅ = k₆ = 1`, `k₇ = 8`, varying `(δ, k₃)` about
`(1/6, 324/7)`, with bifurcation state `(1, 1/4)`. Nearby cycles and homoclinic
loops are local to that state; the coexistence clause concerns these local cycles.
Stability includes forward existence, Lyapunov stability and attraction. Exhaustion
uses the source's observation that there are at most three physical steady states.

Source: L. M. Kreusser and A. D. Rendall, "Autophosphorylation and the dynamics
of the activation of Lck", arXiv:2101.09295 (2021), Section 5, equations (48)–(57)
and Theorem 5, https://doi.org/10.48550/arXiv.2101.09295; published in Bulletin
of Mathematical Biology 83, article 64, https://doi.org/10.1007/s11538-021-00900-9. -/
public theorem_wanted exists_generic_bogdanovTakens :
    (Admissible bifurcationParameter ∧ 0 < total ∧ 0 < beta ∧
      (∀ i, 0 < rates bifurcationParameter i) ∧ GenericSubcriticalBT) ∧
    (∀ ε > 0, ∃ p q : Parameter, ∃ γ η : ℝ → State, ∃ s : State,
      Admissible p ∧ Admissible q ∧ p ≠ q ∧
      0 < dist p bifurcationParameter ∧ dist p bifurcationParameter < ε ∧
      0 < dist q bifurcationParameter ∧ dist q bifurcationParameter < ε ∧
      PeriodicSolution p γ ∧ UnstableOrbit p γ ∧
      (∀ t, dist (γ t) bifurcationState < ε) ∧ HomoclinicOrbit q s η ∧
      dist s bifurcationState < ε ∧ (∀ t, dist (η t) bifurcationState < ε)) ∧
    (∃ r > 0, ∀ p : Parameter, Admissible p →
      0 < dist p bifurcationParameter → dist p bifurcationParameter < r →
      (∃ γ : ℝ → State, PeriodicSolution p γ ∧ UnstableOrbit p γ ∧
        ∀ t, dist (γ t) bifurcationState < r) → BistableWithSaddle p)

end WantedExt.Biology.LckBogdanovTakensWanted
