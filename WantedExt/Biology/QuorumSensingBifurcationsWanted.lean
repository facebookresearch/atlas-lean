/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Bifurcations in a quorum-sensing bacteria model

This file states the local-stability, Hopf and Bogdanov–Takens results for the
constant-autoinducer reduction of Harris, Rivera-Estay, Aguirre and Breña-Medina's
quorum-sensing model. The state is the density of motile and static bacteria. The Hopf
statement uses the source's equilibrium parametrization and the invariant derivative definition
of the first Lyapunov coefficient; the source's equation (20) is not used because its displayed
expression does not have the coefficient's sign throughout its stated parameter domain.
The Bogdanov–Takens statement records both its algebraic criteria and local topological,
time-orientation-preserving orbital equivalence to the standard two-parameter normal form.

The source's numerical Shilnikov bifurcations in the full three-component model are out of
scope.

## Reference

M. Harris, V. Rivera-Estay, P. Aguirre and V. F. Breña-Medina, "Multiple local and global
bifurcations and their role in quorum sensing dynamics", *The ANZIAM Journal* 67 (2025), e17,
<https://doi.org/10.1017/s1446181125000100>; numbering of arXiv:2409.02764v3: Sections 3.2,
4.2 and 4.3, <https://doi.org/10.48550/arXiv.2409.02764>.

Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Springer (2004),
Sections 2.4 and 3.4, for parameter-dependent topological equivalence and the invariant
first-Lyapunov formula.
-/

@[expose] public noncomputable section

open Filter Matrix Set Topology
open scoped ContDiff Matrix Topology

namespace WantedExt.Biology.QuorumSensingBifurcationsWanted

/-- The planar state `(u, v)` of motile- and static-bacteria densities. -/
abbrev State := Fin 2 → ℝ

/-- Parameters of the constant-autoinducer reduction: production `a`, response `e`, bacterial
decay `b`, and saturation `K`. -/
structure Params where
  /-- Basal production rate. -/
  a : ℝ
  /-- Static-bacteria response to the autoinducer, appearing through the product `a * e`. -/
  e : ℝ
  /-- Bacterial decay rate. -/
  b : ℝ
  /-- Saturation constant. -/
  K : ℝ

/-- The biological parameter domain. -/
def Params.Admissible (p : Params) : Prop := 0 < p.a ∧ 0 < p.e ∧ 0 < p.b ∧ 0 < p.K

/-- The biological state domain `u ≥ 0`, `v > 0`. -/
def physical : Set State := {x | 0 ≤ x 0 ∧ 0 < x 1}

/-- The constant-autoinducer vector field, system (8) of Harris et al. Real division is
totalized; every result below is restricted to `physical`, where the displayed denominator is
positive for admissible parameters. -/
def field (p : Params) (x : State) : State :=
  ![x 0 ^ 2 / (x 1 * (1 + p.K * x 0 ^ 2)) + p.a - p.b * x 0,
    x 0 ^ 2 + p.a * p.e - x 1]

/-- A positive steady state of the quorum-sensing field. -/
def Equilibrium (p : Params) (x : State) : Prop := x ∈ physical ∧ field p x = 0

/-- The state Jacobian of `field`, as displayed in equation (10). -/
def jacobian (p : Params) (x : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2 * x 0 / (x 1 * (1 + p.K * x 0 ^ 2) ^ 2) - p.b,
      -(x 0 ^ 2 / ((1 + p.K * x 0 ^ 2) * x 1 ^ 2))],
    ![2 * x 0, -1]]

/-- The quantity `𝒥` in the local-stability calculation. -/
def localJ (p : Params) (x : State) : ℝ :=
  2 * x 0 / (x 1 * (1 + p.K * x 0 ^ 2) ^ 2)

/-- The corrected determinant threshold `Θ`. Direct differentiation of equation (10) gives
`det J = b - Θ`; the expression printed before Proposition 1 of the source has a different
power of `1 + K u²`. -/
def localTheta (p : Params) (x : State) : ℝ :=
  localJ p x - 2 * x 0 ^ 3 / (x 1 ^ 2 * (1 + p.K * x 0 ^ 2))

/-- A forward integral curve that stays in the biological state domain. -/
def ForwardPhysicalSolution (F : State → State) (γ : ℝ → State) : Prop :=
  IsIntegralCurveOn γ (fun _ => F) (Ici 0) ∧ ∀ t, 0 ≤ t → γ t ∈ physical

/-- Nonlinear local asymptotic stability relative to the biological state domain. -/
def LocallyAsymptoticallyStable (F : State → State) (x : State) : Prop :=
  F x = 0 ∧
    (∃ r > 0, ∀ y ∈ physical, dist y x < r →
      ∃ γ : ℝ → State, ForwardPhysicalSolution F γ ∧ γ 0 = y) ∧
    (∀ ε > 0, ∃ r > 0, ∀ γ : ℝ → State, ForwardPhysicalSolution F γ →
      dist (γ 0) x < r → ∀ t, 0 ≤ t → dist (γ t) x < ε) ∧
    ∃ r > 0, ∀ γ : ℝ → State, ForwardPhysicalSolution F γ →
      dist (γ 0) x < r → Tendsto γ atTop (𝓝 x)

/-- A local repeller: the equilibrium is locally asymptotically stable for reversed time. -/
def Repeller (p : Params) (x : State) : Prop :=
  LocallyAsymptoticallyStable (fun y => -field p y) x

/-- A positive dynamical saddle: there are nonconstant physical trajectories converging to
the equilibrium in forward time and in reversed time. -/
def Saddle (p : Params) (x : State) : Prop :=
  Equilibrium p x ∧
    ∃ γs γu : ℝ → State,
      ForwardPhysicalSolution (field p) γs ∧
      ForwardPhysicalSolution (fun y => -field p y) γu ∧
      γs 0 ≠ x ∧ γu 0 ≠ x ∧ Tendsto γs atTop (𝓝 x) ∧ Tendsto γu atTop (𝓝 x)

/-- **Local stability classification.** At a positive steady state the Jacobian has trace
`𝒥 - b - 1` and determinant `b - Θ`. Therefore negative trace and positive determinant give a
locally asymptotically stable equilibrium, positive trace and positive determinant give a
repeller, and negative determinant gives a saddle.

The model and classification are Proposition 1 and equation (10) of Harris et al., Section 3.2.
The determinant identity is derived here by direct differentiation of their displayed Jacobian;
the expression printed in the paragraph before Proposition 1 differs when `K > 0`. -/
public theorem_wanted local_stability (p : Params) (hp : p.Admissible) (x : State)
    (hx : Equilibrium p x) :
    LinearMap.toMatrix' (fderiv ℝ (field p) x : State →ₗ[ℝ] State) = jacobian p x ∧
      (jacobian p x).trace = localJ p x - p.b - 1 ∧
      (jacobian p x).det = p.b - localTheta p x ∧
      (localJ p x < p.b + 1 → p.b > localTheta p x →
        LocallyAsymptoticallyStable (field p) x) ∧
      (localJ p x > p.b + 1 → p.b > localTheta p x → Repeller p x) ∧
      (p.b < localTheta p x → Saddle p x)

/-! ## Hopf bifurcation -/

/-- Parameters expressed through a prescribed positive equilibrium `(U, V)` and the unfolding
parameters `(b, K)`, equation (12). -/
def equilibriumParams (U V b K : ℝ) : Params :=
  let q := b * (1 + K * U ^ 2) * V - U
  { a := U * q / (V + K * U ^ 2 * V)
    e := (V - U ^ 2) * (V + K * U ^ 2 * V) / (U * q)
    b := b
    K := K }

/-- The source's positive parameter set `Λ` for the equilibrium parametrization. -/
def InLambda (U V b K : ℝ) : Prop :=
  0 < U ∧ 0 < V ∧ 0 < b ∧ 0 < K ∧ 0 < b * (1 + K * U ^ 2) * V - U ∧ 0 < V - U ^ 2

/-- Determinant of the Jacobian on the trace-zero Hopf surface, equation (15). -/
def hopfDet (U V K : ℝ) : ℝ :=
  (2 * U ^ 3 - V ^ 2 - K * U ^ 2 * V ^ 2) / ((1 + K * U ^ 2) * V ^ 2)

/-- The complexification of the planar state space. -/
abbrev ComplexState := Fin 2 → ℂ

/-- Holomorphic complexification of `field`, used to define the multilinear derivatives in the
first-Lyapunov formula. -/
def complexField (p : Params) (z : ComplexState) : ComplexState :=
  ![z 0 ^ 2 / (z 1 * (1 + (p.K : ℂ) * z 0 ^ 2)) + p.a - p.b * z 0,
    z 0 ^ 2 + p.a * p.e - z 1]

/-- Complexification of a real state. -/
def complexPoint (x : State) : ComplexState := fun i => x i

/-- Hermitian pairing on complexified planar states. -/
def complexInner (p q : ComplexState) : ℂ := ∑ i, star (p i) * q i

/-- The bilinear second differential of the complexified vector field. -/
def secondDifferential (p : Params) (x u v : ComplexState) : ComplexState :=
  fderiv ℂ (fun y : ComplexState => fderiv ℂ (complexField p) y v) x u

/-- The trilinear third differential of the complexified vector field. -/
def thirdDifferential (p : Params) (x u v w : ComplexState) : ComplexState :=
  fderiv ℂ (fun y : ComplexState => secondDifferential p y v w) x u

/-- The complex expression in the invariant first-Lyapunov formula. Here `q` is a right
eigenvector for `i * omega`, and `r` is the normalized left eigenvector for `-i * omega`. -/
def firstLyapunovExpression (p : Params) (x : State) (omega : ℝ)
    (q r : ComplexState) : ℂ :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := (jacobian p x).map Complex.ofRealHom
  let xc := complexPoint x
  let qbar : ComplexState := fun i => star (q i)
  let Bqbar := secondDifferential p xc q qbar
  let Bqq := secondDifferential p xc q q
  complexInner r
    (thirdDifferential p xc q q qbar -
      (2 : ℂ) • secondDifferential p xc q (A⁻¹ *ᵥ Bqbar) +
      secondDifferential p xc qbar
        (((2 * (omega : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)⁻¹ *ᵥ Bqq))

/-- `l₁` is the first Lyapunov coefficient of `field p` at `x` and Hopf frequency `omega`, in the
standard eigenvector normalization. This is the invariant derivative formula used by the Hopf
theorem, rather than equation (20) of Harris et al., whose displayed expression does not have
the coefficient's sign throughout its stated parameter domain. -/
def IsFirstLyapunovCoefficient (p : Params) (x : State) (omega l₁ : ℝ) : Prop :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := (jacobian p x).map Complex.ofRealHom
  ∃ q r : ComplexState, q ≠ 0 ∧ r ≠ 0 ∧
    A *ᵥ q = ((omega : ℂ) * Complex.I) • q ∧
    A.transpose *ᵥ r = (-((omega : ℂ) * Complex.I)) • r ∧
    complexInner r q = 1 ∧ l₁ = (firstLyapunovExpression p x omega q r).re / (2 * omega)

/-- A nonconstant physical periodic solution with the displayed positive period. -/
def PeriodicSolution (p : Params) (γ : ℝ → State) (T : ℝ) : Prop :=
  0 < T ∧ IsIntegralCurve γ (fun _ => field p) ∧ (∀ t, γ t ∈ physical) ∧
    Function.Periodic γ T ∧ ∃ s t, γ s ≠ γ t

/-- Orbital local asymptotic stability of a trajectory, measured by distance to its range. -/
def OrbitallyAsymptoticallyStable (p : Params) (γ : ℝ → State) : Prop :=
  (∀ ε > 0, ∃ r > 0, ∀ η : ℝ → State, ForwardPhysicalSolution (field p) η →
    Metric.infDist (η 0) (range γ) < r →
      ∀ t, 0 ≤ t → Metric.infDist (η t) (range γ) < ε) ∧
    ∃ r > 0, ∀ η : ℝ → State, ForwardPhysicalSolution (field p) η →
      Metric.infDist (η 0) (range γ) < r →
        Tendsto (fun t => Metric.infDist (η t) (range γ)) atTop (𝓝 0)

/-- Orbital instability: arbitrarily close initial conditions have forward trajectories that
leave a fixed neighborhood of the orbit. -/
def UnstableOrbit (p : Params) (γ : ℝ → State) : Prop :=
  ∃ ε > 0, ∀ r > 0, ∃ η : ℝ → State, ∃ t ≥ 0,
    ForwardPhysicalSolution (field p) η ∧ Metric.infDist (η 0) (range γ) < r ∧
      ε ≤ Metric.infDist (η t) (range γ)

/-- **Hopf bifurcation at a positive equilibrium.** On the trace-zero surface, positive
determinant and nonzero first Lyapunov coefficient give nonconstant periodic solutions for
nearby values of `b` in the equilibrium parametrization. A negative coefficient gives an
orbitally stable cycle and a positive coefficient an unstable cycle.

Source: Harris et al., Section 4.2, equations (12), (15), and Theorem 3. The first Lyapunov
coefficient is defined by the invariant derivative formula above; equation (20) of the source is
not used because its displayed expression does not have the coefficient's sign throughout `Λ`. -/
public theorem_wanted hopf_bifurcation {U V b K : ℝ} (hΛ : InLambda U V b K)
    (htr : (jacobian (equilibriumParams U V b K) ![U, V]).trace = 0)
    (hdet : 0 < hopfDet U V K) (l₁ : ℝ)
    (hl₁ : IsFirstLyapunovCoefficient (equilibriumParams U V b K) ![U, V]
      (Real.sqrt (hopfDet U V K)) l₁)
    (hl₁ne : l₁ ≠ 0) :
    (equilibriumParams U V b K).Admissible ∧
      Equilibrium (equilibriumParams U V b K) ![U, V] ∧
      (jacobian (equilibriumParams U V b K) ![U, V]).det = hopfDet U V K ∧
      ∀ ε > 0, ∃ b' T : ℝ, ∃ γ : ℝ → State,
        0 < |b' - b| ∧ |b' - b| < ε ∧ (equilibriumParams U V b' K).Admissible ∧
        PeriodicSolution (equilibriumParams U V b' K) γ T ∧
        |T - 2 * Real.pi / Real.sqrt (hopfDet U V K)| < ε ∧
        (∀ t, dist (γ t) ![U, V] < ε) ∧
        (l₁ < 0 → OrbitallyAsymptoticallyStable (equilibriumParams U V b' K) γ) ∧
        (0 < l₁ → UnstableOrbit (equilibriumParams U V b' K) γ)

/-! ## Bogdanov–Takens bifurcation -/

/-- The region `Ω_BT` of positive equilibrium coordinates in Lemma 4. -/
def InOmegaBT (U V : ℝ) : Prop :=
  0 < U ∧ 0 < V ∧ -2 * U ^ 5 + V ^ 3 > 0 ∧ 2 * U ^ 3 - V ^ 2 > 0 ∧
    -2 * U ^ 5 + V ^ 3 - U ^ 3 * V > 0 ∧
    (U ^ 2 - V) * (2 * U ^ 5 + U ^ 3 * V - V ^ 3) > 0 ∧
    4 * U ^ 5 - U ^ 3 * V - 6 * U ^ 2 * V ^ 2 + 4 * V ^ 3 ≠ 0

/-- The critical decay parameter `b*`. -/
def btB (U V : ℝ) : ℝ := (-2 * U ^ 5 + V ^ 3) / (2 * U ^ 5)

/-- The critical saturation parameter `K*`. -/
def btK (U V : ℝ) : ℝ := (2 * U ^ 3 - V ^ 2) / (U ^ 2 * V ^ 2)

/-- The production parameter `a` selected by the equilibrium and double-zero equations. -/
def btA (U V : ℝ) : ℝ := (-2 * U ^ 5 + V ^ 3 - U ^ 3 * V) / (2 * U ^ 4)

/-- The response parameter `e` selected by the equilibrium and double-zero equations. -/
def btE (U V : ℝ) : ℝ := 2 * U ^ 4 * (U ^ 2 - V) / (2 * U ^ 5 + U ^ 3 * V - V ^ 3)

/-- Parameters at the Bogdanov–Takens point selected by `(U, V)`. -/
def btParams (U V : ℝ) : Params := { a := btA U V, e := btE U V, b := btB U V, K := btK U V }

/-- The first quadratic nondegeneracy numerator `G₁` of Lemma 6. -/
def btG1 (U V : ℝ) : ℝ := 8 * U ^ 10 - 2 * U ^ 8 * V - 4 * U ^ 5 * V ^ 3 -
  3 * U ^ 3 * V ^ 4 + 2 * V ^ 6

/-- The second quadratic nondegeneracy numerator `G₂` of Lemma 6. -/
def btG2 (U V : ℝ) : ℝ := 2 * U ^ 5 + 3 * U ^ 3 * V - 2 * V ^ 3

/-- The augmented unfolding map `(u, v, b, K) ↦ (f, g, tr J, det J)` with `a`, `e` fixed at
the values selected by `(U, V)`. -/
def unfoldingMap (U V : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p : Params := { a := btA U V, e := btE U V, b := w 2, K := w 3 }
  let x : State := ![w 0, w 1]
  ![field p x 0, field p x 1, (jacobian p x).trace, (jacobian p x).det]

/-- The standard two-parameter Bogdanov–Takens normal form. The source's displayed equation
(30) prints `μ₂ ξ₂ + ξ₂²`; its cited normal form and its own preceding derivation use
`μ₂ ξ₁ + ξ₁²`, as recorded here. -/
def btNormalField (σ : ℝ) (μ z : State) : State :=
  ![z 1, μ 0 + μ 1 * z 0 + z 0 ^ 2 + σ * z 0 * z 1]

/-- An orientation-preserving homeomorphic change of time between two time sets. -/
def OrientedTimeChange (I J : Set ℝ) (θ θInv : ℝ → ℝ) : Prop :=
  ContinuousOn θ I ∧ ContinuousOn θInv J ∧ StrictMonoOn θ I ∧
    (∀ t ∈ I, θ t ∈ J ∧ θInv (θ t) = t) ∧
    ∀ s ∈ J, θInv s ∈ I ∧ θ (θInv s) = s

/-- The homeomorphism `h` sends every local orbit of `F` in `N` to a local orbit of `G`, up to
an orientation-preserving change of time. -/
def MapsLocalOrbits (F G : State → State) (N : Set State) (h : State → State) : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ → State), IsIntegralCurveOn γ (fun _ => F) I →
    (∀ t ∈ I, γ t ∈ N) →
      ∃ (J : Set ℝ) (η : ℝ → State) (θ θInv : ℝ → ℝ),
        OrientedTimeChange I J θ θInv ∧ IsIntegralCurveOn η (fun _ => G) J ∧
          ∀ t ∈ I, η (θ t) = h (γ t)

/-- The translate by `x₀` of the image of a local coordinate map. -/
def translatedImage (x₀ : State) (h : State → State) (N : Set State) : Set State :=
  {y | ∃ z ∈ N, y = x₀ + h z}

/-- Local topological orbital equivalence of a two-parameter family to the Bogdanov–Takens
normal form. The local homeomorphism `h μ` changes state coordinates, `ρ` reparametrizes
`(b, K)`, and each orbit is reparametrized by an increasing homeomorphism of time. Only the
critical coordinate map is required to send the normal-form origin to the selected equilibrium;
for nearby parameters the equilibrium moves. -/
def BogdanovTakensNormalForm (p : Params) (x₀ : State) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∃ Nx Nμ : Set State, IsOpen Nx ∧ IsOpen Nμ ∧ 0 ∈ Nx ∧ 0 ∈ Nμ ∧
    ∃ h hInv : State → State → State, ∃ ρ ρInv : State → State,
      ρ 0 = ![p.b, p.K] ∧ h 0 0 = 0 ∧
      (∀ μ ∈ Nμ, 0 < ρ μ 0 ∧ 0 < ρ μ 1) ∧
      (∀ μ ∈ Nμ,
        (∀ z ∈ Nx, hInv μ (h μ z) = z) ∧
        ∀ y, hInv μ y ∈ Nx → h μ (hInv μ y) = y) ∧
      (∀ μ ∈ Nμ, ρInv (ρ μ) = μ) ∧
      (∀ q, ρInv q ∈ Nμ → ρ (ρInv q) = q) ∧
      (∀ μ ∈ Nμ,
        ContinuousOn (h μ) Nx ∧ ContinuousOn (hInv μ) (h μ '' Nx) ∧
        ContinuousAt ρ μ ∧ ContinuousAt ρInv (ρ μ) ∧
        ∀ z ∈ Nx, x₀ + h μ z ∈ physical) ∧
      ∀ μ ∈ Nμ,
        let q : Params := { p with b := ρ μ 0, K := ρ μ 1 }
        MapsLocalOrbits (btNormalField σ μ) (field q) Nx (fun z => x₀ + h μ z) ∧
          MapsLocalOrbits (field q) (btNormalField σ μ)
            (translatedImage x₀ (h μ) Nx) (fun y => hInv μ (y - x₀))

/-- **Bogdanov–Takens bifurcation.** Every `(U, V) ∈ Ω_BT` selects positive parameters for
which `(U, V)` is an equilibrium with a nonzero nilpotent Jacobian and regular two-parameter
unfolding. If the two quadratic normal-form numerators are nonzero, the family is locally
topologically and orbitally equivalent, with time orientation preserved, to a codimension-two
Bogdanov–Takens normal form.

Source: Harris et al., Section 4.3, Lemmas 4–6 and Theorem 7. -/
public theorem_wanted bogdanov_takens {U V : ℝ} (hΩ : InOmegaBT U V)
    (hG1 : btG1 U V ≠ 0) (hG2 : btG2 U V ≠ 0) :
    let p := btParams U V
    let x : State := ![U, V]
    let center : Fin 4 → ℝ := ![U, V, p.b, p.K]
    p.Admissible ∧ Equilibrium p x ∧
      jacobian p x * jacobian p x = 0 ∧ jacobian p x ≠ 0 ∧
      Function.Bijective (fderiv ℝ (unfoldingMap U V) center) ∧
      BogdanovTakensNormalForm p x

end WantedExt.Biology.QuorumSensingBifurcationsWanted
