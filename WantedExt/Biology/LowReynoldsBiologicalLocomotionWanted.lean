/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Low-Reynolds-number biological locomotion

Formal target statements for two foundational theorems of swimming at zero Reynolds number.

1. **Purcell's scallop theorem and the Shapere–Wilczek gauge theory of self-propulsion.**
   The Stokes equations are linear and contain no time derivative, so the instantaneous
   rigid-body velocity of a force-free, torque-free deforming swimmer, measured in its body
   frame, is a linear function `A s ṡ` of the shape velocity `ṡ`, depending only on the
   current shape `s` (Shapere–Wilczek 1989). The lab-frame position `X` and the
   orientation `R` of the body frame then obey `Ẋ = R U` and `Ṙ = R ∘ W`, where
   `(U, W) = A s ṡ` is the body-frame translational velocity and angular-velocity operator.
   The statements below take any such connection `A` on a real normed shape space `E` and
   prove the geometric consequences: the net motion depends only on the oriented path in shape
   space (reparametrization invariance), every reciprocal stroke gives zero net motion (the
   scallop theorem), a flat connection gives zero net motion around every closed stroke, and a
   small closed stroke of amplitude `ε` moves the swimmer by `ε ^ 2` times one half of the loop
   integral of the curvature `F = dA + [A, A]`, up to `O(ε ^ 3)`.
2. **G. I. Taylor's swimming sheet (1951).** An inextensible sheet whose material points move
   transversely as `y = b sin (k x - ω t)` in a two-dimensional Stokes fluid. Expanding the
   stream function as `ψ = b ψ₁ + b ^ 2 ψ₂ + ⋯`, the first-order flow carries no net velocity
   at infinity and the second-order flow carries the uniform velocity `ω k / 2` relative to the
   sheet, so the sheet swims against the direction of wave propagation with speed
   `ω k b ^ 2 / 2 = c (k b) ^ 2 / 2` at leading order, where `c = ω / k` is the phase speed.

Sources:
- E. M. Purcell, *Life at low Reynolds number*, Amer. J. Phys. 45 (1977), 3–11.
- A. Shapere and F. Wilczek, *Geometry of self-propulsion at low Reynolds number*, J. Fluid Mech.
  198 (1989), 557–585.
- E. Lauga and T. R. Powers, *The hydrodynamics of swimming microorganisms*, Rep. Prog. Phys. 72
  (2009), 096601.
- G. I. Taylor, *Analysis of the swimming of microscopic organisms*, Proc. R. Soc. Lond. A 209
  (1951), 447–461.
- S. Childress, *Mechanics of Swimming and Flying*, Cambridge University Press, 1981.
-/

@[expose] public section

open Asymptotics Filter Topology

namespace WantedExt.Biology.LowReynoldsBiologicalLocomotionWanted

/-! ## The scallop theorem and the Shapere–Wilczek gauge theory -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The swimming kinematics of a deforming body along the shape stroke `s : ℝ → E` on the time
interval `[0, T]`, for the connection `A`, which sends a shape `σ` and a shape velocity `v` to
the body-frame rigid velocity `A σ v = (U, W)`: a translational velocity
`U : EuclideanSpace ℝ (Fin 3)` and an angular-velocity operator `W`. The lab-frame position `X`
and the orientation `R` of the body frame are continuous on `[0, T]` and, for `0 < t < T`,
satisfy `Ẋ t = R t U` and `Ṙ t = R t ∘ W` with `(U, W) = A (s t) (ṡ t)` (Shapere–Wilczek
1989). -/
def SolvesSwimmingKinematics
    (A : E → E →L[ℝ] (EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (s : ℝ → E) (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3))
    (R : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn X (Set.Icc 0 T) ∧ ContinuousOn R (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt X (R t (A (s t) (deriv s t)).1) t ∧
      HasDerivAt R ((R t).comp (A (s t) (deriv s t)).2) t

/-- The Lie bracket of the Lie algebra of rigid (more generally affine) motions, whose elements
are pairs `(U, W)` of a translational velocity and a linear angular-velocity operator; it is
the matrix commutator of `[[W, U], [0, 0]]` and gives
`[(U₁, W₁), (U₂, W₂)] = (W₁ U₂ - W₂ U₁, W₁ ∘ W₂ - W₂ ∘ W₁)`. -/
noncomputable def rigidBracket
    (a b : EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  (a.2 b.1 - b.2 a.1, a.2.comp b.2 - b.2.comp a.2)

/-- The curvature `F = dA + [A, A]` of the swimming connection `A` at the shape `σ`, evaluated
on the shape directions `v` and `w`:
`F σ (v, w) = D A σ v w - D A σ w v + [A σ v, A σ w]` (Shapere–Wilczek 1989). -/
noncomputable def swimmingCurvature
    (A : E → E →L[ℝ] (EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (σ v w : E) :
    EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  fderiv ℝ A σ v w - fderiv ℝ A σ w v + rigidBracket (A σ v) (A σ w)

/-- **Purcell's scallop theorem and reparametrization invariance** (Purcell 1977; Shapere and
Wilczek 1989; Lauga and Powers 2009, Section 4.4). Let `A` be a continuous swimming
connection on the shape space `E`, as given by the linear, time-independent Stokes equations.

1. (Reparametrization invariance) Let `σ : ℝ → E` and the time change `φ : ℝ → ℝ` be
   continuously differentiable, with `φ 0 = 0` and `φ` mapping `[0, T₂]` into `[0, T₁]`. If
   `(X₁, R₁)` solves the swimming kinematics along `σ` on `[0, T₁]`, `(X₂, R₂)` solves them
   along `σ ∘ φ` on `[0, T₂]`, and both start from the same configuration, then
   `X₂ τ = X₁ (φ τ)` and `R₂ τ = R₁ (φ τ)` for every `τ ∈ [0, T₂]`: the motion depends on the
   shape path, not on the rate at which it is traversed.
2. (Scallop theorem) Let `σ : ℝ → E` and `θ : ℝ → ℝ` be continuously differentiable with
   `θ T = θ 0` for some `T ≥ 0`, so that the stroke `σ ∘ θ` traces the one-dimensional curve
   `σ` back and forth. Every solution `(X, R)` of the swimming kinematics along `σ ∘ θ` on
   `[0, T]` returns to its initial configuration: `X T = X 0` and `R T = R 0`. -/
theorem_wanted scallop_theorem_reparametrization_invariance
    (A : E → E →L[ℝ] (EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (hA : Continuous A) :
    (∀ (σ : ℝ → E) (φ : ℝ → ℝ) (T₁ T₂ : ℝ), ContDiff ℝ 1 σ → ContDiff ℝ 1 φ → φ 0 = 0 →
      Set.MapsTo φ (Set.Icc 0 T₂) (Set.Icc 0 T₁) →
      ∀ (X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 3))
        (R₁ R₂ : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        SolvesSwimmingKinematics A σ T₁ X₁ R₁ →
        SolvesSwimmingKinematics A (σ ∘ φ) T₂ X₂ R₂ →
        X₂ 0 = X₁ 0 → R₂ 0 = R₁ 0 →
        ∀ τ ∈ Set.Icc 0 T₂, X₂ τ = X₁ (φ τ) ∧ R₂ τ = R₁ (φ τ)) ∧
    ∀ (σ : ℝ → E) (θ : ℝ → ℝ) (T : ℝ), ContDiff ℝ 1 σ → ContDiff ℝ 1 θ → 0 ≤ T →
      θ T = θ 0 →
      ∀ (X : ℝ → EuclideanSpace ℝ (Fin 3))
        (R : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        SolvesSwimmingKinematics A (σ ∘ θ) T X R → X T = X 0 ∧ R T = R 0

/-- **Shapere–Wilczek holonomy and curvature theorem** (Shapere and Wilczek 1989).
Let `A` be a twice continuously differentiable swimming connection on the shape space `E`.

1. (Flat connections give no net motion) If the curvature vanishes identically,
   `swimmingCurvature A σ v w = 0` for all `σ v w`, then every solution `(X, R)` of the
   swimming kinematics along a continuously differentiable closed stroke `γ` on `[0, T]`, with
   `T ≥ 0` and `γ T = γ 0`, satisfies `X T = X 0` and `R T = R 0`.
2. (Small strokes and curvature) Let `s₀ ∈ E`, and let `γ : ℝ → E` be continuously
   differentiable with `γ T = γ 0` for some `T ≥ 0`. For each amplitude `ε`, let
   `(X ε, R ε)` solve the swimming kinematics along the stroke `t ↦ s₀ + ε • γ t` on `[0, T]`
   from the initial configuration `(X₀, R₀)`. With
   `K = (1 / 2) • ∫ t in 0..T, swimmingCurvature A s₀ (γ t) (γ' t)`, the net motion satisfies
   `X ε T = X₀ + ε ^ 2 • R₀ K.1 + O(ε ^ 3)` and `R ε T = R₀ + ε ^ 2 • R₀ ∘ K.2 + O(ε ^ 3)` as
   `ε → 0`. -/
theorem_wanted shapere_wilczek_holonomy_curvature
    (A : E → E →L[ℝ] (EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (hA : ContDiff ℝ 2 A) :
    ((∀ σ v w : E, swimmingCurvature A σ v w = 0) →
      ∀ (γ : ℝ → E) (T : ℝ), ContDiff ℝ 1 γ → 0 ≤ T → γ T = γ 0 →
      ∀ (X : ℝ → EuclideanSpace ℝ (Fin 3))
        (R : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        SolvesSwimmingKinematics A γ T X R → X T = X 0 ∧ R T = R 0) ∧
    ∀ (s₀ : E) (γ : ℝ → E) (T : ℝ), ContDiff ℝ 1 γ → 0 ≤ T → γ T = γ 0 →
      ∀ (X₀ : EuclideanSpace ℝ (Fin 3))
        (R₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
        (R : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        (∀ ε : ℝ, SolvesSwimmingKinematics A (fun t => s₀ + ε • γ t) T (X ε) (R ε) ∧
          X ε 0 = X₀ ∧ R ε 0 = R₀) →
        let K := (1 / 2 : ℝ) •
          (∫ t in (0 : ℝ)..T, swimmingCurvature A s₀ (γ t) (deriv γ t))
        (fun ε : ℝ => X ε T - (X₀ + (ε ^ 2) • R₀ K.1)) =O[𝓝 0] (fun ε : ℝ => ε ^ 3) ∧
        (fun ε : ℝ => R ε T - (R₀ + (ε ^ 2) • R₀.comp K.2)) =O[𝓝 0] (fun ε : ℝ => ε ^ 3)

/-! ## Taylor's swimming sheet -/

/-- The biharmonic operator
`Δ² ψ = ∂⁴ψ/∂x⁴ + 2 ∂⁴ψ/∂x²∂y² + ∂⁴ψ/∂y⁴` of a function `ψ` of the plane coordinates
`(x, y)`, evaluated at `(x, y)`. A planar Stokes flow has a stream function `ψ` with
`Δ² ψ = 0`, velocity `(∂ψ/∂y, -∂ψ/∂x)`. -/
noncomputable def planeBiharmonic (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv 4 (fun x' => ψ x' y) x +
    2 * iteratedDeriv 2 (fun x' => iteratedDeriv 2 (fun y' => ψ x' y') y) x +
    iteratedDeriv 4 (fun y' => ψ x y') y

/-- Taylor's first-order stream function at time `t` for the sheet `y = b sin (k x - ω t)`:
`ψ₁ x y = (ω / k) (1 + k y) e^(-k y) sin (k x - ω t)` (Taylor 1951). -/
noncomputable def taylorFirstOrderStream (ω k t x y : ℝ) : ℝ :=
  ω / k * (1 + k * y) * Real.exp (-(k * y)) * Real.sin (k * x - ω * t)

/-- Taylor's second-order stream function at time `t`:
`ψ₂ x y = (ω k / 2) y (1 - e^(-2 k y) cos (2 (k x - ω t)))` (Taylor 1951). -/
noncomputable def taylorSecondOrderStream (ω k t x y : ℝ) : ℝ :=
  ω * k / 2 * y * (1 - Real.exp (-(2 * k * y)) * Real.cos (2 * (k * x - ω * t)))

/-- **G. I. Taylor's swimming sheet theorem** (Taylor 1951; Childress 1981). Fix the
wave frequency `ω`, the wavenumber `k > 0` and a time `t`, and expand the stream function of
the Stokes flow above the sheet `y = b sin (k x - ω t)` as `b ψ₁ + b ^ 2 ψ₂ + ⋯`. No slip on the
sheet, whose material points move with velocity `(0, -b ω cos (k x - ω t))`, gives at order `b`
the conditions `∂ψ₁/∂y = 0` and `∂ψ₁/∂x = ω cos (k x - ω t)` on `y = 0`, and at order `b ^ 2`
the conditions `∂ψ₂/∂y = -sin (k x - ω t) ∂²ψ₁/∂y²` and
`∂ψ₂/∂x = -sin (k x - ω t) ∂²ψ₁/∂y∂x` on `y = 0`. Write `ψ₁ = taylorFirstOrderStream ω k t`.

1. (First order) `ψ₁` is biharmonic for `y > 0`, satisfies the first-order no-slip conditions,
   and its horizontal velocity `∂ψ₁/∂y` tends to `0` as `y → ∞`: no net flow at first order.
2. (Second order, existence) `taylorSecondOrderStream ω k t` is four times continuously
   differentiable, `2π / k`-periodic in `x`, biharmonic for `y > 0`, has bounded gradient on
   `y ≥ 0`, and satisfies the second-order no-slip conditions.
3. (Second order, swimming speed) Every function `ψ₂` with these properties (four times
   continuously differentiable on the plane, `2π / k`-periodic in `x`, biharmonic for `y > 0`,
   with bounded gradient on `y ≥ 0`, satisfying the second-order no-slip conditions) has
   horizontal velocity `∂ψ₂/∂y` tending to `ω k / 2` as `y → ∞`, for every `x`.

So, for `ω > 0`, the fluid far from the sheet moves with velocity `ω k b ^ 2 / 2` in the
direction of wave propagation relative to the sheet: the sheet swims at leading-order speed
`ω k b ^ 2 / 2 = (ω / k) (k b) ^ 2 / 2` opposite to the wave. -/
theorem_wanted taylor_swimming_sheet (ω k t : ℝ) (hk : 0 < k) :
    let ψ₁ : ℝ → ℝ → ℝ := taylorFirstOrderStream ω k t
    let IsSecondOrderStream : (ℝ → ℝ → ℝ) → Prop := fun ψ₂ =>
      ContDiff ℝ 4 (Function.uncurry ψ₂) ∧
      (∀ x y : ℝ, ψ₂ (x + 2 * Real.pi / k) y = ψ₂ x y) ∧
      (∀ x y : ℝ, 0 < y → planeBiharmonic ψ₂ x y = 0) ∧
      (∃ C : ℝ, ∀ x y : ℝ, 0 ≤ y →
        |deriv (fun x' => ψ₂ x' y) x| ≤ C ∧ |deriv (fun y' => ψ₂ x y') y| ≤ C) ∧
      ∀ x : ℝ,
        deriv (fun y => ψ₂ x y) 0 =
          -Real.sin (k * x - ω * t) * deriv (fun y => deriv (fun y' => ψ₁ x y') y) 0 ∧
        deriv (fun x' => ψ₂ x' 0) x =
          -Real.sin (k * x - ω * t) * deriv (fun y => deriv (fun x' => ψ₁ x' y) x) 0
    ((∀ x y : ℝ, 0 < y → planeBiharmonic ψ₁ x y = 0) ∧
      (∀ x : ℝ, HasDerivAt (fun y => ψ₁ x y) 0 0) ∧
      (∀ x : ℝ, HasDerivAt (fun x' => ψ₁ x' 0) (ω * Real.cos (k * x - ω * t)) x) ∧
      ∀ x : ℝ, Tendsto (fun y => deriv (fun y' => ψ₁ x y') y) atTop (𝓝 0)) ∧
    IsSecondOrderStream (taylorSecondOrderStream ω k t) ∧
    ∀ ψ₂ : ℝ → ℝ → ℝ, IsSecondOrderStream ψ₂ →
      ∀ x : ℝ, Tendsto (fun y => deriv (fun y' => ψ₂ x y') y) atTop (𝓝 (ω * k / 2))

end WantedExt.Biology.LowReynoldsBiologicalLocomotionWanted
