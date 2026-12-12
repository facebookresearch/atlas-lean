/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.BCMRule
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.BCMSelectivityWanted

open MeasureTheory Matrix Filter Topology
open WantedExt.Biology.BCMRuleWanted

def IsForwardResponseSolution (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (a : Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ) : Prop :=
  x 0 = a ∧ ∀ t ∈ Set.Ici 0,
    HasDerivWithinAt x (F (x t)) (Set.Ici 0) t

def IsLocallyAsymptoticallyStable (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (e : Fin 2 → ℝ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ a : Fin 2 → ℝ, ‖a - e‖ < r →
    (∃ x, IsForwardResponseSolution F a x) ∧
      ∀ x, IsForwardResponseSolution F a x → Tendsto x atTop (𝓝 e)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a : Fin 2 → ℝ, ‖a - e‖ < δ →
      ∀ x, IsForwardResponseSolution F a x →
        ∀ t ∈ Set.Ici 0, ‖x t - e‖ < ε)

/-- Let `v₀ > 0` and `τw > 0`. For two orthonormal real input patterns with presentation
probabilities `p₁, p₂ > 0` summing to one, the adiabatic quadratic BCM weight field
reduces, in the response coordinates `vₖ = w ⬝ᵥ uₖ`, to the field `Fₖ(v) = pₖ * vₖ * (vₖ - θ(v)) /
τw` with threshold `θ(v) = (p₁ * v₁² + p₂ * v₂²) / v₀`; every weight curve solving the weight
equation on `[0, T)` maps to a response curve solving `v̇ = F(v)` there. `F` has at every `v` the
derivative given by the matrix `J(v)ⱼₖ = δⱼₖ * pⱼ * (2 * vⱼ - θ(v)) / τw - 2 * pⱼ * pₖ * vⱼ * vₖ /
(τw * v₀)`.
The finite input probability space has measurable singletons of masses `p₁` and `p₂`. In the
nonnegative orthant its equilibria are exactly the origin, the non-selective response `(v₀, v₀)`,
and
the two maximally selective responses `(v₀ / p₁, 0)` and `(0, v₀ / p₂)`.

The origin has zero linearization and positive quadratic drift in every strictly positive direction.
Every sufficiently small strictly positive initial response has a forward solution, and every such
solution leaves a fixed neighborhood of the origin.
The non-selective equilibrium has threshold `v₀` and Jacobian `(v₀ / τw) * !![p₁ * (1 - 2 * p₁), -2
* p₁ * p₂; -2 * p₁ * p₂, p₂ * (1 - 2 * p₂)]`, of determinant `-(p₁ * p₂ * v₀² / τw²) < 0`, one
negative and one positive eigenvalue, and is dynamically unstable even within the nonnegative
orthant.
The selective equilibria have thresholds `v₀ / p₁` and `v₀ / p₂` and diagonal Jacobians with
diagonal entries `(-v₀ / τw, -(p₂ / p₁) * v₀ / τw)` and `(-(p₁ / p₂) * v₀ / τw, -v₀ / τw)`, which
are their eigenvalues, all strictly negative and possibly repeated. Each is locally asymptotically
stable in the full real response space: nearby forward solutions exist, all such solutions converge
to the equilibrium, and the equilibrium is Lyapunov stable. Norms are the maximum norm; forward
solutions satisfy the ODE on `[0, ∞)`, with a derivative within that interval at zero.

Sources: E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron
selectivity: orientation specificity and binocular interaction in visual cortex", Journal of
Neuroscience 2(1) (1982), 32–48, §3, https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982;
G. C. Castellani, N. Intrator, H. Shouval, and L. N. Cooper, "Solutions of the BCM learning rule
in a network of lateral interacting nonlinear neurons", Network: Computation in Neural Systems
10(2) (1999), 111–121, https://doi.org/10.1088/0954-898X_10_2_001. -/
public theorem_wanted adiabatic_two_input_selectivity
    (μ : Measure (Fin 2)) [IsProbabilityMeasure μ]
    (u : Fin 2 → Fin 2 → ℝ) (p₁ p₂ v₀ τw : ℝ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hv₀ : 0 < v₀) (hτw : 0 < τw)
    (hμ₁ : μ {0} = ENNReal.ofReal p₁) (hμ₂ : μ {1} = ENNReal.ofReal p₂)
    (horth : ∀ j k : Fin 2, response (u j) (u k) = if j = k then 1 else 0) :
    let p : Fin 2 → ℝ := ![p₁, p₂]
    let R : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w k => response w (u k)
    let θ : (Fin 2 → ℝ) → ℝ := fun v => (p₁ * v 0 ^ 2 + p₂ * v 1 ^ 2) / v₀
    let F : (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun v k => p k * modification (v k) (θ v) / τw
    let J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun v j k =>
      (if j = k then p j * (2 * v j - θ v) / τw else 0) -
        2 * p j * p k * v j * v k / (τw * v₀)
    let n : Fin 2 → ℝ := ![v₀, v₀]
    let s₁ : Fin 2 → ℝ := ![v₀ / p₁, 0]
    let s₂ : Fin 2 → ℝ := ![0, v₀ / p₂]
    (∀ w : Fin 2 → ℝ,
      quasiSteadyThreshold μ u v₀ w = θ (R w) ∧
        R (weightField μ u τw w (quasiSteadyThreshold μ u v₀ w)) = F (R w)) ∧
    (∀ (T : ℝ), 0 < T → ∀ w : ℝ → Fin 2 → ℝ,
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt w
        (weightField μ u τw (w t) (quasiSteadyThreshold μ u v₀ (w t)))
        (Set.Ico 0 T) t) →
      ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun s => R (w s)) (F (R (w t))) (Set.Ico 0 T) t) ∧
    (∀ v : Fin 2 → ℝ, (∀ k, 0 ≤ v k) →
      (F v = 0 ↔ v = 0 ∨ v = n ∨ v = s₁ ∨ v = s₂)) ∧
    (∀ v : Fin 2 → ℝ,
      HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' (J v))) v) ∧
    (J 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) F 0 0) ∧
    (∀ a : Fin 2 → ℝ, (∀ k, 0 < a k) → ∀ k,
      Tendsto (fun c : ℝ => F (c • a) k / c ^ 2) (𝓝[>] 0)
        (𝓝 (p k * a k ^ 2 / τw)) ∧ 0 < p k * a k ^ 2 / τw) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin 2 → ℝ,
      (∀ k, 0 < a k) → ‖a‖ < ε →
        (∃ x, IsForwardResponseSolution F a x) ∧
          ∀ x, IsForwardResponseSolution F a x →
            ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖x t‖) ∧
    (θ n = v₀ ∧
      J n = !![p₁ * v₀ * (1 - 2 * p₁) / τw, -2 * p₁ * p₂ * v₀ / τw;
        -2 * p₁ * p₂ * v₀ / τw, p₂ * v₀ * (1 - 2 * p₂) / τw] ∧
      (J n).det = -(p₁ * p₂ * v₀ ^ 2 / τw ^ 2) ∧ (J n).det < 0 ∧
      (∃ lamNeg lamPos : ℝ, lamNeg < 0 ∧ 0 < lamPos ∧ ∀ z : ℂ,
        z ∈ spectrum ℂ ((J n).map (algebraMap ℝ ℂ)) ↔
          z = (lamNeg : ℂ) ∨ z = (lamPos : ℂ)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (a : Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ) (t : ℝ),
          (∀ k, 0 ≤ a k) ∧ ‖a - n‖ < δ ∧ IsForwardResponseSolution F a x ∧
            0 ≤ t ∧ ε ≤ ‖x t - n‖)) ∧
    (θ s₁ = v₀ / p₁ ∧
      J s₁ = !![-v₀ / τw, 0; 0, -(p₂ / p₁) * v₀ / τw] ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((J s₁).map (algebraMap ℝ ℂ)) ↔
        z = ((-v₀ / τw : ℝ) : ℂ) ∨ z = ((-(p₂ / p₁) * v₀ / τw : ℝ) : ℂ)) ∧
      -v₀ / τw < 0 ∧ -(p₂ / p₁) * v₀ / τw < 0 ∧
      IsLocallyAsymptoticallyStable F s₁) ∧
    (θ s₂ = v₀ / p₂ ∧
      J s₂ = !![-(p₁ / p₂) * v₀ / τw, 0; 0, -v₀ / τw] ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((J s₂).map (algebraMap ℝ ℂ)) ↔
        z = ((-(p₁ / p₂) * v₀ / τw : ℝ) : ℂ) ∨ z = ((-v₀ / τw : ℝ) : ℂ)) ∧
      -(p₁ / p₂) * v₀ / τw < 0 ∧ -v₀ / τw < 0 ∧
      IsLocallyAsymptoticallyStable F s₂)

end WantedExt.Biology.BCMSelectivityWanted
