/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Topology.Connected.Basic

/-! # Israel–Bunting–Masood-ul-Alam static black hole uniqueness

A static vacuum black hole exterior is modelled on the closure of an exterior domain `Ω ⊆ ℝ³`
(open, connected, with compact complement) carrying a Riemannian metric `γ` and a lapse `V`, so
that `g = -V² dt² + γ` is Ricci-flat. The Schwarzschild comparison slice is written in isotropic
coordinates, where it is smooth up to the horizon `|y| = m/2`.
-/

@[expose] public section

open Set Filter Topology Asymptotics Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The time-symmetric Schwarzschild slice of mass `m` in isotropic coordinates `y ∈ ℝ³`:
`γ_S = (1 + m/(2|y|))⁴ δ`, isometric to `(1 - 2m/r)⁻¹ dr² + r² dΩ²` with
`r = |y| (1 + m/(2|y|))²`. -/
def bhIsotropicSchwarzschildSlice (m : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + m / (2 * bhEuclidRadius y)) ^ 4 • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- The Schwarzschild lapse in isotropic coordinates,
`V_S = (1 - m/(2|y|)) / (1 + m/(2|y|))`, equal to `√(1 - 2m/r)`. -/
def bhIsotropicSchwarzschildLapse (m : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (1 - m / (2 * bhEuclidRadius y)) / (1 + m / (2 * bhEuclidRadius y))

/-- **Israel–Bunting–Masood-ul-Alam theorem (Israel 1967; Bunting–Masood-ul-Alam 1987).** Let
`Ω ⊆ ℝ³` be open and connected with compact complement, and let `γ` (Riemannian) and `V` be
smooth on an open neighbourhood `O` of `closure Ω`, satisfying the static vacuum equations
`Δ_γ V = 0`, `Ric(γ) = V⁻¹ ∇²V` on `Ω` (equivalently `-V² dt² + γ` is Ricci-flat), with `V > 0`
on `Ω`, `V = 0` and `dV ≠ 0` on the horizon `∂Ω` (non-degeneracy), and asymptotically flat with
mass `m`: `γᵢⱼ - δᵢⱼ = O(|x|⁻¹)`, `∂γ = O(|x|⁻²)`, `∂²γ = O(|x|⁻³)`,
`V - (1 - m/|x|) = O(|x|⁻²)`, `∂(V - (1 - m/|x|)) = O(|x|⁻³)`,
`∂²(V - (1 - m/|x|)) = O(|x|⁻⁴)`. Then `m > 0`, the horizon `∂Ω` is connected, and
`(closure Ω, γ, V)` is isometric to the exterior Schwarzschild slice: a smooth bijection `Φ` from
`closure Ω` onto `{m/2 ≤ |y|}` pulls back `γ_S = (1 + m/(2|y|))⁴ δ` to `γ` and
`V_S = (1 - m/(2|y|))/(1 + m/(2|y|))` to `V`. Hence the static domain of outer communications is
the exterior Schwarzschild region, and static vacuum multi-black-holes do not exist.

Sources: W. Israel, Event horizons in static vacuum space-times, Phys. Rev. 164 (1967),
1776–1779; G. L. Bunting and A. K. M. Masood-ul-Alam, Nonexistence of multiple black holes in
asymptotically Euclidean static vacuum space-time, Gen. Relativ. Gravit. 19 (1987), 147–154;
P. T. Chruściel, J. Lopes Costa and M. Heusler, Living Rev. Relativ. 15 (2012), 7. -/
public theorem_wanted israel_static_black_hole_uniqueness
    (Ω O : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hcomp : IsCompact Ωᶜ)
    (hhor : (frontier Ω).Nonempty)
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (γ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (V : (Fin 3 → ℝ) → ℝ) (m : ℝ)
    (hγ : bhIsSmoothRiemannianOn γ O) (hV : ContDiffOn ℝ ∞ V O)
    (hVpos : ∀ x ∈ Ω, 0 < V x) (hVhor : ∀ x ∈ frontier Ω, V x = 0 ∧ bhGrad V x ≠ 0)
    (hharm : ∀ x ∈ Ω, bhWaveOp γ V x = 0)
    (hstatic : ∀ x ∈ Ω, ∀ i j, bhCoordRicci γ x i j = (V x)⁻¹ * bhCoordHessian γ V x i j)
    (hAFγ : ∀ i j, (fun x => γ x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      =O[cocompact (Fin 3 → ℝ)] (fun x => (bhEuclidRadius x)⁻¹))
    (hAFγ' : ∀ i j k, (fun x => bhCoordPartial (fun z => γ z i j) x k)
      =O[cocompact (Fin 3 → ℝ)] (fun x => (bhEuclidRadius x ^ 2)⁻¹))
    (hAFγ'' : ∀ i j k l,
      (fun x => bhCoordPartial (fun w => bhCoordPartial (fun z => γ z i j) w k) x l)
      =O[cocompact (Fin 3 → ℝ)] (fun x => (bhEuclidRadius x ^ 3)⁻¹))
    (hAFV : (fun x => V x - (1 - m / bhEuclidRadius x))
      =O[cocompact (Fin 3 → ℝ)] (fun x => (bhEuclidRadius x ^ 2)⁻¹))
    (hAFV' : ∀ k, (fun x => bhCoordPartial (fun z => V z - (1 - m / bhEuclidRadius z)) x k)
      =O[cocompact (Fin 3 → ℝ)] (fun x => (bhEuclidRadius x ^ 3)⁻¹))
    (hAFV'' : ∀ k l, (fun x => bhCoordPartial
        (fun w => bhCoordPartial (fun z => V z - (1 - m / bhEuclidRadius z)) w k) x l)
      =O[cocompact (Fin 3 → ℝ)] (fun x => (bhEuclidRadius x ^ 4)⁻¹)) :
    0 < m ∧ IsConnected (frontier Ω) ∧
    ∃ Φ : (Fin 3 → ℝ) → Fin 3 → ℝ, ∃ O' : Set (Fin 3 → ℝ), IsOpen O' ∧ closure Ω ⊆ O' ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => Φ x i) O') ∧
      BijOn Φ (closure Ω) {y | m / 2 ≤ bhEuclidRadius y} ∧
      ∀ x ∈ closure Ω,
        γ x = (bhJacobian Φ x)ᵀ * bhIsotropicSchwarzschildSlice m (Φ x) * bhJacobian Φ x ∧
          V x = bhIsotropicSchwarzschildLapse m (Φ x)

end WantedExt.Physics.BlackHoles
