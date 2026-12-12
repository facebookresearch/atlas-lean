/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Path

/-! # Friedman–Schleich–Witt topological censorship

Asymptotic flatness is a conformal completion in coordinates: an open set `W ⊆ ℝ⁴` with a
smooth Lorentzian metric `ḡ` and a conformal factor `Ω` such that the physical spacetime is
`M = {Ω > 0}` with metric `g = Ω⁻² ḡ`, and null infinity is `𝓘 = {Ω = 0}` with `dΩ ≠ 0`,
split into `𝓘⁺` and `𝓘⁻`. The completed spacetime is `M̄ = {Ω ≥ 0} ∩ W`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The completed spacetime `M̄ = {x ∈ W | Ω x ≥ 0}` of a conformal completion. -/
def bhConformalClosure (W : Set (Fin 4 → ℝ)) (Ω : (Fin 4 → ℝ) → ℝ) : Set (Fin 4 → ℝ) :=
  {x | x ∈ W ∧ 0 ≤ Ω x}

/-- `J` (with covariant derivative `J'`) is a Jacobi field along the geodesic `γ` with velocity
`v` on `s`: `dJⁱ/dt = J'ⁱ - Γⁱⱼₖ vʲ Jᵏ` (so `D J = J'`) and
`dJ'ⁱ/dt = -Γⁱⱼₖ vʲ J'ᵏ - Rⁱⱼₖₗ vʲ Jᵏ vˡ` (so `D J' = -R(J, v) v`). -/
def bhIsJacobiFieldOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (γ v J J' : ℝ → Fin 4 → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt J
      (fun i => J' t i - ∑ j, ∑ k, coordChristoffel g (γ t) i j k * v t j * J t k) s t ∧
    HasDerivWithinAt J' (fun i => -∑ j, ∑ k, coordChristoffel g (γ t) i j k * v t j * J' t k -
      ∑ j, ∑ k, ∑ l, coordRiemann g (γ t) i j k l * v t j * J t k * v t l) s t

/-- **Topological censorship (Friedman–Schleich–Witt 1993; Galloway 1995).** Let
`(W, ḡ, Ω)` be a conformal completion with physical spacetime `M = {Ω > 0}`, metric
`g = Ω⁻² ḡ`, and null infinity `𝓘 = 𝓘⁺ ∪ 𝓘⁻ = {Ω = 0}` (`dΩ ≠ 0` there), time-oriented by `τ`.
Assume `(M, g)` is globally hyperbolic, `𝓘` has a simply connected neighbourhood `U` in
`M̄ = M ∪ 𝓘`, and every complete null geodesic of `(M, g)` contains a pair of conjugate points
(as follows from the averaged null energy condition and the null generic condition). Then every
causal curve in `M̄` from `𝓘⁻` to `𝓘⁺` (a path in `M̄` whose interior is a future causal `C¹`
curve in `M`) is homotopic with endpoints fixed to a path in `U`, and the domain of outer
communications `D = I⁻(𝓘⁺) ∩ I⁺(𝓘⁻)` is simply connected.

Sources: J. L. Friedman, K. Schleich and D. M. Witt, Topological censorship, Phys. Rev. Lett. 71
(1993), 1486–1489, erratum 75 (1995), 1872; G. J. Galloway, On the topology of the domain of
outer communication, Class. Quantum Grav. 12 (1995), L99. -/
public theorem_wanted topological_censorship
    (W : Set (Fin 4 → ℝ)) (gbar : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (Ω : (Fin 4 → ℝ) → ℝ) (τ : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hg : bhIsSmoothLorentzianOn gbar W) (hΩ : ContDiffOn ℝ ∞ Ω W)
    (hτ : ∀ x ∈ W, bhMetricPair (gbar x) (τ x) (τ x) < 0)
    (Iplus Iminus : Set (Fin 4 → ℝ))
    (hscri : {x ∈ W | Ω x = 0} = Iplus ∪ Iminus) (hdisj : Disjoint Iplus Iminus)
    (hdΩ : ∀ x ∈ W, Ω x = 0 → bhGrad Ω x ≠ 0)
    (hGH : ∃ S, bhIsCauchySurfaceIn (fun x => (Ω x ^ 2)⁻¹ • gbar x) τ {x ∈ W | 0 < Ω x} S)
    (U : Set (Fin 4 → ℝ)) (hUo : ∃ O, IsOpen O ∧ U = O ∩ bhConformalClosure W Ω)
    (hUscri : {x ∈ W | Ω x = 0} ⊆ U) (hUsc : SimplyConnectedSpace U)
    (hconj : ∀ γ v : ℝ → Fin 4 → ℝ, (∀ t, γ t ∈ {x ∈ W | 0 < Ω x}) →
      bhIsGeodesicOn (fun x => (Ω x ^ 2)⁻¹ • gbar x) γ v univ → v 0 ≠ 0 →
      bhMetricPair (gbar (γ 0)) (v 0) (v 0) = 0 →
      ∃ (J J' : ℝ → Fin 4 → ℝ) (t₁ t₂ : ℝ), t₁ < t₂ ∧
        bhIsJacobiFieldOn (fun x => (Ω x ^ 2)⁻¹ • gbar x) γ v J J' univ ∧
        J t₁ = 0 ∧ J t₂ = 0 ∧ ∃ t ∈ Ioo t₁ t₂, J t ≠ 0) :
    let Mbar := bhConformalClosure W Ω
    (∀ (a b : Mbar) (p : Path a b), (a : Fin 4 → ℝ) ∈ Iminus → (b : Fin 4 → ℝ) ∈ Iplus →
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < Ω (p.extend t : Fin 4 → ℝ)) →
      bhIsFutureCausalCurveOn gbar τ (fun t => (p.extend t : Fin 4 → ℝ)) (Ioo 0 1) →
      ∃ p' : Path a b, (∀ t, (p' t : Fin 4 → ℝ) ∈ U) ∧ p.Homotopic p') ∧
    let D := bhChronoPast gbar τ Mbar Iplus ∩ bhChronoFuture gbar τ Mbar Iminus ∩ {x | 0 < Ω x}
    D.Nonempty → SimplyConnectedSpace ↥D

end WantedExt.Physics.BlackHoles
