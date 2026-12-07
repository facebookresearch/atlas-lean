/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ImitationEnvironmentDynamics
public import Mathlib.Analysis.ODE.Basic

/-!
# Periodic orbits in imitation–environment coevolutionary dynamics

Theorem 2 and Corollaries 1 and 2 of Liu, Cao and Wu for the dynamics of
`Domains.Biology.Ecology.ImitationEnvironmentDynamics`,

  `ẋ = x (1 - x) (g(β (π_C - π_D)) - g(β (π_D - π_C)))`,  `ṅ = ε n (1 - n) (-1 + (1 + θ) x)`.

Liu, Cao and Wu treat the edges of the square `[0, 1]²` as a heteroclinic cycle through the four
corners, `(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)`. With `Δ(u) = g(β u) - g(-β u)`, they show
from its characteristic matrix (Appendix B) that the cycle is repelling when
`Δ(S₀ - P₀) Δ(T₁ - R₁) > Δ(S₁ - P₁) Δ(T₀ - R₀)` and asymptotically stable when the reverse holds.
With their Theorem 1 and the Poincaré–Bendixson theorem they obtain a periodic orbit under each set
of conditions (Theorem 2 and Corollary 2). The proof of Theorem 2 selects an interior solution whose
ω-limit set contains no rest point, giving one periodic orbit. Corollaries 1 and 2 call the orbits
stable and unstable limit cycles, but Definition 3 requires a limit cycle to be isolated; the
proofs cited here do not establish isolation. None of this is proved here.

## Implementation notes

* Liu, Cao and Wu's proof combines the local stability of the interior equilibrium
  (`Domains.Biology.Ecology.ImitationEnvironmentDynamics.Game.local_stability`), the stability of
  the heteroclinic cycle from the characteristic matrix of its saddles (their Appendix B) and the
  Poincaré–Bendixson theorem. The last is
  `MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.poincare_bendixson`, on
  `EuclideanSpace ℝ (Fin 2)`. The stability of the heteroclinic cycle is not formalized.
* The statement asserts existence of periodic orbits, not their stability or isolation. Liu, Cao
  and Wu call an isolated closed orbit a limit cycle (Definition 3); their proofs of Corollaries 1
  and 2 (Appendices D and E) find a periodic orbit in an annulus that orbits enter and do not leave,
  or leave and do not enter, and do not show that it is isolated.
* As in `local_stability`, the statement assumes `β > 0` and `g'(0) > 0`.
* Equation numbers are those printed in arXiv:2210.10552v1.

## References

* Y. Liu, L. Cao and B. Wu, "General non-linear imitation leads to limit cycles in
  eco-evolutionary dynamics", Chaos, Solitons & Fractals 165 (2022), 112817; numbering of
  arXiv:2210.10552v1, the version read: Section 3.2, Theorem 2, Definition 3, Corollaries 1 and 2
  and Eqs. (7)–(10); Appendices B–E.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.ImitationEnvironmentDynamicsWanted

open Domains.Biology.Ecology.ImitationEnvironmentDynamics

/-- **Periodic orbits in imitation–environment coevolutionary dynamics.** Let `G` be a game in
which cooperation dominates in the depleted environment and defection in the replete one,
`R₀ > T₀`, `S₀ > P₀`, `R₁ < T₁` and `S₁ < P₁`; let `g : ℝ → ℝ` be strictly increasing and
continuously differentiable with `g'(0) > 0`, and let `β, ε, θ > 0`. Write
`Δ(u) = g(β u) - g(β (-u))` and `Q = (0, 1)²`, and consider the dynamics `field G g β ε θ`.

1. If `(S₀ - P₀)/(R₀ - T₀) < (P₁ - S₁)/(T₁ - R₁)` and
   `Δ(S₁ - P₁) Δ(T₀ - R₀) < Δ(S₀ - P₀) Δ(T₁ - R₁)`, there is a nonconstant periodic solution
   with values in `Q`.
2. If `(P₁ - S₁)/(T₁ - R₁) < (S₀ - P₀)/(R₀ - T₀)` and
   `Δ(S₀ - P₀) Δ(T₁ - R₁) < Δ(S₁ - P₁) Δ(T₀ - R₀)`, there is a nonconstant periodic solution
   with values in `Q`.

Liu, Cao and Wu's version assumes `g` is positive, strictly increasing and continuously
differentiable, with values in `[0, 1]`, and `β ≥ 0`. Theorem 2 and Corollary 2 assert existence
of a periodic orbit under the conditions of 1 and 2, respectively. Corollaries 1 and 2 call those
orbits stable and unstable limit cycles (Eqs. (7)–(10)); Definition 3 requires a limit cycle to be
isolated, which their proofs of the corollaries do not establish.

Source: Y. Liu, L. Cao and B. Wu, "General non-linear imitation leads to limit cycles in
eco-evolutionary dynamics", Chaos, Solitons & Fractals 165 (2022), 112817, numbering of
arXiv:2210.10552v1 (the version read): Section 3.2, Theorem 2, Corollaries 1 and 2 and
Eqs. (7)–(10), and Appendices B–E. -/
public theorem_wanted periodic_orbits {G : Game} (hG : G.IsDominanceReversal) {g : ℝ → ℝ}
    (hg : StrictMono g) (hgC : ContDiff ℝ 1 g) (hg0 : 0 < deriv g 0) {β ε θ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hθ : 0 < θ) :
    ((G.S₀ - G.P₀) / (G.R₀ - G.T₀) < (G.P₁ - G.S₁) / (G.T₁ - G.R₁) →
      (g (β * (G.S₁ - G.P₁)) - g (β * (G.P₁ - G.S₁))) *
          (g (β * (G.T₀ - G.R₀)) - g (β * (G.R₀ - G.T₀))) <
        (g (β * (G.S₀ - G.P₀)) - g (β * (G.P₀ - G.S₀))) *
          (g (β * (G.T₁ - G.R₁)) - g (β * (G.R₁ - G.T₁))) →
      (∃ T : ℝ, 0 < T ∧ ∃ p : ℝ → Fin 2 → ℝ, IsIntegralCurve p (fun _ => G.field g β ε θ) ∧
        (∀ t, p (t + T) = p t) ∧ G.field g β ε θ (p 0) ≠ 0 ∧
        ∀ t, p t ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1)) ∧
    ((G.P₁ - G.S₁) / (G.T₁ - G.R₁) < (G.S₀ - G.P₀) / (G.R₀ - G.T₀) →
      (g (β * (G.S₀ - G.P₀)) - g (β * (G.P₀ - G.S₀))) *
          (g (β * (G.T₁ - G.R₁)) - g (β * (G.R₁ - G.T₁))) <
        (g (β * (G.S₁ - G.P₁)) - g (β * (G.P₁ - G.S₁))) *
          (g (β * (G.T₀ - G.R₀)) - g (β * (G.R₀ - G.T₀))) →
      (∃ T : ℝ, 0 < T ∧ ∃ p : ℝ → Fin 2 → ℝ, IsIntegralCurve p (fun _ => G.field g β ε θ) ∧
        (∀ t, p (t + T) = p t) ∧ G.field g β ε θ (p 0) ≠ 0 ∧
        ∀ t, p t ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1))

end WantedExt.Biology.Ecology.ImitationEnvironmentDynamicsWanted
