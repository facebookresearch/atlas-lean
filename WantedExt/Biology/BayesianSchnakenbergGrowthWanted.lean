/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.BayesianSchnakenbergGrowth
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Forward estimates for the growing-domain Schnakenberg inverse problem

The analytic obligation concerns the actual terminal pattern, not a free function unrelated to
the evolution. The probability law and posterior do not enter its hypotheses or its conclusion.
-/

@[expose] public section

namespace Biology.BayesianSchnakenbergGrowth

open MeasureTheory Metric

/-- Assume dimension one or two, an open bounded simply connected reference domain, positive
horizon and terminal scale, positive rates `a,b`, diffusivity ratio `d` and reaction scale `γ`,
and fixed measurable nonnegative bounded initial concentrations on the domain. For a map giving
both terminal concentrations of the zero-flux Schnakenberg system for each positive `C¹` growth
profile in the continuous log-rate parametrization with the specified endpoints, the norm of
the pattern is at most `exp (ε ‖q‖² + M)` for every `ε > 0` and some uniform `M`, and the map is
Lipschitz on every bounded parameter ball. The output uses the product of the two spatial `L²`
spaces and the input the uniform norm of the continuous log-rate coordinate.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse, *Bayesian Parameter Identification for
Turing Systems on Stationary and Evolving Domains* (2019), Proposition 2 and equations (3)–(4).
The paper states its estimates for the growth function, not in these particular coordinates.
-/
theorem_wanted terminalPattern_forwardBounds {m : ℕ} (hm : m = 1 ∨ m = 2)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : IsSimplyConnected Ω) {T R a b d γ : ℝ} (hT : 0 < T) (hR : 0 < R)
    (ha : 0 < a) (hbr : 0 < b) (hd : 0 < d) (hγ : 0 < γ)
    {u₀ v₀ : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Measurable u₀) (hv : Measurable v₀)
    (hinit : ∃ L : ℝ, ∀ x ∈ Ω, u₀ x ∈ Set.Icc 0 L ∧ v₀ x ∈ Set.Icc 0 L)
    {G : C(unitInterval, ℝ) → Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)}
    (hG : IsTerminalPattern Ω T R a b d γ u₀ v₀ G) :
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p, ‖G p‖ ≤ Real.exp (ε * ‖p‖ ^ 2 + M)) ∧
      ∀ r : ℝ, 0 < r → ∃ K, LipschitzOnWith K G (ball 0 r)

end Biology.BayesianSchnakenbergGrowth
