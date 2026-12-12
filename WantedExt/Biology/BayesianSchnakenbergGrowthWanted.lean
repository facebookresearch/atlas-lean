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

/-! # Existence, uniqueness of terminal observations, and PDE forward estimates -/

@[expose] public section

namespace Biology.BayesianSchnakenbergGrowth

open MeasureTheory Metric
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

/-- Assume dimension one or two, a simply connected bounded Lipschitz reference domain, positive
horizon and terminal scale, positive rates `a,b`, diffusivity ratio `d` and reaction scale `γ`,
and measurable nonnegative bounded initial concentrations on the domain. There exists a forward
map `G`: for each represented physical profile a solution exists, and all such solutions have
the same two terminal `L²` fields, independent of the coordinate representing that profile.
For this same map the output norm is at most `exp (ε ‖q‖² + M)` for every `ε > 0` and some
uniform `M`, and the map is Lipschitz on each bounded coordinate ball. The input norm is the
uniform norm on continuous log-rate coordinates; the profiles are `C¹` up to both endpoints.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Proposition 2 and equations
(3)–(4). The bounded Lipschitz geometry and endpoint regularity specify the scope here. The
paper gives growth estimates for the physical growth, not in these particular coordinates.
-/
theorem_wanted terminalPattern_forwardBounds {m : ℕ} (hm : m = 1 ∨ m = 2)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hs : IsSimplyConnected Ω) {T R a b d γ : ℝ} (hT : 0 < T) (hR : 0 < R)
    (ha : 0 < a) (hbr : 0 < b) (hd : 0 < d) (hγ : 0 < γ)
    {u₀ v₀ : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Measurable u₀) (hv : Measurable v₀)
    (hinit : ∃ L : ℝ, ∀ x ∈ Ω, u₀ x ∈ Set.Icc 0 L ∧ v₀ x ∈ Set.Icc 0 L) :
    ∃ G : C(unitInterval, ℝ) → Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω),
      IsTerminalPattern Ω T R a b d γ u₀ v₀ G ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p, ‖G p‖ ≤ Real.exp (ε * ‖p‖ ^ 2 + M)) ∧
      ∀ r : ℝ, 0 < r → ∃ K, LipschitzOnWith K G (ball 0 r)

end Biology.BayesianSchnakenbergGrowth
