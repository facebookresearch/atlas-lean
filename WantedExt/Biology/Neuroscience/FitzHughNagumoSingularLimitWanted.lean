/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# FitzHugh–Nagumo travelling pulses: uniqueness of the singular wave speed, and canards

Wanted statements for the parts of Guckenheimer and Kuehn's singular-limit analysis that
`Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit` does not prove:

* the wave speed of a singular homoclinic orbit is the explicit `frontSpeed p`
  (`hasSingularHomoclinic_speed`), which with `singularHomoclinic_ends` gives the end points
  of the singular homoclinic curve (Proposition 7);
* the maximal canard of the two-slow/one-fast reduction (17) near the fold point
  `(x₁,₋, c(x₁,₋))` lies at `p = p₋ + O(ε)` (`canard_location`, Proposition 3), and the
  canard cycles born there are stable (`canard_cycles_stable`, Proposition 4).

## References

* J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
  singular limit*, Discrete Contin. Dyn. Syst. Ser. S 2 (2009), 851–872,
  <https://doi.org/10.3934/dcdss.2009.2.851>; preprint arXiv:1201.5901,
  <https://doi.org/10.48550/arXiv.1201.5901>, Sections 2.3 and 3.2.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Neuroscience.FitzHughNagumoSingularLimitWanted

open Filter Set Topology
open Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit

/-- The wave speed of a singular homoclinic orbit is the speed `frontSpeed p` of the explicit
front: a front of the fast subsystem from `C_l` to `C_r` in the plane `y = x₁*` has only that
speed. Together with `singularHomoclinic_ends` this says that the singular homoclinic curve for
positive wave speed is the graph of `frontSpeed` over `(p*, p₋)`, ending at `(p₋, s*)` and
`(p*, 0)` (Proposition 7 of the source). The source computes the curve numerically and does not
prove that the speed is unique. -/
public theorem_wanted hasSingularHomoclinic_speed {p s : ℝ} (h : HasSingularHomoclinic p s) :
    s = frontSpeed p

/-- The two-slow/one-fast reduction (17) of the source, after rescaling time by `s`:
`ε ẋ₁ = f(x₁) - y + p`, `ẏ = x₁ - y`, for the state `(x₁, y)`. Its critical curve is the
critical curve `y = c(x₁)` of (6); the branch `x₁ < x₁,₋` attracts and the middle branch
`x₁,₋ < x₁ < x₁,₊` repels. -/
def reducedField (ε p : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := ((f z.1 - z.2 + p) / ε, z.1 - z.2)

/-- A canard of (17) through the fold point `(x₁,₋, c(x₁,₋))`, of reach `δ` and tolerance `ρ`:
a solution on `[0, T]` that starts within `ρ` of the point of the attracting branch with
`x₁ = x₁,₋ - δ`, ends within `ρ` of the point of the repelling branch with `x₁ = x₁,₋ + δ`, and
stays within `ρ` of the critical curve over `[x₁,₋ - δ, x₁,₋ + δ]`; it follows the attracting
branch into the fold and then the repelling branch out of it. -/
def IsCanard (ε p δ ρ : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (reducedField ε p (γ t)) (Icc 0 T) t) ∧
    dist (γ 0) (xFoldMinus - δ, c p (xFoldMinus - δ)) ≤ ρ ∧
    dist (γ T) (xFoldMinus + δ, c p (xFoldMinus + δ)) ≤ ρ ∧
    ∀ t ∈ Icc 0 T, ∃ x ∈ Icc (xFoldMinus - δ) (xFoldMinus + δ), dist (γ t) (x, c p x) ≤ ρ

/-- **Proposition 3 of the source**, at the page's precision. Near the fold point
`(x₁,₋, c(x₁,₋))` of the reduction (17), the maximal canard lies on `p(ε) = p₋ + O(ε)`, with
`p₋ = x₁,₋ - f(x₁,₋) ≈ 0.0510636`: for every small reach `δ` there is `K` such that, for all
small `ε > 0`, canards of reach `δ` and tolerance `√ε` exist for some `p` within `K ε` of
`p₋`, and only for such `p`. The tolerance `√ε` exceeds the `O(ε^{2/3})` distance of the slow
manifolds from the critical curve near the fold, while following the repelling branch for a
fixed reach pins `p` to within an exponentially small distance of the maximal canard.

The source obtains the expansion `p(ε) = p₋ + 5ε/8 + O(ε^{3/2})` from Krupa and Szmolyan's
Theorem 3.1 after shifting the fold point to the origin (its Eq. (20)); the page states only the
order `O(ε)`. -/
public theorem_wanted canard_location :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ K > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ p, |p - pMinus| ≤ K * ε ∧ ∃ γ T, IsCanard ε p δ (√ε) γ T) ∧
      ∀ p, (∃ γ T, IsCanard ε p δ (√ε) γ T) → |p - pMinus| ≤ K * ε

/-- A nonconstant periodic solution of (17). -/
def IsPeriodicOrbit (ε p : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∀ t, HasDerivAt γ (reducedField ε p (γ t)) t) ∧ (∃ T > 0, Function.Periodic γ T) ∧
    ∃ t₁ t₂, γ t₁ ≠ γ t₂

/-- A forward solution of (17), defined for all `t ≥ 0`. -/
def IsForwardSolution (ε p : ℝ) (ζ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt ζ (reducedField ε p (ζ t)) (Ici 0) t

/-- The orbit of `γ` is orbitally asymptotically stable for (17): every point near it starts a
forward solution, and forward solutions starting near it stay near it and approach it. -/
def OrbitallyAsymptoticallyStable (ε p : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∃ r > 0, ∀ z, Metric.infDist z (range γ) < r →
      ∃ ζ, IsForwardSolution ε p ζ ∧ ζ 0 = z) ∧
    (∀ η > 0, ∃ θ > 0, ∀ ζ, IsForwardSolution ε p ζ → Metric.infDist (ζ 0) (range γ) < θ →
      ∀ t, 0 ≤ t → Metric.infDist (ζ t) (range γ) < η) ∧
    ∃ θ > 0, ∀ ζ, IsForwardSolution ε p ζ → Metric.infDist (ζ 0) (range γ) < θ →
      Tendsto (fun t => Metric.infDist (ζ t) (range γ)) atTop (𝓝 0)

/-- **Proposition 4 of the source.** The canard cycles of (17) born near the maximal canard
point are stable: for parameters `p` within `K ε` of `p₋` and all small `ε > 0`, every periodic
orbit of (17) that stays left of the second fold, `x₁ ≤ x₁,₊ - δ` (the small cycles of the Hopf
bifurcation near the fold and the canard cycles without head), is orbitally asymptotically
stable.

The source applies Krupa and Szmolyan's stability criterion for canard cycles to the shifted
system (20): the cycles are stable if the integral `R(h)` along the critical curve between its
left and middle branches is negative for every height `h` up to the second fold. It checks
`R(h) < 0` from a numerical plot (its Figure 4) and does not prove it. -/
public theorem_wanted canard_cycles_stable :
    ∀ δ > 0, ∀ K > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, |p - pMinus| ≤ K * ε →
      ∀ γ, IsPeriodicOrbit ε p γ → (∀ t, (γ t).1 ≤ xFoldPlus - δ) →
        OrbitallyAsymptoticallyStable ε p γ

end WantedExt.Biology.Neuroscience.FitzHughNagumoSingularLimitWanted
