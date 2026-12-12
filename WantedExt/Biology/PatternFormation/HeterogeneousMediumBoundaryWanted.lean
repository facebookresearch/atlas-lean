/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.HeterogeneousMediumBoundary

/-!
# The slender-layer reduction to mixed boundary conditions

The page's claim: in the limit of a slender exterior layer and fast exterior relaxation of the
activator, the steady states of the heterogeneous two-species problem on `Ω̃` are, to leading
order, the steady states of the homogeneous problem on `Ω` with the mixed boundary conditions
`u = R` and `∇v · n = 0`.

The statement below is that claim in the limit form: along a sequence of exterior layers whose
thickness tends to `0` and relaxation rates with `√ρ η → ∞` — the page's `ρ^{1/2} ≫ 1/η ≫ 1` —
steady states of the heterogeneous problems that converge uniformly on `Ω` converge to a
steady state of the reduced problem. The source derives the reduction by a formal asymptotic
expansion in the layer, so this is the conclusion it reaches, stated as a theorem about the
limit rather than as an asymptotic expansion.

## References

* A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, "Isolating Patterns in Open
  Reaction–Diffusion Systems", *Bulletin of Mathematical Biology* 83 (2021), 82,
  <https://doi.org/10.1007/s11538-021-00913-4>, Section 2.1, equations (1)–(12), and
  Section 2.2.
-/

open Filter MeasureTheory Real Set
open scoped Topology

open Domains.Biology.PatternFormation.HeterogeneousMediumBoundary
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

@[expose] public section

namespace WantedExt.Biology.PatternFormation.HeterogeneousMediumBoundaryWanted

/-- **The slender-layer reduction.** Let `Ω` be a smooth bounded planar domain and let `Ω̃ₙ` be
larger domains whose exterior layer `Ω̃ₙ \ Ω` has thickness at most `ηₙ`, with `ηₙ → 0` and
`√ρₙ ηₙ → ∞`. If `(uₙ, vₙ)` are steady states of the heterogeneous problems with relaxation
rates `ρₙ` that converge uniformly on `Ω` to a pair of limits, then that pair is a steady
state of the reduced problem on `Ω`: the Dirichlet condition `u = R` and the no-flux
condition `∇v · n = 0` replace the heterogeneity.

The source reaches this conclusion by a formal asymptotic expansion in the layer, with the
exterior inhibitor kinetics slow compared with transverse diffusion (`η² / D ≪ T_{g₂}`), which
the hypothesis `hslow` records.

Source: A. L. Krause, V. Klika, P. K. Maini, D. Headon and E. A. Gaffney, "Isolating Patterns
in Open Reaction–Diffusion Systems", *Bulletin of Mathematical Biology* 83 (2021), 82,
https://doi.org/10.1007/s11538-021-00913-4, Section 2.1, equations (1)–(12), and Section 2.2
(the reduction to mixed boundary conditions). -/
theorem_wanted isReducedSteadyState_of_slender_layer
    {f g g₂ : ℝ → ℝ → ℝ} {D R T : ℝ} {Ω : Set (E 2)} {Ωt : ℕ → Set (E 2)} {ρ η : ℕ → ℝ}
    {u v : ℕ → E 2 → ℝ} {uLim vLim : E 2 → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hD : 1 < D) (hT : 0 < T)
    (hsub : ∀ n, Ω ⊆ Ωt n) (hsmooth : ∀ n, IsSmoothBoundedDomain (Ωt n))
    (hthick : ∀ n, ∀ x ∈ Ωt n, x ∉ Ω → Metric.infDist x Ω ≤ η n)
    (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0))
    (hρ : ∀ n, 0 < ρ n) (hρη : Tendsto (fun n => √(ρ n) * η n) atTop atTop)
    (hslow : ∀ n, η n ^ 2 / D ≤ T)
    (hsol : ∀ n, IsHeterogeneousSteadyState f g g₂ D R (ρ n) Ω (Ωt n) (u n) (v n))
    (hu : TendstoUniformlyOn u uLim atTop Ω) (hv : TendstoUniformlyOn v vLim atTop Ω) :
    IsReducedSteadyState f g D R Ω uLim vLim

end WantedExt.Biology.PatternFormation.HeterogeneousMediumBoundaryWanted
