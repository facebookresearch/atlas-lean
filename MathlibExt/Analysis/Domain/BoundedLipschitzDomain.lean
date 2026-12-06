/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Bounded Lipschitz domains

`IsBoundedLipschitzDomain Ω`: a set `Ω` of a real inner product space is open and bounded and,
near each of its boundary points, is the region on one side of the graph of a Lipschitz function.
The definition is coordinate-free: the graph direction is a unit vector `ν`, and the Lipschitz
function is constant along `ν`, so it depends only on the component orthogonal to `ν`. For
`ℝ²`, `MathlibExt.Analysis.Domain.Boundary` states `MetaMathlibExt.HasLipschitzBoundary` with an
isometry and a Lipschitz function of one variable.

## References

* S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune response
  using a Fokker-Planck framework", arXiv:2209.03812 (2022), Section 3.2 (the state process is
  confined in a Lipschitz domain by a reflecting barrier), where bounded Lipschitz domains carry
  the Fokker–Planck control problem of
  `Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck`.
-/

open scoped NNReal RealInnerProductSpace

@[expose] public section

namespace MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-- **Bounded Lipschitz domain.** A set `Ω` of a real inner product space `V` is a bounded
Lipschitz domain if it is open and bounded, and every boundary point `x₀ ∈ frontier Ω` has a
radius `r > 0`, a unit vector `ν` and a Lipschitz function `γ : V → ℝ` that is constant along
`ν` (`γ (y + c • ν) = γ y` for every real `c`) with
`Ω ∩ B(x₀, r) = {y ∈ B(x₀, r) | γ y < ⟪y, ν⟫}`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2 (the process is
confined in a Lipschitz domain `Ω` by a reflecting barrier). -/
def IsBoundedLipschitzDomain {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Ω : Set V) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ r > 0, ∃ ν : V, ‖ν‖ = 1 ∧ ∃ K : ℝ≥0, ∃ γ : V → ℝ,
      LipschitzWith K γ ∧ (∀ (y : V) (c : ℝ), γ (y + c • ν) = γ y) ∧
        Ω ∩ Metric.ball x₀ r = {y | y ∈ Metric.ball x₀ r ∧ γ y < ⟪y, ν⟫}

end MathlibExt.Analysis.Domain.BoundedLipschitzDomain
