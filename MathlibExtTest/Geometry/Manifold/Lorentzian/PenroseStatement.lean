/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Causal
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import MathlibExt.Geometry.Manifold.Lorentzian.TrappedSurface
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The statement of Penrose's singularity theorem

`PenroseSingularityClaim` is the proposition of Penrose's 1965 singularity theorem,
stated with the definitions of this library. It is a definition of the claim, not a theorem: no
proof is given or assumed.

R. Penrose, *Gravitational collapse and space-time singularities*, Phys. Rev. Lett. 14 (1965)
57-59: a four-dimensional spacetime that satisfies the null convergence condition, has a
noncompact Cauchy hypersurface and contains a closed trapped surface is future null geodesically
incomplete. Modern statements: J. Senovilla and D. Garfinkle, *The 1965 Penrose singularity
theorem*, Class. Quantum Grav. 32 (2015), §4, Theorem 2 (arXiv:1410.5226); Witten,
arXiv:1901.03928, §5.6.

## Main definitions

* `PenroseSingularityClaim`: for every connected, Hausdorff, second countable smooth
  four-manifold `M` with a spacetime structure `S` satisfying the null convergence condition,
  every noncompact Cauchy hypersurface `C ⊆ M`, and every closed trapped surface `ι : N → M` from
  a nonempty compact Hausdorff smooth surface `N`, the spacetime is future null geodesically
  incomplete.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.Lorentzian.PenroseStatement

open _root_.Lorentzian

universe u v

/-- **Penrose's singularity theorem (statement).** Let $M$ be a connected, Hausdorff, second
countable smooth four-manifold and let $(g, \nabla, T)$ be a spacetime structure on $M$ (a smooth
Lorentzian metric, its Levi-Civita connection and a time orientation). Suppose that
$\operatorname{Ric}(k, k) \ge 0$ for every null vector $k$, that $M$ has a noncompact Cauchy
hypersurface $C$, and that $\iota : N \to M$ is a closed trapped surface, where $N$ is a nonempty
compact Hausdorff smooth surface without boundary. Then $M$ is future null geodesically
incomplete: some future-directed null vector is the initial velocity of no affinely parametrized
geodesic defined on $[0, \infty)$.
Source: Penrose, Phys. Rev. Lett. 14 (1965) 57; Senovilla-Garfinkle, arXiv:1410.5226, §4,
Theorem 2; Witten, arXiv:1901.03928, §5.6. -/
def PenroseSingularityClaim : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (S : Spacetime (𝓡 4) M), S.NullConvergence →
    ∀ C : Set M, S.IsCauchyHypersurface C → ¬ IsCompact C →
    ∀ (N : Type v) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
      [IsManifold (𝓡 2) ∞ N] [T2Space N] [CompactSpace N] [Nonempty N] (ι : N → M),
      S.IsClosedTrappedSurface (𝓡 2) ι →
    S.IsFutureNullGeodesicallyIncomplete

end MathlibExtTest.Geometry.Manifold.Lorentzian.PenroseStatement
