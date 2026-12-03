/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Basic
public import Mathlib.Topology.Maps.Basic

/-!
# Spacelike surfaces and trapped surfaces

For a smooth map `ι : N → M` from a surface into a spacetime we define spacelike immersions,
future-directed null normals, null expansion and closed trapped surfaces. A closed trapped surface
has negative expansion in every future null normal direction at every point.

References: R. Penrose, *Gravitational collapse and space-time singularities*,
Phys. Rev. Lett. 14 (1965) 57; Witten, arXiv:1901.03928, §5.5; J. Senovilla and D. Garfinkle,
*The 1965 Penrose singularity theorem*, arXiv:1410.5226, §4.2;
G. Galloway and J. Senovilla, *Singularity theorems based on trapped submanifolds of arbitrary
co-dimension*, Class. Quantum Grav. 27 (2010), §2 (arXiv:1005.1249).

## Main definitions

* `Lorentzian.Spacetime.IsSpacelikeImmersion S ι`: `ι` is a smooth immersion whose induced
  metric is positive definite.
* `Lorentzian.Spacetime.IsNormalAt S ι y k`: `k ∈ T_{ι y}M` is `g`-orthogonal to `dι(T_yN)`.
* `Lorentzian.Spacetime.IsNormalExtension S ι y k K`: `K` is a vector field on `M`,
  differentiable at `ι y`, with `K(ι y) = k` and normal to the surface near `y`.
* `Lorentzian.Spacetime.IsInducedOrthonormalPair S ι y e₁ e₂`: `e₁, e₂ ∈ T_yN` are orthonormal for
  the induced metric.
* `Lorentzian.Spacetime.expansionOnPair S ι y K e₁ e₂`: the sum
  `g(∇_{dι e₁} K, dι e₁) + g(∇_{dι e₂} K, dι e₂)`. On a spacelike surface, if `K` is
  differentiable at `ι y` and normal along the surface near `y`, the sum over an induced
  orthonormal pair is the expansion at `y`.
* `Lorentzian.Spacetime.IsFutureTrappedAt S ι y`: the domain is two-dimensional and every
  future-directed null normal at `y` has negative expansion.
* `Lorentzian.Spacetime.IsClosedTrappedSurface S ι`: `N` is a nonempty compact surface without
  boundary and `ι` is a spacelike embedding that is future trapped at every point.

## Implementation notes

Let `K` be a vector field differentiable at a point `p` of a spacelike surface `Σ` and normal
along `Σ` near `p`. Its expansion at `p` is the trace of `(X, Y) ↦ g(∇_X K, Y)` over `T_p Σ`:
`θ_K = Σ_a g(∇_{e_a} K, e_a)` for an orthonormal basis `e_a` of `T_p Σ`. Galloway-Senovilla, §2,
define the second fundamental form
along a normal `n` as `K_{AB}(n) = e_B^μ e_A^ν ∇_ν n_μ` and the expansion `θ(n) = γ^{AB} K_{AB}(n)`
as its trace; Witten, §5.4, eq. (5.9), defines the null expansion as the rate of change
`θ = Ȧ / A` of area along the null geodesics, and uses it for surfaces in §5.5 and §5.6.
Differentiating
`g(K, Y) = 0` along `Σ` gives `g(∇_X K, Y) = -g(K, ∇_X Y)`, which depends on `K` only through
its value at the point, so `θ_K` depends only on `k = K(ι y)`. This independence is not
formalized; the definition of trapping quantifies over every normal extension and every
orthonormal pair, and also asks for at least one of each and for at least one future null normal,
so the condition is never vacuous. In dimension four a spacelike surface has, at every point,
exactly two future-directed null normal directions, and `θ` scales positively with `k`, so the
condition says that both future null expansions are negative (Penrose's trapped surface).

An orthonormal pair is a basis of `T_yN` only when `N` is modelled on a two-dimensional space, so
`IsFutureTrappedAt` and `IsClosedTrappedSurface` require the model to be two-dimensional, and
`IsClosedTrappedSurface` also requires `N` to be compact, nonempty and boundaryless and `ι` to be a
topological embedding.

The sign convention avoids mean curvature vectors: with `θ` as above, the outgoing round sphere
of radius `r` in Minkowski space has `θ = 2 / r > 0`, the ingoing one `θ = -2 / r < 0`.
-/

@[expose] public section

open Bundle Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- **Spacelike immersions.** A map $\iota : N \to M$ into a spacetime is a spacelike immersion
when it is $C^\infty$, its differential $d\iota_y$ is injective at every $y \in N$, and the
induced metric is positive definite: $g(d\iota_y w, d\iota_y w) > 0$ for every nonzero
$w \in T_yN$.
Source: O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (spacelike
submanifolds). -/
def IsSpacelikeImmersion (ι : N → M) : Prop :=
  ContMDiff I' I ∞ ι ∧ (∀ y : N, Function.Injective (mfderiv I' I ι y)) ∧
    ∀ (y : N) (w : TangentSpace I' y), w ≠ 0 →
      0 < S.g (ι y) (mfderiv I' I ι y w) (mfderiv I' I ι y w)

/-- A vector `k ∈ T_{ι y}M` is *normal* to `ι` at `y` when `g(k, dι_y w) = 0` for every
`w ∈ T_yN`. -/
def IsNormalAt (ι : N → M) (y : N) (k : TangentSpace I (ι y)) : Prop :=
  ∀ w : TangentSpace I' y, S.g (ι y) k (mfderiv I' I ι y w) = 0

/-- **Normal extensions.** A vector field $K$ on $M$ is a normal extension of $k \in T_{\iota y}M$
when $K(\iota y) = k$, $K$ is differentiable at $\iota y$, and $K(\iota y')$ is normal to $\iota$
at $y'$ for every $y'$ in a neighborhood of $y$. -/
def IsNormalExtension (ι : N → M) (y : N) (k : TangentSpace I (ι y))
    (K : Π x : M, TangentSpace I x) : Prop :=
  K (ι y) = k ∧ MDiffAt (T% K) (ι y) ∧ ∀ᶠ y' in 𝓝 y, S.IsNormalAt I' ι y' (K (ι y'))

/-- Two vectors `e₁ e₂ ∈ T_yN` are *orthonormal for the induced metric* `h(a, b) =
g(dι_y a, dι_y b)` when `h(e₁, e₁) = h(e₂, e₂) = 1` and `h(e₁, e₂) = 0`. -/
def IsInducedOrthonormalPair (ι : N → M) (y : N) (e₁ e₂ : TangentSpace I' y) : Prop :=
  S.g (ι y) (mfderiv I' I ι y e₁) (mfderiv I' I ι y e₁) = 1 ∧
    S.g (ι y) (mfderiv I' I ι y e₂) (mfderiv I' I ι y e₂) = 1 ∧
      S.g (ι y) (mfderiv I' I ι y e₁) (mfderiv I' I ι y e₂) = 0

/-- **Expansion on a pair of tangent vectors.** For a map $\iota : N \to M$, a vector field $K$
on $M$ and $e_1, e_2 \in T_yN$, this is
$$g(\nabla_{d\iota e_1} K, d\iota e_1) + g(\nabla_{d\iota e_2} K, d\iota e_2).$$
Suppose $\iota$ immerses a spacelike surface, $K$ is differentiable at $\iota y$ and normal along
$\iota$ near $y$, and $e_1, e_2$ form an orthonormal basis for the induced metric. Then the sum is
the expansion of $K$ at $y$: the trace of $(X, Y) \mapsto g(\nabla_X K, Y)$ over the tangent plane.
Source: Galloway-Senovilla, arXiv:1005.1249, §2. -/
def expansionOnPair (ι : N → M) (y : N) (K : Π x : M, TangentSpace I x)
    (e₁ e₂ : TangentSpace I' y) : ℝ :=
  S.g (ι y) (S.connection K (ι y) (mfderiv I' I ι y e₁)) (mfderiv I' I ι y e₁) +
    S.g (ι y) (S.connection K (ι y) (mfderiv I' I ι y e₂)) (mfderiv I' I ι y e₂)

/-- **Future trapped at a point.** A map $\iota : N \to M$ is future trapped at $y \in N$ when
$N$ is modelled on a two-dimensional space, $\iota$ has a future-directed null normal at $y$, and
for every future-directed null vector $k \in T_{\iota y}M$ normal to $\iota$ at $y$: $k$ has a
normal extension, $T_yN$ has an orthonormal pair for the induced metric, and for every normal
extension $K$ of $k$ and every such orthonormal pair $e_1, e_2$ the null expansion is negative,
$g(\nabla_{d\iota e_1} K, d\iota e_1) + g(\nabla_{d\iota e_2} K, d\iota e_2) < 0$.
Source: Witten, arXiv:1901.03928, §5.5 ("the expansion of each family of orthogonal
future-going null geodesics is everywhere negative"); Galloway-Senovilla, arXiv:1005.1249, §2. -/
def IsFutureTrappedAt (ι : N → M) (y : N) : Prop :=
  Module.finrank ℝ E' = 2 ∧
    (∃ k : TangentSpace I (ι y), S.IsFutureNull (ι y) k ∧ S.IsNormalAt I' ι y k) ∧
    ∀ k : TangentSpace I (ι y), S.IsFutureNull (ι y) k → S.IsNormalAt I' ι y k →
      (∃ K : Π x : M, TangentSpace I x, S.IsNormalExtension I' ι y k K) ∧
      (∃ e₁ e₂ : TangentSpace I' y, S.IsInducedOrthonormalPair I' ι y e₁ e₂) ∧
      ∀ K : Π x : M, TangentSpace I x, S.IsNormalExtension I' ι y k K →
        ∀ e₁ e₂ : TangentSpace I' y, S.IsInducedOrthonormalPair I' ι y e₁ e₂ →
          S.expansionOnPair I' ι y K e₁ e₂ < 0

/-- **Closed trapped surfaces.** A map $\iota : N \to M$ into a spacetime is a closed trapped
surface when $N$ is a nonempty compact manifold without boundary modelled on a two-dimensional
space, $\iota$ is a spacelike immersion and a topological embedding, and at every point it is
future trapped: a future-directed null normal exists, and the expansion is negative in every
future null normal direction (both such directions in four-dimensional spacetime).
Source: Penrose, Phys. Rev. Lett. 14 (1965) 57; Witten, arXiv:1901.03928, §5.5;
Senovilla-Garfinkle, arXiv:1410.5226, §4.2. -/
def IsClosedTrappedSurface (ι : N → M) : Prop :=
  Module.finrank ℝ E' = 2 ∧ I'.Boundaryless ∧ CompactSpace N ∧ Nonempty N ∧
    S.IsSpacelikeImmersion I' ι ∧ Topology.IsEmbedding ι ∧ ∀ y : N, S.IsFutureTrappedAt I' ι y

end Spacetime

end Lorentzian
