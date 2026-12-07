/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Basic

/-!
# Geodesics of a spacetime and null geodesic incompleteness

For a spacetime `S` (a Lorentzian metric `g` with its Levi-Civita connection `∇` and a time
orientation) we define a within-set predicate on curves in `TM` and use it to define future null
geodesic incompleteness on the nonnegative half-line. References: O'Neill, *Semi-Riemannian
Geometry With Applications to Relativity* (geodesics); Witten, arXiv:1901.03928, §4.4 (geodesic
completeness in Lorentz signature) and §5.6 (null geodesic incompleteness in Penrose's theorem).

## Main definitions

* `Lorentzian.Spacetime.IsGeodesicVelocityCurveOn S u s`: the two weak derivative conditions on
  `u : ℝ → TM` within `s`. At an isolated point of `s` they impose no restriction on `u`.
* `Lorentzian.Spacetime.IsFutureNullGeodesicallyIncomplete S`: some future-directed null vector
  `v ∈ T_pM` is the initial velocity of no affinely parametrized geodesic defined for all
  parameters `t ≥ 0`.

## Implementation notes

On a nondegenerate parameter interval the geodesic equation `∇_{γ'} γ' = 0` can be written in
the weak form used by `MathlibExt.Geometry.Manifold.Riemannian.GeodesicFlow`: for every vector
field `W` differentiable at
`γ(t)`, `d/dt g(γ'(t), W(γ(t))) = g(γ'(t), ∇_{γ'(t)} W)`. By metric compatibility the left side is
`g(∇_{γ'} γ', W) + g(γ', ∇_{γ'} W)`, and the values `W(γ(t))` exhaust `T_{γ(t)}M`, so by
nondegeneracy of `g` the condition says `∇_{γ'} γ' = 0`. In a chart the condition forces the
velocity to be differentiable (lowering an index with the invertible smooth matrix of `g`). This
classical equivalence on intervals is not proved here. The Lean predicate takes derivatives
within `s`. Such derivatives are unique on a nondegenerate interval (`UniqueDiffOn ℝ s`), including
at its endpoints, where the derivatives are one-sided. At an isolated point of `s`, by contrast,
every proposed derivative works. The half-line `[0, ∞)` used below has no isolated points.

Incompleteness is stated through initial data rather than maximal domains: `M` is future null
geodesically complete when every future-directed null vector is the initial velocity of a geodesic
defined on `[0, ∞)`. By local existence and uniqueness of geodesics (standard ODE theory, not
formalized here), this is equivalent to every maximal future-directed null geodesic being defined
for all nonnegative values of its affine parameter.
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M)

/-- **Geodesic velocity curves.** Let $(M, g)$ be a spacetime with Levi-Civita connection
$\nabla$ and let $s \subseteq \mathbb{R}$. A curve $u : \mathbb{R} \to TM$, with base curve
$\gamma$ ($\gamma(t)$ the base point of $u(t)$), is a geodesic velocity curve on $s$ when for
every $t \in s$: $\gamma$ has derivative $u(t)$ at $t$ within $s$; and for every vector field
$W$ on $M$ differentiable at $\gamma(t)$, the function $r \mapsto g(u(r), W(\gamma(r)))$ has
derivative $g(u(t), \nabla_{u(t)} W)$ at $t$ within $s$. These are derivative conditions within
$s$: they constrain the velocity on nondegenerate intervals, including one-sided derivatives at
endpoints, but impose no restriction at an isolated parameter. In particular, every $u$ satisfies
the predicate on a singleton.
Source: O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (geodesics). -/
structure IsGeodesicVelocityCurveOn (u : ℝ → TangentBundle I M) (s : Set ℝ) : Prop where
  /-- Velocity link: the base curve has derivative `(u t).snd` at `t`, within `s`. -/
  hasMFDerivWithinAt_proj : ∀ t ∈ s, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun r ↦ (u r).proj) s t
    (ContinuousLinearMap.toSpanSingleton ℝ (u t).snd)
  /-- Geodesic equation, weak form, with derivatives within `s`. -/
  hasDerivWithinAt_g : ∀ t ∈ s, ∀ W : Π x : M, TangentSpace I x, MDiffAt (T% W) (u t).proj →
    HasDerivWithinAt (fun r ↦ S.g (u r).proj (u r).snd (W (u r).proj))
      (S.g (u t).proj (u t).snd (S.connection W (u t).proj (u t).snd)) s t

/-- **Future null geodesic incompleteness.** A spacetime $(M, g)$ is future null geodesically
incomplete when there are a point $p \in M$ and a future-directed null vector $v \in T_pM$ such
that no affinely parametrized geodesic $\gamma$ defined for all parameters $t \ge 0$ has
$\gamma(0) = p$ and $\gamma'(0) = v$; that is, no geodesic velocity curve $u$ on $[0, \infty)$
has base point $p$ and velocity $v$ at $0$.
Source: Witten, arXiv:1901.03928, §4.4 and §5.6 ("at least one null geodesic in M cannot be
continued in the future to an arbitrarily large value of its affine parameter"). -/
def IsFutureNullGeodesicallyIncomplete : Prop :=
  ∃ (p : M) (v : TangentSpace I p), S.IsFutureNull p v ∧
    ¬ ∃ u : ℝ → TangentBundle I M, u 0 = ⟨p, v⟩ ∧ S.IsGeodesicVelocityCurveOn u (Ici 0)

end Spacetime

end Lorentzian
