/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.FaryMilnorShared
public import Mathlib

@[expose] public section

namespace WantedExt.Geometry.SurfaceTangentPlaneWanted

/-!
# Tangent plane of a smooth embedded surface

The linear tangent plane of a smooth embedded surface `S ⊆ ℝ³` at `p ∈ S` is
the set of velocities at `p` of smooth paths in `S` through `p`. In any smooth
regular chart `s` with `s (u₀, v₀) = p`, it is the span of the partial
derivatives `s_u` and `s_v` at `(u₀, v₀)` — a two-dimensional vector space —
whose affine translate through `p` is the affine tangent plane.

Mathlib has `deriv`, `ContDiffOn`, `LinearIndependent` and `Module.finrank`,
but no API for surface charts or tangent planes.
-/

noncomputable section

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open scoped ContDiff

/-- **First partial derivative of a surface chart.** For a chart `s : ℝ × ℝ → ℝ³`
and parameters `q = (u, v)`, the partial derivative `s_u(u, v)` is the derivative
at `u` of `u' ↦ s (u', v)`, taken to be `0` when not differentiable. -/
def chartPartialU (s : ℝ × ℝ → Space) (q : ℝ × ℝ) : Space :=
  deriv (fun u : ℝ => s (u, q.2)) q.1

/-- **Second partial derivative of a surface chart.** For a chart `s : ℝ × ℝ → ℝ³`
and parameters `q = (u, v)`, the partial derivative `s_v(u, v)` is the derivative
at `v` of `v' ↦ s (u, v')`, taken to be `0` when not differentiable. -/
def chartPartialV (s : ℝ × ℝ → Space) (q : ℝ × ℝ) : Space :=
  deriv (fun v : ℝ => s (q.1, v)) q.2

/-- **Tangent vectors of a surface.** Let `S` be a subset of Euclidean 3-space and
`p` a point. A vector `w` is tangent to `S` at `p` when some C^∞ (smooth) curve
`r : ℝ → ℝ³` with `r t = p`, running in `S` near `t`, has velocity `w` at `t`.
No regularity is imposed on `r`, so for `p ∈ S` the constant path yields the
zero velocity. Petrunin and Zamora Barrera define these velocities for a smooth surface `S`
(Definition 9.1); the definition here applies to any subset of three-space.

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, Definition 9.1, p. 82 (arXiv:2012.11814,
https://arxiv.org/abs/2012.11814). -/
def tangentVectors (S : Set Space) (p : Space) : Set Space :=
  { w : Space |
    ∃ (r : ℝ → Space) (t : ℝ),
      ContDiff ℝ ∞ r ∧
        r t = p ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ t' : ℝ, t' ∈ Set.Ioo (t - δ) (t + δ) → r t' ∈ S) ∧
        velocity r t = w }

/-- **Smooth regular surface chart.** A map `s : ℝ × ℝ → ℝ³` is a C^∞ (smooth)
regular chart of `S` on the parameter domain `U` when `U` is open, `s` is C^∞
(smooth) on `U`, maps `U` into `S`, is an open embedding onto its image (so the
image is the trace of an open set on `S`, with a continuous inverse), and is
regular: the partial derivatives `s_u` and `s_v` are linearly independent at
every point of `U`. In Petrunin and Zamora Barrera a chart is a smooth regular embedding of an
open connected parameter set onto an open patch of a smooth surface (§8F); the definition here
is local chart data for any subset of three-space, without connectedness of the domain.

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, §8F, pp. 78–79 (arXiv:2012.11814, https://arxiv.org/abs/2012.11814). -/
structure IsSurfaceChart (S : Set Space) (s : ℝ × ℝ → Space) (U : Set (ℝ × ℝ)) : Prop where
  /-- The parameter domain is open. -/
  domain_open : IsOpen U
  /-- The chart is C^∞ (smooth) on its domain. -/
  smooth : ContDiffOn ℝ ∞ s U
  /-- The chart maps its domain into the surface. -/
  maps_into : Set.MapsTo s U S
  /-- The chart is an open embedding: its image is the trace on `S` of an open
  set, with a continuous inverse. -/
  openEmbedding :
    ∃ V : Set Space,
      IsOpen V ∧
        s '' U = S ∩ V ∧
        ∃ toParam : Space → ℝ × ℝ,
          ContinuousOn toParam (S ∩ V) ∧
            (∀ q : ℝ × ℝ, q ∈ U → toParam (s q) = q) ∧
            ∀ y : Space, y ∈ S ∩ V → s (toParam y) = y
  /-- The chart is regular: the partial derivatives are linearly independent at
  every point of the domain. -/
  regular :
    ∀ q : ℝ × ℝ, q ∈ U → LinearIndependent ℝ ![chartPartialU s q, chartPartialV s q]

/-- **Tangent plane of a smooth embedded surface.** Let `S` be a subset of Euclidean 3-space,
`p ∈ S`, `s` a smooth regular chart of `S` on `U`, and `q ∈ U` with `s q = p`. Then the set of
tangent vectors of `S` at `p` is the span of the chart partial derivatives `s_u(q)` and `s_v(q)`,
and that span is two-dimensional. Nothing is required of `S` away from the patch. Petrunin and
Zamora Barrera state this for a smooth surface `S` (v7, Proposition–Definition 9.2, pp. 82–83).

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, Definition 9.1 and Proposition–Definition 9.2, pp. 82–83
(arXiv:2012.11814, https://arxiv.org/abs/2012.11814). -/
public theorem_wanted tangentPlane_eq_span {S : Set Space} {p : Space}
    {s : ℝ × ℝ → Space} {U : Set (ℝ × ℝ)} {q : ℝ × ℝ} (_hp : p ∈ S)
    (_hchart : IsSurfaceChart S s U) (_hq : q ∈ U) (_hpq : s q = p) :
    tangentVectors S p = ↑(Submodule.span ℝ {chartPartialU s q, chartPartialV s q}) ∧
      Module.finrank ℝ ↥(Submodule.span ℝ {chartPartialU s q, chartPartialV s q}) = 2

/-- **Affine tangent plane.** For a subset `S` of three-space and a point `p`, the set of points
`p + w` with `w` a tangent vector of `S` at `p`. For a smooth surface, Petrunin and Zamora
Barrera call this translate of the tangent plane through `p` the best planar approximation of
`S` at `p`.

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, section "Tangent plane" (arXiv:2012.11814,
https://arxiv.org/abs/2012.11814). -/
def affineTangentPlane (S : Set Space) (p : Space) : Set Space :=
  (fun w : Space => p + w) '' tangentVectors S p

end

end WantedExt.Geometry.SurfaceTangentPlaneWanted
