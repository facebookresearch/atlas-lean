/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Convex.SantaloPoint

/-!
# The Santaló point of a convex body: the parts not yet proved

`MathlibExt.Geometry.Convex.SantaloPoint` proves that the volume `Φ_K (z)` of the polar of the
translate `K - z` of a convex body `K` is strictly convex on the interior of `K`, tends to `+∞` at
the boundary, has a unique minimum point `s (K)` in the interior (the Santaló point), and that
`s (K) = 0` when `K = -K`. The two statements below are the rest of the graph page: the smoothness
of `Φ_K` on the interior of `K`, and the characterization of the Santaló point by the barycenter
of the polar.

Both are stated for a compact convex set `K` with nonempty interior in a finite-dimensional real
inner product space `E` (a convex body), which includes `ℝⁿ` for `n ≥ 1` as
`EuclideanSpace ℝ (Fin n)`. They follow from differentiating under the integral
`n! * Φ_K (z) = ∫ exp (⟪z, y⟫ - h_K y) dy` (see the method in the module docstring of
`MathlibExt.Geometry.Convex.SantaloPoint`): the derivative is
`n! * ∇Φ_K (z) = ∫ y * exp (⟪z, y⟫ - h_K y) dy = (n + 1)! * ∫_{(K - z)°} y dy`, and a critical
point of a differentiable convex function is a global minimum. Neither is proved here: Mathlib's
differentiation under the integral sign is for one derivative at a time, and the vector-valued
version of the integral identity is not in the library.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff
open MetaMathlibExt (polarSet)
open MathlibExt.Geometry.Convex

namespace MathlibExt.Geometry.SantaloPointWanted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`Φ_K` is smooth on the interior.** For a compact convex set `K` with nonempty interior in a
finite-dimensional real inner product space, the volume `Φ_K (z)` of the polar of the translate
`K - z` is infinitely differentiable on the interior of `K`.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (page 4, the proof of
Proposition 1 (iii); arXiv version 1)][meyer1998santalo] asserts that `n` times this function
(their `F`, by formula (1) on page 3) is continuous on the interior with continuous partial
derivatives of all orders. Meyer and Werner do not prove it. The graph page cites
[R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory* (§10.5, Theorem 10.5.7,
pp. 545–547)][schneider2014convex], which was not read here. -/
public theorem_wanted santaloFunction_contDiffOn {K : Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    ContDiffOn ℝ ∞ (santaloFunction K) (interior K)

/-- **The Santaló point is the point whose polar has barycenter at the origin.** For a compact
convex set `K` with nonempty interior in a finite-dimensional real inner product space and a point
`z` of its interior, `z` is the Santaló point of `K` (`IsSantaloPoint K z`) if and only if the
barycenter of the polar of the translate `K - z` is at the origin, that is `∫ y dy = 0` over
`(K - z)°`.

Source: [M. Meyer and E. Werner, *The Santaló-regions of a convex body* (page 2; arXiv version
1)][meyer1998santalo] states the forward direction: when the Santaló point is at the origin, the
origin is the center of mass of the polar body. Meyer and Werner do not state the converse, and
they prove neither direction. The graph page cites [R. Schneider, *Convex Bodies: The
Brunn–Minkowski Theory* (§10.5, Theorem 10.5.7, pp. 545–547)][schneider2014convex] and M. Meyer
and A. Pajor, *On the Blaschke–Santaló inequality*, Arch. Math. 55 (1990), 82–93, Lemma 1, neither
of which was read here. -/
public theorem_wanted isSantaloPoint_iff_integral_polarSet_eq_zero {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) {z : E} (hz : z ∈ interior K) :
    IsSantaloPoint K z ↔ ∫ y in polarSet ((fun x => x - z) '' K), y = 0

end MathlibExt.Geometry.SantaloPointWanted
