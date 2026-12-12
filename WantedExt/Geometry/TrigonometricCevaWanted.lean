/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MathlibExt.Geometry.CevaConverse

@[expose] public section

set_option autoImplicit false

open scoped Affine BigOperators EuclideanGeometry

namespace MathlibExt.Geometry.TrigonometricCevaWanted

/-- **Trigonometric form of Ceva's theorem.** In a two-dimensional real Euclidean affine
space, let `t` be a nondegenerate triangle and let each `d i` lie strictly between
`t.points (i + 1)` and `t.points (i + 2)`. Its three cevian segments have a common point
if and only if the products of the sines of the two cyclic triples of angles are equal.
With `A = t.points 0`, `B = t.points 1`, `C = t.points 2`, and
`D = d 0`, `E = d 1`, `F = d 2`, these triples are `CAD`, `ABE`, `BCF` and
`BAD`, `CBE`, `ACF`, respectively; the middle point is the angle's vertex.

All six angles belong to `(0, π)` and have positive sines. The sine identity is equivalent
to the product of the three corresponding sine quotients being one. Every cevian segment
lies in the closed triangle, any two distinct cevians meet within their segments, and their
lines are not parallel.

Sources: Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006,
Fact 5.1.2, p. 42, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>;
Roger A. Johnson, *Modern Geometry* (1929), §216, p. 147,
<https://archive.org/details/bwb_P9-AFM-481>; Alexander Bogomolny,
*Trigonometric Form of Ceva's Theorem*, accessed 2026-11-30,
<https://www.cut-the-knot.org/triangle/TrigCeva.shtml>. -/
theorem_wanted trigonometric_ceva
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2)
    (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2))) :
    let α (i : Fin 3) := ∠ (t.points (i + 2)) (t.points i) (d i)
    let β (i : Fin 3) := ∠ (t.points (i + 1)) (t.points i) (d i)
    (∀ i, α i ∈ Set.Ioo 0 Real.pi ∧ β i ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (α i) ∧ 0 < Real.sin (β i)) ∧
    ((∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i)) ↔
      ∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ∧
    ((∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ↔
      ∏ i, Real.sin (α i) / Real.sin (β i) = 1) ∧
    (∀ (i : Fin 3) (q : P), Wbtw ℝ (t.points i) q (d i) →
      q ∈ t.closedInterior) ∧
    Pairwise (fun i j => ∃ q : P,
      Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points j) q (d j)) ∧
    Pairwise (fun i j =>
      ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j]))

end MathlibExt.Geometry.TrigonometricCevaWanted
