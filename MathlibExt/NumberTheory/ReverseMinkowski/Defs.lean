/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lattices, Gaussian masses and Voronoi cells for the reverse Minkowski theorem

This file fixes the objects that the proof of the reverse Minkowski theorem of Regev and
Stephens-Davidowitz works with. Throughout, `E` is a finite-dimensional real inner product
space and a *lattice* is a discrete `ℤ`-submodule `L` of `E`, not necessarily of full rank.

* `gaussWeight s x = exp (-π ‖x‖² / s²)` and `latticeMass s L = ∑' y : L, gaussWeight s y`,
  the Gaussian mass `ρ_s(L)` of a lattice;
* `latticeDet L`, the determinant `√(det Gram(b))` of a lattice, computed from the basis
  `Module.finBasis ℤ L`;
* `quotLattice L L'`, the orthogonal projection of `L` onto the orthogonal complement of the
  real span of `L'` (the quotient lattice `L / L'` when `L'` is a primitive sublattice);
* `IsPrimitive L L'`: `L' ≤ L` and `L` meets the real span of `L'` only in `L'`;
* `IsStable L`: `det L = 1` and `det L' ≥ 1` for every sublattice `L'` of `L`;
* `voronoiCell L`, the set of points at least as close to `0` as to every lattice point;
* `gaussMass s S = ∫_S s⁻ⁿ exp (-π ‖x‖² / s²) dx`, the Gaussian measure `γ_s(S)` of a set;
* `IsGaussIsotropic s S`: the second-moment matrix of the Gaussian weight `gaussWeight s`
  restricted to `S` is a positive multiple of the identity;
* `innerPolar K` and `ellNorm K A`, the polar body and the `ℓ`-norm of a linear map;
* `revMinkParam n = 10 (log n + 2)`, the parameter `t` of the theorem.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024.
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gaussian weight.** For a real `s` and a vector `x`, `gaussWeight s x = exp (-π ‖x‖² / s²)`.
-/
noncomputable def gaussWeight (s : ℝ) (x : E) : ℝ :=
  rexp (-π * ‖x‖ ^ 2 / s ^ 2)

/-- **Gaussian mass of a lattice.** `latticeMass s L = ∑' y : L, exp (-π ‖y‖² / s²)`; the sum is
`0` when the series is not summable. -/
noncomputable def latticeMass (s : ℝ) (L : Submodule ℤ E) : ℝ :=
  ∑' y : L, gaussWeight s (y : E)

omit [InnerProductSpace ℝ E] in
/-- A `ℤ`-submodule of a discrete `ℤ`-submodule is discrete. -/
theorem discreteTopology_of_le {L L' : Submodule ℤ E} (h : L' ≤ L) [hL : DiscreteTopology L] :
    DiscreteTopology L' :=
  DiscreteTopology.of_subset hL h

/-- **Determinant of a lattice.** For a discrete `ℤ`-submodule `L` of a finite-dimensional real
inner product space, `latticeDet L = √(det G)`, where `G` is the Gram matrix of the basis
`Module.finBasis ℤ L`; the trivial lattice has determinant `1`. A `ℤ`-submodule that is not
discrete gets the junk value `0`. -/
noncomputable def latticeDet [FiniteDimensional ℝ E] (L : Submodule ℤ E) : ℝ :=
  open Classical in
  if h : DiscreteTopology L then
    haveI := h
    √(Matrix.gram ℝ (fun i ↦ (finBasis ℤ L i : E))).det
  else 0

theorem latticeDet_eq_sqrt_det_gram [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [h : DiscreteTopology L] :
    latticeDet L = √(Matrix.gram ℝ (fun i ↦ (finBasis ℤ L i : E))).det := by
  simp [latticeDet, h]

/-- **Primitive sublattice.** `L'` is a primitive sublattice of `L` when `L' ≤ L` and every
point of `L` in the real span of `L'` lies in `L'`. -/
def IsPrimitive (L L' : Submodule ℤ E) : Prop :=
  L' ≤ L ∧ ∀ x ∈ L, x ∈ Submodule.span ℝ (L' : Set E) → x ∈ L'

/-- **Quotient lattice.** `quotLattice L L'` is the image of `L` under the orthogonal projection
onto the orthogonal complement of the real span of `L'`. When `L'` is a primitive sublattice of
`L`, this is the quotient lattice `L / L'`. -/
noncomputable def quotLattice [FiniteDimensional ℝ E] (L L' : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((Submodule.span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ)

/-- **Stable lattice.** A lattice `L` is stable when `det L = 1` and every sublattice `L'` of `L`
has `det L' ≥ 1`. -/
def IsStable [FiniteDimensional ℝ E] (L : Submodule ℤ E) : Prop :=
  latticeDet L = 1 ∧ ∀ L' : Submodule ℤ E, L' ≤ L → 1 ≤ latticeDet L'

/-- **Polar body.** `innerPolar K` is the set of `x` with `⟪y, x⟫ ≤ 1` for every `y ∈ K`. -/
def innerPolar (K : Set E) : Set E :=
  {x | ∀ y ∈ K, ⟪y, x⟫ ≤ 1}

/-- **Voronoi cell.** The Voronoi cell of `L` is the set of `x` with `⟪x, y⟫ ≤ ‖y‖² / 2` for every
`y ∈ L`, that is, the points at least as close to `0` as to any point of `L`. -/
def voronoiCell (L : Submodule ℤ E) : Set E :=
  {x | ∀ y ∈ L, ⟪x, y⟫ ≤ ‖y‖ ^ 2 / 2}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian measure with parameter `s`.** For a set `S` of an `n`-dimensional real inner
product space, `gaussMass s S = ∫_S s⁻ⁿ exp (-π ‖x‖² / s²) dx`, which equals the integral of
`exp (-π ‖x‖²)` over `S / s` when `s > 0`. -/
noncomputable def gaussMass (s : ℝ) (S : Set E) : ℝ :=
  ∫ x in S, (s ^ finrank ℝ E)⁻¹ * gaussWeight s x

/-- **Isotropic Gaussian position.** A set `S` is in isotropic Gaussian position for the
parameter `s` when there is `α > 0` with `∫_S exp (-π ‖x‖² / s²) ⟪x, u⟫ ⟪x, v⟫ dx = α ⟪u, v⟫`
for all vectors `u` and `v`. -/
def IsGaussIsotropic (s : ℝ) (S : Set E) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ u v : E, ∫ x in S, gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫) = α * ⟪u, v⟫

/-- **The `ℓ`-norm of a linear map with respect to a body.** For a set `K` and a linear map
`A`, `ellNorm K A = (∫ gauge K (A x)² exp (-π ‖x‖²) dx)^(1/2)`. -/
noncomputable def ellNorm (K : Set E) (A : E →L[ℝ] E) : ℝ :=
  √(∫ x, gauge K (A x) ^ 2 * rexp (-π * ‖x‖ ^ 2))

end MathlibExt.GeometryOfNumbers

namespace MathlibExt.GeometryOfNumbers

/-- **The parameter of the reverse Minkowski theorem.** `revMinkParam n = 10 (log n + 2)`. -/
noncomputable def revMinkParam (n : ℕ) : ℝ :=
  10 * (Real.log n + 2)

end MathlibExt.GeometryOfNumbers
