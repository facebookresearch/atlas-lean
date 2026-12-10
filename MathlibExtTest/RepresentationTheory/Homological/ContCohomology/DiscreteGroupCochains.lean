/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupCochains

open TopRep

universe u

variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The underlying representation has the same carrier and action as `X`. -/
example (X : TopRep.{u, u, u} k G) (g : G) (x : X) : X.toRep.ρ g x = X.ρ g x := rfl

variable [DiscreteTopology G]

#check @TopRep.homogeneousCochainsLinearEquiv

/-- Degree `0`: a cochain `c` goes to the function with value `c (1)`. -/
example (X : TopRep.{u, u, u} k G) (c : (homogeneousCochains X).X 0) (g : Fin 0 → G) :
    homogeneousCochainsLinearEquiv X 0 c g = c.1 1 :=
  homogeneousCochainsLinearEquiv_zero_apply X c g

/-- Degree `0`: the inverse sends `f` to `t₀ ↦ t₀ • f ()`. -/
example (X : TopRep.{u, u, u} k G) (f : (Fin 0 → G) → X) (t₀ : G) :
    ((homogeneousCochainsLinearEquiv X 0).symm f).1 t₀ = X.ρ t₀ (f ![]) :=
  homogeneousCochainsLinearEquiv_zero_symm_apply X f t₀

/-- Degree `1`: a cochain `c` goes to `g ↦ c (1, g₀)`. -/
example (X : TopRep.{u, u, u} k G) (c : (homogeneousCochains X).X 1) (g : Fin 1 → G) :
    homogeneousCochainsLinearEquiv X 1 c g = c.1 1 (g 0) :=
  homogeneousCochainsLinearEquiv_one_apply X c g

/-- Degree `1`: the inverse at a pair `(t₀, t₁)` is `t₀ • f (t₀⁻¹ t₁)`. -/
example (X : TopRep.{u, u, u} k G) (f : (Fin 1 → G) → X) (t₀ t₁ : G) :
    ((homogeneousCochainsLinearEquiv X 1).symm f).1 t₀ t₁ = X.ρ t₀ (f ![t₀⁻¹ * t₁]) :=
  homogeneousCochainsLinearEquiv_one_symm_apply X f t₀ t₁

/-- Degree `1`: at the pair `(g, g h)` the inverse takes the value `g • f (h)`. -/
example (X : TopRep.{u, u, u} k G) (f : (Fin 1 → G) → X) (g h : G) :
    ((homogeneousCochainsLinearEquiv X 1).symm f).1 g (g * h) = X.ρ g (f ![h]) := by
  rw [homogeneousCochainsLinearEquiv_one_symm_apply, inv_mul_cancel_left]

/-- Degree `2`: a cochain `c` goes to `g ↦ c (1, g₀, g₀ g₁)`. -/
example (X : TopRep.{u, u, u} k G) (c : (homogeneousCochains X).X 2) (g : Fin 2 → G) :
    homogeneousCochainsLinearEquiv X 2 c g = c.1 1 (g 0) (g 0 * g 1) :=
  homogeneousCochainsLinearEquiv_two_apply X c g

/-- Degree `2`: at the triple `(g, g h, g h h')` the inverse takes the value `g • f (h, h')`. -/
example (X : TopRep.{u, u, u} k G) (f : (Fin 2 → G) → X) (g h h' : G) :
    ((homogeneousCochainsLinearEquiv X 2).symm f).1 g (g * h) (g * h * h') = X.ρ g (f ![h, h']) := by
  rw [homogeneousCochainsLinearEquiv_two_symm_apply]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Naturality in `X`: for `f : X ⟶ Y`, the cochain map induced by `f`, read as functions
`G^n → X` and `G^n → Y`, is composition with `f`. -/
example {X Y : TopRep.{u, u, u} k G} (f : X ⟶ Y) (n : ℕ) (c : (homogeneousCochains X).X n)
    (g : Fin n → G) :
    homogeneousCochainsLinearEquiv Y n
        (((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f).f n).hom c) g =
      f.hom (homogeneousCochainsLinearEquiv X n c g) :=
  homogeneousCochainsLinearEquiv_naturality f n c g

/-- The homogeneous cochains of degree `n`, as functions `G^n → X`: the homogeneous differential
becomes the inhomogeneous differential of `X.toRep`. -/
example {k : Type u} [CommRing k] [TopologicalSpace k] (X : TopRep.{u, u, u} k G) (n : ℕ)
    (c : (homogeneousCochains X).X n) :
    homogeneousCochainsLinearEquiv X (n + 1) (((homogeneousCochains X).d n (n + 1)).hom c) =
      inhomogeneousCochains.d X.toRep n (homogeneousCochainsLinearEquiv X n c) :=
  homogeneousCochainsLinearEquiv_d X n c
