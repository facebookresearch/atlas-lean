/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Canonical free coordinates after scalar extension. -/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Free coordinates under scalar extension

For commutative rings k and R with R a k-algebra, the native equivalence
`TensorProduct.finsuppScalarRight k R R I` identifies `R ⊗[k] (I →₀ k)` with `I →₀ R`.
It sends `r ⊗ v` to the function whose i-th value is `algebraMap k R (v i) * r`,
and its inverse sends `single i r` to `r ⊗ single i 1`.

The compatibility abbreviation and its two coordinate corollaries retain the names used
by polynomial differential and exterior-coordinate constructions. New constructions use
`TensorProduct.finsuppScalarRight` and its computation lemmas directly. The rings and
index type have independent carrier universes.

See Bourbaki, *Algebra*, Chapter III, for extension of scalars.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v w

namespace Finsupp

variable (k : Type u) [CommRing k] (R : Type v) [CommRing R] [Algebra k R]
  (I : Type w)

open scoped Classical in
/-- Compatibility abbreviation for the native `R`-linear equivalence
`TensorProduct.finsuppScalarRight k R R I : R ⊗[k] (I →₀ k) ≃ₗ[R] (I →₀ R)`.
Its pure-tensor coordinate at i is `algebraMap k R (v i) * r`. -/
abbrev scalarExtensionCoordinates : R ⊗[k] (I →₀ k) ≃ₗ[R] (I →₀ R) :=
  TensorProduct.finsuppScalarRight k R R I

/-- For commutative rings k,R with R a k-algebra and an arbitrary index type I,
the native scalar-extension equivalence sends `r ⊗ single i c` to
`single i (algebraMap k R c * r)`. -/
theorem scalarExtensionCoordinates_tmul_single (r : R) (i : I) (c : k) :
    scalarExtensionCoordinates k R I (r ⊗ₜ[k] single i c) =
      single i (algebraMap k R c * r) := by
  classical
  ext j
  change TensorProduct.finsuppScalarRight k R R I (r ⊗ₜ[k] single i c) j =
    (single i (algebraMap k R c * r)) j
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply, Algebra.smul_def]
  by_cases h : i = j
  · subst j
    simp only [single_eq_same]
  · have hji : j ≠ i := Ne.symm h
    rw [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji, map_zero, zero_mul]

/-- For commutative rings k,R with R a k-algebra and an arbitrary index type I,
the inverse native scalar-extension equivalence sends `single i r` to
`r ⊗ single i (1 : k)`. -/
theorem scalarExtensionCoordinates_symm_single (i : I) (r : R) :
    (scalarExtensionCoordinates k R I).symm (single i r) =
      r ⊗ₜ[k] single i (1 : k) := by
  classical
  exact TensorProduct.finsuppScalarRight_symm_apply_single (R := k) (S := R) (M := R) i r

end Finsupp
