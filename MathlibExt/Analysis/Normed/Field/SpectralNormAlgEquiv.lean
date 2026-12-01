/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Automorphisms of algebraic extensions of complete nontrivially normed ultrametric fields

Let `K` be a complete nontrivially normed field with an ultrametric norm and `L` a normed field that
is a normed `K`-algebra, algebraic over `K`. By Mathlib's `NormedAlgebra.norm_eq_spectralNorm`
(uniqueness of the extension of the norm of `K`), the norm of `L` is the spectral norm on `L` over
`K`, which every `K`-algebra automorphism of `L` preserves (`spectralNorm_eq_of_equiv`). So every
`σ ∈ Gal(L / K)` is an isometry of `L`.

## Main results

* `NormedAlgebra.norm_algEquiv`: `‖σ x‖ = ‖x‖` for every `K`-algebra automorphism `σ` of `L` and
  every `x : L`.
-/

@[expose] public section

namespace NormedAlgebra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : Type*} [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

/-- **Automorphisms preserve the norm of an algebraic extension of a complete nontrivially normed
ultrametric field.** Let `K` be a complete nontrivially normed field with an ultrametric norm and
`L` a normed field that is a normed `K`-algebra, algebraic over `K`. Every `K`-algebra automorphism
`σ` of `L` preserves the norm of `L`: `‖σ x‖ = ‖x‖`. By `NormedAlgebra.norm_eq_spectralNorm` the
norm of `L` is the spectral norm on `L` over `K`, which `σ` preserves by
`spectralNorm_eq_of_equiv`. -/
theorem norm_algEquiv (σ : L ≃ₐ[K] L) (x : L) : ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K x,
    spectralNorm_eq_of_equiv σ x]

end NormedAlgebra
