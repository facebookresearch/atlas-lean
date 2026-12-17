/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.PluckerMap

@[expose] public section

namespace MathlibExtTest.PluckerMap

open exteriorPower

/-! Planes in `ℚ⁴` are determined by their Plücker lines in `⋀² ℚ⁴`. -/

example (W W' : {W : Submodule ℚ (Fin 4 → ℚ) // Module.finrank ℚ W = 2})
    (h : pluckerMap ℚ (Fin 4 → ℚ) 2 W = pluckerMap ℚ (Fin 4 → ℚ) 2 W') : W = W' :=
  pluckerMap_injective 2 h

/-! The Plücker line of a subspace is the image of its exterior power. -/

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ}
    (W : {W : Submodule K V // Module.finrank K W = k}) :
    (pluckerMap K V k W).submodule = LinearMap.range (map k W.1.subtype) :=
  Projectivization.submodule_mk'' _ _

/-! The wedge of the standard basis vectors `e₀ ∧ e₁` of `K²` is nonzero. -/

example {K : Type*} [Field K] :
    ιMulti K 2 (Pi.basisFun K (Fin 2)) ≠ 0 :=
  ιMulti_ne_zero_of_linearIndependent (Pi.basisFun K (Fin 2)).linearIndependent

/-! A vector lies in the span of `e₀, e₁` exactly when its wedge with `e₀ ∧ e₁` vanishes. -/

example {K : Type*} [Field K] (v : Fin 2 → K) :
    v ∈ Submodule.span K (Set.range (Pi.basisFun K (Fin 2))) ↔
      ιMulti K 3 (Fin.cons v (Pi.basisFun K (Fin 2)) : Fin 3 → Fin 2 → K) = 0 :=
  mem_span_iff_ιMulti_cons_eq_zero (Pi.basisFun K (Fin 2)).linearIndependent v

end MathlibExtTest.PluckerMap
