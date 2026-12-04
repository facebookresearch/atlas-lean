/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.AbsolutelyIrreducible
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Base change of a representation

* `Representation.finrank_baseChange_and_trace`: for `W` finite-dimensional, the base change
  `Representation.baseChange L ρ` of a representation to a field extension `L` has the same
  dimension and character `algebraMap K L ∘ χ_W`.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Representation

variable {K L G W : Type*} [Field K] [Field L] [Algebra K L] [Group G] [AddCommGroup W]
  [Module K W]

/-- **Base change of a representation.** Let `K → L` be a field extension, `G` a group and
`ρ` a representation of `G` on a finite-dimensional `K`-vector space `W`. Then
`ρ.baseChange L`, acting on `L ⊗[K] W` by `id ⊗ ρ g`, is a representation of `G` over `L` of
dimension `dim_K W`, and its character is the image of that of `ρ`:
`trace (id ⊗ ρ g) = algebraMap K L (trace (ρ g))` for every `g`. -/
theorem finrank_baseChange_and_trace [FiniteDimensional K W] (ρ : Representation K G W) :
    Module.finrank L (L ⊗[K] W) = Module.finrank K W ∧
      ∀ g : G, LinearMap.trace L (L ⊗[K] W) (ρ.baseChange L g) =
        algebraMap K L (LinearMap.trace K W (ρ g)) :=
  ⟨Module.finrank_baseChange, fun g ↦ LinearMap.trace_baseChange (ρ g) L⟩

end Representation
