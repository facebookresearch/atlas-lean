/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Base change of a representation

* `Representation.baseChange`: a representation of `G` on a `K`-vector space `W` gives one on
  `L ⊗[K] W` for a field extension `L` of `K`.
* `Representation.finrank_baseChange_and_trace`: for `W` finite-dimensional, the base change has
  the same dimension and character `algebraMap K L ∘ χ_W`.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Representation

variable {K L G W : Type*} [Field K] [Field L] [Algebra K L] [Monoid G] [AddCommGroup W]
  [Module K W]

-- The base change of a representation along a field extension.
noncomputable def baseChange (ρ : Representation K G W) : Representation L G (L ⊗[K] W) where
  toFun g := (ρ g).baseChange L
  map_one' := by rw [map_one]; exact LinearMap.baseChange_one K W
  map_mul' g h := by rw [map_mul]; exact LinearMap.baseChange_mul _ _

-- `baseChange` on pure tensors.
theorem baseChange_tmul (ρ : Representation K G W) (g : G) (c : L) (w : W) :
    ρ.baseChange (L := L) g (c ⊗ₜ w) = c ⊗ₜ ρ g w :=
  rfl

/-- **Base change of a representation.** Let `K → L` be a field extension, `G` a monoid and
`ρ` a representation of `G` on a finite-dimensional `K`-vector space `W`. Then
`ρ.baseChange`, acting on `L ⊗[K] W` by `id ⊗ ρ g`, is a representation of `G` over `L` of
dimension `dim_K W`, and its character is the image of that of `ρ`:
`trace (id ⊗ ρ g) = algebraMap K L (trace (ρ g))` for every `g`. -/
theorem finrank_baseChange_and_trace [FiniteDimensional K W] (ρ : Representation K G W) :
    Module.finrank L (L ⊗[K] W) = Module.finrank K W ∧
      ∀ g : G, LinearMap.trace L (L ⊗[K] W) (ρ.baseChange g) =
        algebraMap K L (LinearMap.trace K W (ρ g)) :=
  ⟨Module.finrank_baseChange, fun g ↦ LinearMap.trace_baseChange (ρ g) L⟩

end Representation
