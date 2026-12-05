/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Images of tensor products of subspaces under an injective bilinear map

Let `μ : E × F → H` be a bilinear map over a field `K` whose induced map `E ⊗ F → H` is injective.
Then for subspaces `V₁ ≤ E` and `V₂ ≤ F`, the image of `V₁ ⊗ V₂` in `H` (spanned by the values
`μ v₁ v₂`) has finrank `finrank V₁ * finrank V₂`: tensoring the inclusions of subspaces is injective over
a field, so the composite `V₁ ⊗ V₂ → H` is injective. Finrank agrees with ordinary dimension
only in the finite-dimensional case.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

/-- If `TensorProduct.lift μ` is injective, the image of `V₁ ⊗ V₂` under it has finrank
`finrank V₁ * finrank V₂`. This is a finrank identity; it identifies finrank with ordinary
dimension only when the spaces involved are finite-dimensional. -/
theorem finrank_range_lift_comp_map_subtype
    {K E F H : Type*} [Field K]
    [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F]
    [AddCommGroup H] [Module K H]
    (μ : E →ₗ[K] F →ₗ[K] H)
    (V₁ : Submodule K E) (V₂ : Submodule K F)
    (hμ : Function.Injective (TensorProduct.lift μ)) :
    Module.finrank K
        (LinearMap.range
          ((TensorProduct.lift μ).comp
            (TensorProduct.map V₁.subtype V₂.subtype))) =
      Module.finrank K V₁ * Module.finrank K V₂ := by
  let Φ : (V₁ ⊗[K] V₂) →ₗ[K] H :=
    (TensorProduct.lift μ).comp
      (TensorProduct.map V₁.subtype V₂.subtype)
  change Module.finrank K (LinearMap.range Φ) =
    Module.finrank K V₁ * Module.finrank K V₂
  have hV₁ : Function.Injective V₁.subtype := by
    intro x y hxy
    exact Subtype.ext hxy
  have hV₂ : Function.Injective V₂.subtype := by
    intro x y hxy
    exact Subtype.ext hxy
  have hmap : Function.Injective
      (TensorProduct.map V₁.subtype V₂.subtype) := by
    exact TensorProduct.map_injective_of_flat_flat _ _ hV₁ hV₂
  have hΦ : Function.Injective Φ := by
    intro x y hxy
    apply hmap
    apply hμ
    exact hxy
  calc
    Module.finrank K (LinearMap.range Φ) =
        Module.finrank K (V₁ ⊗[K] V₂) :=
      (LinearEquiv.finrank_eq
        (LinearEquiv.ofInjective Φ hΦ)).symm
    _ = Module.finrank K V₁ * Module.finrank K V₂ := by
      simp
end TensorProduct
