/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Representation on an original closed invariant Hilbert subspace

Restrict each operator of a nonunital representation to an invariant
complex submodule K. When K is closed, its inherited norm and inner product
make it a complete Hilbert space, and the restricted operators form a
nonunital star-algebra homomorphism on K. The submodule may be zero.

The operator values are the original values. The algebra laws and adjoint
pairing are proved only to bundle this same restriction. No target
representation or norm structure is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped InnerProductSpace

namespace NonUnitalStarAlgHom

universe uA uH

variable {A : Type uA} [NonUnitalCStarAlgebra A]
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restrict the original operator to the actual invariant submodule. -/
def invariantOperator (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    (hK : ∀ a : A, ∀ x : K, phi a (x : H) ∈ K) (a : A) : K →L[ℂ] K :=
  ((phi a).domRestrict K).codRestrict K (hK a)

/-- Every restricted value is the unchanged original vector value. -/
theorem invariantOperator_apply_coe (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    (hK : ∀ a : A, ∀ x : K, phi a (x : H) ∈ K) (a : A) (x : K) :
    (phi.invariantOperator K hK a x : H) = phi a (x : H) := rfl

/-- The actual representation on an arbitrary original closed invariant submodule. -/
def invariantRestriction (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    [IsClosed (K : Set H)] (hK : ∀ a : A, ∀ x : K, phi a (x : H) ∈ K) :
    A →⋆ₙₐ[ℂ] (K →L[ℂ] K) where
  toFun := phi.invariantOperator K hK
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change phi 0 (x : H) = 0
    simp only [map_zero, _root_.zero_apply]
  map_add' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change phi (a + b) (x : H) = phi a (x : H) + phi b (x : H)
    simp only [map_add, _root_.add_apply]
  map_smul' := by
    intro c a
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change phi (c • a) (x : H) = c • phi a (x : H)
    simp only [map_smul, _root_.smul_apply]
  map_mul' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change phi (a * b) (x : H) = phi a (phi b (x : H))
    simp only [map_mul, _root_.mul_apply_eq_comp]
  map_star' := by
    intro a
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    change ⟪phi (star a) (x : H), (y : H)⟫_ℂ = ⟪(x : H), phi a (y : H)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The bundled representation still computes the same original restricted operators. -/
theorem invariantRestriction_apply (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    [IsClosed (K : Set H)] (hK : ∀ a : A, ∀ x : K, phi a (x : H) ∈ K) (a : A) :
    phi.invariantRestriction K hK a = phi.invariantOperator K hK a := rfl

/-- The actual restricted representation has every original source value. -/
theorem invariantRestriction_apply_coe (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    [IsClosed (K : Set H)] (hK : ∀ a : A, ∀ x : K, phi a (x : H) ∈ K)
    (a : A) (x : K) : (phi.invariantRestriction K hK a x : H) = phi a (x : H) := rfl

end NonUnitalStarAlgHom
