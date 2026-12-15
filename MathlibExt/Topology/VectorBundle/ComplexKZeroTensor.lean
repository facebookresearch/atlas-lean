/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VectorBundle.ComplexKZero
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The geometric tensor-product condition for complex vector bundles -/

@[expose] public section

open scoped TensorProduct

namespace ComplexTopologicalKTheory

universe u v

variable {X : Type u} [TopologicalSpace X]

-- A tensor bundle has the actual algebraic tensor fibres and the tensor charts.
@[nolint docBlame] structure BundleTensorProduct (E F G : FiniteComplexBundle X) where
  /-- The isomorphism from the algebraic tensor product to the specified fibre. -/
  linear : ∀ x, (E.fibre x ⊗[ℂ] F.fibre x) ≃ₗ[ℂ] G.fibre x
  /-- On each overlap, a chart uses the tensor product of the two original linear charts. -/
  charts (c : E.toBundleFamily.Chart) (d : F.toBundleFamily.Chart) :
    ∃ t : G.toBundleFamily.Chart, ∃ h : t.domain = c.domain ∩ d.domain,
      ∃ i : (c.model ⊗[ℂ] d.model) ≃ₗ[ℂ] t.model,
        ∀ (x : X) (hc : x ∈ c.domain) (hd : x ∈ d.domain) (a : c.model) (b : d.model),
          t.linear ⟨x, h.symm ▸ (show x ∈ c.domain ∩ d.domain from ⟨hc, hd⟩)⟩
            (i (a ⊗ₜ[ℂ] b)) = linear x (c.linear ⟨x, hc⟩ a ⊗ₜ[ℂ] d.linear ⟨x, hd⟩ b)

-- These operations share the already constructed additive group, without a second addition.
@[nolint docBlame] structure GeometricMultiplication where
  /-- Multiplication on the group of virtual bundles is additive in each argument. -/
  mul (X : Type u) [TopologicalSpace X] : ComplexKZero X →+ ComplexKZero X →+ ComplexKZero X
  /-- Multiplication on classes of bundles is given by their geometric tensor product. -/
  mul_ofBundle {X : Type u} [TopologicalSpace X] (E F : FiniteComplexBundle X) :
    ∃ G : FiniteComplexBundle X, Nonempty (BundleTensorProduct E F G) ∧
      mul X (ofBundle E) (ofBundle F) = ofBundle G
  /-- The operation is associative. -/
  mul_assoc {X : Type u} [TopologicalSpace X] (a b c : ComplexKZero X) :
    mul X (mul X a b) c = mul X a (mul X b c)
  /-- The operation is commutative. -/
  mul_comm {X : Type u} [TopologicalSpace X] (a b : ComplexKZero X) : mul X a b = mul X b a
  /-- The trivial complex line represents the multiplicative identity. -/
  line_mul {X : Type u} [TopologicalSpace X] (a : ComplexKZero X) :
    mul X (ofBundle (FiniteComplexBundle.trivial X ℂ)) a = a
  /-- Pullback of geometric bundles is multiplicative on virtual classes. -/
  pullback_mul {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(Y, X)) (a b : ComplexKZero X) :
    pullbackKZero f (mul X a b) = mul Y (pullbackKZero f a) (pullbackKZero f b)

-- A witness equips the existing additive group with the ring structure, not a new group.
@[instance_reducible, nolint docBlame] noncomputable def GeometricMultiplication.commRing
    (K : GeometricMultiplication.{u}) (X : Type u) [TopologicalSpace X] :
    CommRing (ComplexKZero X) where
  __ := (inferInstance : AddCommGroup (ComplexKZero X))
  mul a b := K.mul X a b
  one := ofBundle (FiniteComplexBundle.trivial X ℂ)
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.line_mul
  mul_one a := (K.mul_comm a _).trans (K.line_mul a)
  mul_zero a := (K.mul X a).map_zero
  zero_mul a := (K.mul_comm 0 a).trans ((K.mul X a).map_zero)
  left_distrib a b c := (K.mul X a).map_add b c
  right_distrib a b c := DFunLike.congr_fun ((K.mul X).map_add a b) c

end ComplexTopologicalKTheory
