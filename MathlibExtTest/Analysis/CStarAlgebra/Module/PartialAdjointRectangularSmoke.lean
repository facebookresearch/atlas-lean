/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.Module.Regular.PartialBridge
public import MathlibExt.Analysis.CStarAlgebra.Module.Product.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

noncomputable section

open scoped ComplexOrder CStarModule CStarModule.Right RightActions InnerProductSpace
open CStarModule

namespace PartialAdjointRectangularSmoke

private abbrev Pair := CStarModule.Product ℂ ℂ ℂ

private def rectangular : AdjointableOperator ℂ ℂ Pair :=
  Complex.I • Product.inl + (1 + Complex.I) • Product.inr

private def boundedPartial
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul ℂᵐᵒᵖ E] [CStarModule ℂᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul ℂᵐᵒᵖ F] [CStarModule ℂᵐᵒᵖ F]
    (A : AdjointableOperator ℂ E F) : DenselyDefinedRightPartialOperator ℂ E F where
  toPartial := ⟨⊤, A.toContinuousLinearMap.toLinearMap.comp (⊤ : Submodule ℂ E).subtype⟩
  dense_domain := by simp
  domain_right_smul := by intro x hx b; exact Submodule.mem_top
  map_right_smul := by
    intro x b
    change A ((x : E) <• b) = A (x : E) <• b
    exact A.map_right_smul (x : E) b

private theorem pairing
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul ℂᵐᵒᵖ E] [CStarModule ℂᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul ℂᵐᵒᵖ F] [CStarModule ℂᵐᵒᵖ F]
    (A : AdjointableOperator ℂ E F) (y : F) :
    DenselyDefinedRightPartialOperator.IsAdjointWitness
      (boundedPartial A) y (A.adjoint y) := by
  intro x
  exact A.adjoint_inner_toContinuousLinearMap (x : E) y

private def rightVector : DenselyDefinedRightPartialOperator.adjointDomain
    (boundedPartial rectangular) :=
  ⟨((0, Complex.I) : Pair), ⟨rectangular.adjoint ((0, Complex.I) : Pair), pairing _ _⟩⟩

example : rectangular 1 = ((Complex.I, 1 + Complex.I) : Pair) := by
  simp [rectangular, AdjointableOperator.add_apply, Product.inl_apply, Product.inr_apply]

example : DenselyDefinedRightPartialOperator.adjoint (boundedPartial rectangular)
    rightVector = 1 + Complex.I := by
  change DenselyDefinedRightPartialOperator.adjointValue _ rightVector = _
  have hv := DenselyDefinedRightPartialOperator.adjointWitness_unique
    (boundedPartial rectangular)
    (DenselyDefinedRightPartialOperator.adjointValue_spec _ rightVector)
    (pairing rectangular (rightVector : Pair))
  rw [hv]
  change rectangular.adjoint ((0, Complex.I) : Pair) = _
  norm_num [rectangular, AdjointableOperator.add_adjoint, AdjointableOperator.smul_adjoint,
    ContinuousLinearMap.add_apply, smul_apply, Product.inl_adjoint_apply,
    Product.inr_adjoint_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : IsClosed (↑((DenselyDefinedRightPartialOperator.adjoint
    (boundedPartial rectangular)).graph) : Set (Pair × ℂ)) :=
  DenselyDefinedRightPartialOperator.isClosed_adjoint_graph _

example : ‖rectangular 1‖ ^ 2 = 3 := by
  have h1 : inner ℂᵐᵒᵖ (Complex.I : ℂ) Complex.I = MulOpposite.op (1 : ℂ) := by
    apply MulOpposite.unop_injective
    change rightInner (B := ℂ) Complex.I Complex.I = 1
    norm_num [CStarModule.Right.rightInner_self]
  have h2 : inner ℂᵐᵒᵖ (1 + Complex.I : ℂ) (1 + Complex.I) =
      MulOpposite.op (2 : ℂ) := by
    apply MulOpposite.unop_injective
    change rightInner (B := ℂ) (1 + Complex.I) (1 + Complex.I) = 2
    norm_num [CStarModule.Right.rightInner_self, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  have hv : rectangular 1 = ((Complex.I, 1 + Complex.I) : Pair) := by
    simp [rectangular, AdjointableOperator.add_apply, Product.inl_apply, Product.inr_apply]
  rw [hv, WithCStarModule.prod_norm_sq, h1, h2]
  norm_num

private def scalar : AdjointableOperator.End ℂ ℂ :=
  (1 + Complex.I) • AdjointableOperator.id

private theorem maximal (A : AdjointableOperator.End ℂ ℂ) :
    IsMaximalAdjoint (B := ℂ) (boundedPartial A).toPartial
      (boundedPartial A.adjointOperator).toPartial := by
  constructor
  · intro y
    constructor
    · intro _
      refine ⟨A.adjoint y, pairing A y, ?_⟩
      intro z hz
      exact DenselyDefinedRightPartialOperator.adjointWitness_unique
        (boundedPartial A) hz (pairing A y)
    · intro _
      exact Submodule.mem_top
  · intro y x
    exact A.adjoint_inner_toContinuousLinearMap (x : ℂ) (y : ℂ)

private def regular : RegularOperator (B := ℂ) (E := ℂ) where
  toPartial := (boundedPartial scalar).toPartial
  adjoint := (boundedPartial scalar.adjointOperator).toPartial
  adjoint_maximal := maximal scalar
  doubleAdjoint_maximal := by simpa using maximal scalar.adjointOperator
  dense_domain := by simp [boundedPartial]
  dense_adjointDomain := by simp [boundedPartial]
  dense_one_add_adjoint_comp_range := by
    have hr : {z : ℂ | ∃ (x : ℂ) (hx : x ∈ (boundedPartial scalar).toPartial.domain)
        (hTx : (boundedPartial scalar).toPartial ⟨x, hx⟩ ∈
          (boundedPartial scalar.adjointOperator).toPartial.domain),
        z = x + (boundedPartial scalar.adjointOperator).toPartial
          ⟨(boundedPartial scalar).toPartial ⟨x, hx⟩, hTx⟩} = Set.univ := by
      ext z
      constructor
      · intro hz; trivial
      · intro hz
        refine ⟨z / 3, Submodule.mem_top, Submodule.mem_top, ?_⟩
        change z = z / 3 + star (1 + Complex.I) * ((1 + Complex.I) * (z / 3))
        have hc : star (1 + Complex.I : ℂ) * (1 + Complex.I) = 2 := by
          norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
        rw [← mul_assoc, hc]
        field_simp <;> ring
    rw [hr]
    exact dense_univ

example : DenselyDefinedRightPartialOperator.adjoint regular.toDenselyDefined =
    (boundedPartial scalar.adjointOperator).toPartial := regular.computedAdjoint_eq

example : regular.adjoint ⟨Complex.I, Submodule.mem_top⟩ = 1 + Complex.I := by
  change star (1 + Complex.I : ℂ) * Complex.I = 1 + Complex.I
  norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : DenselyDefinedRightPartialOperator.adjoint regular.toDenselyDefinedAdjoint =
    (boundedPartial scalar).toPartial := regular.computedDoubleAdjoint_eq

example : IsClosed (↑(regular.toPartial.graph) : Set (ℂ × ℂ)) := regular.isClosed_graph

end PartialAdjointRectangularSmoke
