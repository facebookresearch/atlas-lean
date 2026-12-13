/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainSequentialMilnorComparisons
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Maps of the sequential limit and difference complexes

A tower morphism acts by its canonical limit map and product map on the
existing sequential difference short complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CategoryTheory.Limits.CochainSequentialMilnorNaturality

open CochainSequentialMilnorHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasCountableProducts (CochainComplex C ℤ) :=
  CochainComplex.countableProducts_cochainComplex

variable (F G : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit F := hasLimit_of_sequential_product_and_kernel F
local instance : HasLimit G := hasLimit_of_sequential_product_and_kernel G

local instance (n : ℤ) : HasLimit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _
local instance (n : ℤ) : HasLimit (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

variable (η : F ⟶ G)

/-- A tower morphism gives the original limit/product/difference short-complex morphism. -/
def limitShortComplexMap : sequentialLimitShortComplex F ⟶ sequentialLimitShortComplex G where
  τ₁ := limMap η
  τ₂ := sequentialProductMap η
  τ₃ := sequentialProductMap η
  comm₁₂ := (sequentialLimitToProduct_naturality η).symm
  comm₂₃ := sequentialDifference_naturality η

end CategoryTheory.Limits.CochainSequentialMilnorNaturality
