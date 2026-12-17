/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Opposite

/-!
# Opposite transport of short complexes of homological complexes

The opposite short complex is mapped by the native homological-complex
unop equivalence. This retains its three actual complexes, reverses its
two maps, and preserves short exactness through the native exact functor.
It applies to arbitrary independent category and index universes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}

/-- Explicit native opposite transport of a short complex of complexes. -/
@[simps! X₁ X₂ X₃ f g]
def unopComplexes (S : ShortComplex (HomologicalComplex Cᵒᵖ c)) :
    ShortComplex (HomologicalComplex C c.symm) :=
  S.op.map (HomologicalComplex.unopFunctor C c)

/-- The original short-complex map is transported contravariantly
through the same native complex-unop functor. -/
@[simps! τ₁ τ₂ τ₃]
def unopComplexesMap {S T : ShortComplex (HomologicalComplex Cᵒᵖ c)} (φ : S ⟶ T) :
    T.unopComplexes ⟶ S.unopComplexes :=
  ((HomologicalComplex.unopFunctor C c).mapShortComplex).map (ShortComplex.opMap φ)

/-- Short exactness is retained by the original opposite sequence
and the native unop equivalence, without a supplied exactness certificate. -/
theorem ShortExact.unopComplexes {S : ShortComplex (HomologicalComplex Cᵒᵖ c)}
    (hS : S.ShortExact) : S.unopComplexes.ShortExact :=
  hS.op.map_of_exact (HomologicalComplex.unopFunctor C c)

end CategoryTheory.ShortComplex
