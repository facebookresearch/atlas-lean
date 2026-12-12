/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryNegativeTraceMap

/-!
# Tests for the negative-cyclic map induced by a trace map of DG categories
-/

@[expose] public section

namespace MathlibExtTest.Algebra.Homology.DGCategoryNegativeTraceMap

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {C D : DGCat k} {f : C ⟶ D} {M : TraceMixedModel C}
  {N : TraceMixedModel D} (F : TraceMapModel f M N) (P : NegativeTraceModel M)
  (Q : NegativeTraceModel N)

/-- In every degree the map is the coefficientwise trace map, transported along the
comparison isomorphisms. -/
example (n : ℤ) :
    (dg_category_negative_trace_map k C D f M N F P Q).map.f n =
      (P.termIso n).hom ≫ termMap (traceMixedMap F) 0 n ≫ (Q.termIso n).inv :=
  rfl

/-- On the product terms it is the coefficientwise trace map. -/
example (n : ℤ) :
    (dg_category_negative_trace_map k C D f M N F P Q).map.f n ≫ (Q.termIso n).hom =
      (P.termIso n).hom ≫ termMap (traceMixedMap F) 0 n :=
  (dg_category_negative_trace_map k C D f M N F P Q).normalized n

/-- The coefficientwise map commutes with the product differentials. -/
example (n : ℤ) :
    differential (mixedTrace M) 0 n ≫ termMap (traceMixedMap F) 0 (n + 1) =
      termMap (traceMixedMap F) 0 n ≫ differential (mixedTrace N) 0 n :=
  MathlibExt.Algebra.Homology.DGCategoryNegativeTraceMap.differential_termMap F n

end MathlibExtTest.Algebra.Homology.DGCategoryNegativeTraceMap
