/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabels

/-!
# Enriched functors preserving labelled vertices

For `C D : FixedObjects O`, an enriched functor `F : C.val ⟶ D.val` defines a map in the fibre when
it sends `vertex C o` to `vertex D o` for every `o : O`. The resulting fibre morphism has underlying
enriched functor `F` and the same simplicial Hom maps.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects

variable {O : Type u} {C D : FixedObjects O}

/--
For `F : C.val ⟶ D.val` satisfying `F.obj (vertex C o) = vertex D o` for every label `o`, regard `F`
as a fixed-label enriched morphism `C ⟶ D`.
-/
def ofVertexEquation (F : C.val ⟶ D.val)
    (h : ∀ o : O, F.obj (vertex C o) = vertex D o) : C ⟶ D := by
  refine ⟨F, ?_⟩
  apply IsHomLift.of_fac' forgetObjects (𝟙 O) F C.property D.property
  ext a
  change F.obj a = vertex D (label C a)
  have ha := h (label C a)
  exact (congrArg F.obj (vertex_label C a).symm).trans ha

/--
Under the vertex-preservation hypothesis, the underlying enriched functor of `ofVertexEquation F h`
is `F`.
-/
theorem ofVertexEquation_val (F : C.val ⟶ D.val)
    (h : ∀ o : O, F.obj (vertex C o) = vertex D o) :
    (ofVertexEquation F h).val = F := rfl

/--
Under the vertex-preservation hypothesis, the Hom map of `ofVertexEquation F h` at objects `a b :
C.val` is `F.map a b`.
-/
theorem ofVertexEquation_map (F : C.val ⟶ D.val)
    (h : ∀ o : O, F.obj (vertex C o) = vertex D o) (a b : C.val) :
    (ofVertexEquation F h).val.map a b = F.map a b := rfl

end CategoryTheory.SimplicialEnrichment.FixedObjects
