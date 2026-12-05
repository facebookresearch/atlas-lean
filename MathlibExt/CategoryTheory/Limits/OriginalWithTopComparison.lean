/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopDiagram

/-!
# A comparison of two diagrams with their original added endpoints

A natural transformation and a compatible map between the supplied cocone
points extend to the actual `WithTop` diagrams. The old components remain the
original transformation and the top component is the supplied map, not a
new colimit comparison.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe w u v

variable {O : Type w} [LinearOrder O] {C : Type u} [Category.{v} C]
  {F G : O ⥤ C} (s : Cocone F) (t : Cocone G)
  (α : F ⟶ G) (q : s.pt ⟶ t.pt)

/-- The old components are `α.app i`, and the added component is `q`. -/
def comparisonApp : ∀ i : WithTop O, (diagram s).obj i ⟶ (diagram t).obj i
  | none => q
  | some i => α.app i

variable (h : ∀ i, s.ι.app i ≫ q = α.app i ≫ t.ι.app i)

/-- A cocone comparison extends to the original diagrams adjoined at their supplied points. -/
def comparison : diagram s ⟶ diagram t where
  app := comparisonApp s t α q
  naturality := by
    intro i j p
    cases i using WithTop.recTopCoe with
    | top =>
      cases j using WithTop.recTopCoe with
      | top =>
        change 𝟙 s.pt ≫ q = q ≫ 𝟙 t.pt
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      | coe j => exact (WithTop.not_top_le_coe j (leOfHom p)).elim
    | coe i =>
      cases j using WithTop.recTopCoe with
      | top => exact h i
      | coe j =>
        let r : i ⟶ j := homOfLE (WithTop.coe_le_coe.mp (leOfHom p))
        exact α.naturality r

/-- At each old vertex the extended comparison is literally the old component. -/
theorem comparison_old (i : O) : (comparison s t α q h).app (i : WithTop O) = α.app i :=
  rfl

/-- At the added greatest vertex, the extended comparison is the supplied map. -/
theorem comparison_top : (comparison s t α q h).app ⊤ = q := rfl

/-- Each actual extended cocone leg is natural against the same endpoint comparison. -/
theorem comparison_endpoint (i : WithTop O) :
    (endpoint s).ι.app i ≫ q = (comparison s t α q h).app i ≫ (endpoint t).ι.app i :=
  (comparison s t α q h).naturality (homOfLE (le_top : i ≤ ⊤))

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
