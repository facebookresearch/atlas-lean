/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Filtration.Basic

/-!
# Exhaustion of a filtration with full top

If the top inclusion of a filtration is an isomorphism, its structure
maps exhibit the underlying object as the colimit of the filtration
diagram. The comparison applies in any category and uses the actual
inclusion, so filtered morphisms induce their given underlying maps on
these colimits.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Filtration

variable {C : Type u} [Category.{v} C] {I : Type w} [Preorder I] [OrderTop I]
  {X : C} (F : Filtration X I) [IsIso (F.ι.app (⊤ : I))]

/-- **Cocone of filtration inclusions.** The structure maps of a filtration
$F_i\hookrightarrow X$ form a cocone with vertex $X$.

Source: derived here. -/
def fullTopCocone : Cocone F.diagram where
  pt := X
  ι := F.ι

/-- **Exhaustion from a full top.** If $F_{\top}\to X$ is an isomorphism, the
inclusion cocone is a colimit. Every cut maps to the top, and the inverse
top inclusion determines the unique map from $X$ to any other cocone.

Source: derived here. -/
def fullTopCoconeIsColimit : IsColimit (fullTopCocone F) where
  desc s := inv (F.ι.app (⊤ : I)) ≫ s.ι.app (⊤ : I)
  fac s i := by
    let f : i ⟶ (⊤ : I) := homOfLE le_top
    have hF : F.diagram.map f ≫ F.ι.app (⊤ : I) = F.ι.app i := by
      simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
    change F.ι.app i ≫ (inv (F.ι.app (⊤ : I)) ≫ s.ι.app (⊤ : I)) = s.ι.app i
    rw [← hF, Category.assoc, IsIso.hom_inv_id_assoc]
    exact s.w f
  uniq s m hm := by
    apply (cancel_epi (F.ι.app (⊤ : I))).1
    change F.ι.app (⊤ : I) ≫ m =
      F.ι.app (⊤ : I) ≫ (inv (F.ι.app (⊤ : I)) ≫ s.ι.app (⊤ : I))
    rw [IsIso.hom_inv_id_assoc]
    exact hm (⊤ : I)

/-- **Colimit map of a filtered morphism.** Given a morphism $f:F\to G$ of filtered
objects and a full top of $F$, the colimit map defined by its step maps followed by
the inclusions of $G$ is exactly the given underlying map $f:X\to Y$.

Source: derived here. -/
theorem fullTopCocone_filteredMap_desc {F G : FilteredObject C I} (f : F ⟶ G)
    [IsIso (F.filtration.ι.app (⊤ : I))] :
    (fullTopCoconeIsColimit F.filtration).desc
        { pt := G.X, ι := f.natTrans ≫ G.filtration.ι } = f.hom := by
  apply (cancel_epi (F.filtration.ι.app (⊤ : I))).1
  rw [(fullTopCoconeIsColimit F.filtration).fac]
  exact f.comm (⊤ : I)

end CategoryTheory.Filtration
