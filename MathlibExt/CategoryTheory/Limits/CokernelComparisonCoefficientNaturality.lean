/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelComparisons

/-!
# Native cokernel comparison naturality under actual coefficient transformations

For zero-preserving F,G:C→D and an actual τ:F→G, native cokernel.map
of τ(X),τ(Y) intertwines κF:coker(Ff)→F(coker f) with κG. The square
comes from τ naturality on the original cokernel projection, not an expected
comparison result. Actual original arrow squares commute with these coefficient
maps, giving source/coefficient interchange on the original native cokernel objects.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ : F ⟶ G) {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)]

/-- **The actual coefficient transformation intertwines native original cokernel comparisons.**
For τ and f, precompose with native π(Ff). Both sides reduce to
F(πf);τ_Q=τ_Y;G(πf), original τ naturality. Epimorphic π(Ff) earns
the actual comparison square, preserving original direction and cokernel objects
without an expected comparison model or coefficient exactness premise.

Source: derived here.
-/
@[reassoc] theorem cokernelComparison_natTrans :
    cokernelComparison f F ≫ τ.app (cokernel f) =
      cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        cokernelComparison f G := by
  apply (cancel_epi (cokernel.π (F.map f))).mp
  simp only [Category.assoc, cokernel.π_map_assoc,
    π_comp_cokernelComparison, π_comp_cokernelComparison_assoc]
  exact τ.naturality (cokernel.π f)

variable {X' Y' : C} (g : X' ⟶ Y') [HasCokernel g]
  [HasCokernel (F.map g)] [HasCokernel (G.map g)]
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)

/-- **Actual source-arrow and coefficient transformations commute on native cokernel maps.**
For original f,g,p,q and τ, first map the original square under F then
change coefficients at g. This equals change coefficients at f then map the
original square under G. Native cokernel projections reduce the equality to
τ naturality on the original q, retaining all original source/coefficient maps.

Source: derived here.
-/
@[reassoc] theorem cokernelMap_source_coefficient_interchange :
    cokernel.map (F.map f) (F.map g) (F.map p) (F.map q)
        (by rw [← F.map_comp, hpq, F.map_comp]) ≫
      cokernel.map (F.map g) (G.map g) (τ.app X') (τ.app Y') (τ.naturality g) =
    cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
      cokernel.map (G.map f) (G.map g) (G.map p) (G.map q)
        (by rw [← G.map_comp, hpq, G.map_comp]) := by
  apply (cancel_epi (cokernel.π (F.map f))).mp
  simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc]
  exact congrArg (fun t => t ≫ cokernel.π (G.map g)) (τ.naturality q)

end CategoryTheory.Limits.WeightedKernel
