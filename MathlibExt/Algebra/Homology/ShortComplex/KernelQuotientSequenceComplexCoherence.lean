/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleKernelQuotientRowComposition
public import MathlibExt.Algebra.Homology.ShortComplex.SequenceFunctorComplexShortExact

/-!
# Original kernel-quotient SES functors on arbitrary-shape complexes

An actual additive short-complex functor L with genuine objectwise ShortExact
values gives native component complexes and an earned degreewise SES. This
file applies exact source/coefficient naturality to those actual sequence maps
and records native homology connecting-map composition. It introduces no
operator/complex factory or expected homology decomposition; concrete kernel-
quotient row functors can be used only after their actual additivity is proved.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} (c : ComplexShape ι)
  (L : C ⥤ ShortComplex D) [L.Additive]
  (hL : ∀ X : C, (L.obj X).ShortExact)

/-- **The actual assembled sequence map respects identity original complex maps.**
For actual K:HomologicalComplex C c and additive L with genuine hL, each
component of sequenceFunctorComplexMap(id K) is the native identity complex
map. The assembled short exact sequence is the same original component model,
with no copied differential or expected complex isomorphism.

Source: derived here.
-/
theorem sequenceFunctorComplexMap_id (K : HomologicalComplex C c) :
    sequenceFunctorComplexMap c L (𝟙 K) = 𝟙 (sequenceFunctorComplex c L K) := by
  apply ShortComplex.hom_ext
  all_goals exact Functor.map_id _ K

/-- **Actual assembled original complex sequence maps respect source composition.**
For f:K→K',g:K'→K'', the native three component functors preserve f;g.
Thus sequenceFunctorComplexMap(f;g)=sequenceFunctorComplexMap(f);sequenceFunctorComplexMap(g).
Original degreewise SES data and all differential signs remain unchanged.

Source: derived here.
-/
theorem sequenceFunctorComplexMap_comp
    {K K' K'' : HomologicalComplex C c} (f : K ⟶ K') (g : K' ⟶ K'') :
    sequenceFunctorComplexMap c L (f ≫ g) =
      sequenceFunctorComplexMap c L f ≫ sequenceFunctorComplexMap c L g := by
  apply ShortComplex.hom_ext
  all_goals exact Functor.map_comp _ f g

/-- **Actual native homology δ naturality is coherent under composed original complex maps.**
For f:K→K',g:K'→K'' and hij:c.Rel i j, the connecting map of the
assembled genuine sequence at K commutes with the homology maps of f;g.
Their assembled source morphism is the same composite by native functoriality,
so no expected homology or connecting-map square is assumed.

Source: derived here.
-/
theorem sequenceFunctorComplex_delta_composed_naturality
    {K K' K'' : HomologicalComplex C c} (f : K ⟶ K') (g : K' ⟶ K'')
    (i j : ι) (hij : c.Rel i j) :
    (sequenceFunctorComplex_shortExact c L hL K).δ i j hij ≫
        HomologicalComplex.homologyMap
          (sequenceFunctorComplexMap c L f ≫ sequenceFunctorComplexMap c L g).τ₁ j =
      HomologicalComplex.homologyMap
          (sequenceFunctorComplexMap c L f ≫ sequenceFunctorComplexMap c L g).τ₃ i ≫
        (sequenceFunctorComplex_shortExact c L hL K'').δ i j hij := by
  rw [← sequenceFunctorComplexMap_comp c L f g]
  exact sequenceFunctorComplex_delta_naturality c L hL (f ≫ g) i j hij

end CategoryTheory.ShortComplex
