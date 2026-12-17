/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalSequenceCoefficientRectangles

/-!
# Coefficient-natural transformations of original sequence homology

The functor first reads the original short exact sequence term, then applies the
coefficient functor to the ordinary complex, and then takes native homology.
An actual coefficient transformation gives the three natural homology
transformations. The native mapped connecting maps form a natural transformation
between the last and first sequence-homology functors. Its coefficient square is
an equality of natural transformations whose components are actual native maps.
Composition in these formulas uses diagram order \(a\,;\,b\): first \(a\), then \(b\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.HomologySequence

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} (c : ComplexShape I)
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Coefficient first homology functor on original sequences.**

The actual object is \(H_i(F_c(S_1))\), on the original sequence category.

Source: derived here.
-/
def coefficientSequenceHomologyFirst (i : I) : OriginalShortExactSequences C c ⥤ D :=
  (ShortComplex.shortExact (HomologicalComplex C c)).ι ⋙ ShortComplex.π₁ ⋙
    F.mapHomologicalComplex c ⋙ homologyFunctor D c i

/-- **Coefficient middle homology functor on original sequences.**

The actual object is \(H_i(F_c(S_2))\), on the original sequence category.

Source: derived here.
-/
def coefficientSequenceHomologyMiddle (i : I) : OriginalShortExactSequences C c ⥤ D :=
  (ShortComplex.shortExact (HomologicalComplex C c)).ι ⋙ ShortComplex.π₂ ⋙
    F.mapHomologicalComplex c ⋙ homologyFunctor D c i

/-- **Coefficient last homology functor on original sequences.**

The actual object is \(H_i(F_c(S_3))\), on the original sequence category.

Source: derived here.
-/
def coefficientSequenceHomologyLast (i : I) : OriginalShortExactSequences C c ⥤ D :=
  (ShortComplex.shortExact (HomologicalComplex C c)).ι ⋙ ShortComplex.π₃ ⋙
    F.mapHomologicalComplex c ⋙ homologyFunctor D c i

/-- **Actual coefficient transformation on first sequence homology.**

For \(η:F\to G\), the component is the actual
\(H_i((η_c)_{S_1})\).

Source: derived here.
-/
def coefficientSequenceHomologyFirstMap (η : F ⟶ G) (i : I) :
    coefficientSequenceHomologyFirst c F i ⟶ coefficientSequenceHomologyFirst c G i where
  app S := homologyMap ((NatTrans.mapHomologicalComplex η c).app S.obj.X₁) i
  naturality φ := sequenceCoefficientMap_homology_first F G η φ.hom i

/-- **Actual coefficient transformation on middle sequence homology.**

For \(η:F\to G\), the component is the actual
\(H_i((η_c)_{S_2})\).

Source: derived here.
-/
def coefficientSequenceHomologyMiddleMap (η : F ⟶ G) (i : I) :
    coefficientSequenceHomologyMiddle c F i ⟶ coefficientSequenceHomologyMiddle c G i where
  app S := homologyMap ((NatTrans.mapHomologicalComplex η c).app S.obj.X₂) i
  naturality φ := sequenceCoefficientMap_homology_middle F G η φ.hom i

/-- **Actual coefficient transformation on last sequence homology.**

For \(η:F\to G\), the component is the actual
\(H_i((η_c)_{S_3})\).

Source: derived here.
-/
def coefficientSequenceHomologyLastMap (η : F ⟶ G) (i : I) :
    coefficientSequenceHomologyLast c F i ⟶ coefficientSequenceHomologyLast c G i where
  app S := homologyMap ((NatTrans.mapHomologicalComplex η c).app S.obj.X₃) i
  naturality φ := sequenceCoefficientMap_homology_last F G η φ.hom i

/-- **Actual mapped connecting transformation on original sequences.**

For \(c(i,j)\), the component is \(\delta_{F_c(S)}\), the native boundary
of the actual mapped short exact sequence.

Source: derived here.
-/
def coefficientSequenceConnecting (i j : I) (hij : c.Rel i j) :
    coefficientSequenceHomologyLast c F i ⟶ coefficientSequenceHomologyFirst c F j where
  app S := (exactFunctorShortExact F S.property).δ i j hij
  naturality φ :=
    (δ_naturality (sequenceCoefficientMap F φ.hom)
      (exactFunctorShortExact F _) (exactFunctorShortExact F _) i j hij).symm

/-- **Coefficient-natural connecting square as actual transformations.**

For \(c(i,j)\),
\(\delta_F\,;\,H_j(η_1)=H_i(η_3)\,;\,\delta_G\)
holds as an equality of natural transformations on original sequences.

Source: derived here.
-/
theorem coefficientSequenceConnecting_naturality (η : F ⟶ G)
    (i j : I) (hij : c.Rel i j) :
    coefficientSequenceConnecting c F i j hij ≫ coefficientSequenceHomologyFirstMap c F G η j =
      coefficientSequenceHomologyLastMap c F G η i ≫ coefficientSequenceConnecting c G i j hij := by
  ext S
  exact exactFunctorCoefficientSequenceMap_δ F G S.property η i j hij

/-- **First coefficient homology transformations compose on the original terms.**

For \(η:F\to G\), \(θ:G\to H\),
\(H_i((η\,;\,θ)_{S_1})=H_i(η_{S_1})\,;\,H_i(θ_{S_1})\).

Source: derived here.
-/
theorem coefficientSequenceHomologyFirstMap_comp
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (η : F ⟶ G) (θ : G ⟶ H) (i : I) :
    coefficientSequenceHomologyFirstMap c F H (η ≫ θ) i =
      coefficientSequenceHomologyFirstMap c F G η i ≫
        coefficientSequenceHomologyFirstMap c G H θ i := by
  ext S
  change homologyMap ((NatTrans.mapHomologicalComplex (η ≫ θ) c).app S.obj.X₁) i = _
  rw [NatTrans.mapHomologicalComplex_comp]
  exact homologyMap_comp _ _ _

/-- **Last coefficient homology transformations compose on the original terms.**

For \(η:F\to G\), \(θ:G\to H\),
\(H_i((η\,;\,θ)_{S_3})=H_i(η_{S_3})\,;\,H_i(θ_{S_3})\).

Source: derived here.
-/
theorem coefficientSequenceHomologyLastMap_comp
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (η : F ⟶ G) (θ : G ⟶ H) (i : I) :
    coefficientSequenceHomologyLastMap c F H (η ≫ θ) i =
      coefficientSequenceHomologyLastMap c F G η i ≫
        coefficientSequenceHomologyLastMap c G H θ i := by
  ext S
  change homologyMap ((NatTrans.mapHomologicalComplex (η ≫ θ) c).app S.obj.X₃) i = _
  rw [NatTrans.mapHomologicalComplex_comp]
  exact homologyMap_comp _ _ _

end HomologicalComplex.HomologySequence
