/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.Topology.Category.CGWH.Colimits
import MathlibExt.Topology.Category.CGWH.CartesianClosed
import MathlibExt.Topology.Category.CGWH.Limits

/-!
# Clients of the native CGWH colimit and closed factories

The comparison maps, selected tensor, canonical braiding and generated
mapping object retain their original dictionaries and independent universes.
-/

open CategoryTheory CategoryTheory.Limits Topology MonoidalCategory
open scoped CGWH.limits

universe u v

noncomputable section

example : HasColimitsOfSize.{v, v} CGWH.{u, v} :=
  CGWH.instHasColimitsOfSize

example : HasLimitsOfSize.{v, v} CGWH.{u, v} :=
  inferInstance

example {J : Type v} [Category.{v} J] (F : J ⥤ CGWH.{u, v}) (j : J) :
    colimit.ι (F ⋙ CGWH.cgwhToTop) j ≫ CGWH.colimitComparisonFromTop F =
      CGWH.cgwhToTop.map (colimit.ι F j) :=
  CGWH.colimitComparisonFromTop_ι F j

example {J : Type v} [Category.{v} J] {F G : J ⥤ CGWH.{u, v}} (f : F ⟶ G) :
    colimMap (Functor.whiskerRight f CGWH.cgwhToTop) ≫ CGWH.colimitComparisonFromTop G =
      CGWH.colimitComparisonFromTop F ≫ CGWH.cgwhToTop.map (colimMap f) :=
  CGWH.colimitComparisonFromTop_naturality f

example {I : Type v} (X : I → CGWH.{u, v}) (i : I) :
    Sigma.ι (fun j ↦ CGWH.cgwhToTop.obj (X j)) i ≫
        (CGWH.coproductComparisonIso X).hom =
      CGWH.cgwhToTop.map (Sigma.ι X i) :=
  CGWH.coproductComparisonIso_ι X i

example {W X Y : CGWH.{u, v}} (i : W ⟶ X) (f : W ⟶ Y)
    (hi : IsClosedEmbedding (ConcreteCategory.hom (CGWH.cgwhToTop.map i))) :
    pushout.inl (CGWH.cgwhToTop.map i) (CGWH.cgwhToTop.map f) ≫
        (CGWH.pushoutClosedComparisonIso i f hi).hom =
      CGWH.cgwhToTop.map (pushout.inl i f) :=
  CGWH.pushoutClosedComparisonIso_hom_inl i f hi

example {W X Y : CGWH.{u, v}} (i : W ⟶ X) (f : W ⟶ Y)
    (hi : IsClosedEmbedding (ConcreteCategory.hom (CGWH.cgwhToTop.map i))) :
    pushout.inr (CGWH.cgwhToTop.map i) (CGWH.cgwhToTop.map f) ≫
        (CGWH.pushoutClosedComparisonIso i f hi).hom =
      CGWH.cgwhToTop.map (pushout.inr i f) :=
  CGWH.pushoutClosedComparisonIso_hom_inr i f hi

-- Tensor points and their braiding use the selected native cartesian product.
example {A B : CGWH.{u, v}} (a : A) (b : B) :
    CGWH.tensorEquivProd A B (CGWH.tensorMk a b) = (a, b) :=
  CGWH.tensorEquivProd_tensorMk a b

example {A B C : CGWH.{u, v}} (a : A) (b : B) (c : C) :
    (α_ A B C).inv (CGWH.tensorMk a (CGWH.tensorMk b c)) =
      CGWH.tensorMk (CGWH.tensorMk a b) c :=
  CGWH.associator_inv_tensorMk a b c

example {A B : CGWH.{u, v}} (a : A) (b : B) :
    letI : BraidedCategory CGWH.{u, v} := CGWH.cartesianBraidedCategory.{u, v}
    (β_ A B).hom (CGWH.tensorMk a b) = CGWH.tensorMk b a :=
  CGWH.tensorMk_braiding a b

example (A B : CGWH.{u, v}) : (ihom A).obj B = CGWH.internalHom A B :=
  CGWH.ihom_obj_eq_internalHom A B

example (A : CGWH.{u, v}) : tensorLeft A ⊣ CGWH.internalHomFunctor A :=
  CGWH.internalHomAdjunction A

example : MonoidalClosed CGWH.{u, v} :=
  CGWH.instMonoidalClosed

example {A Y B : CGWH.{u, v}} (f : A ⊗ Y ⟶ B) (z : (A ⊗ Y : CGWH.{u, v})) :
    (WithGeneratedByTopology.equiv
      (X := CompactlyGenerated.compactHausProbes.{u})
      (Y := ContinuousMapGeneratedBy CompactlyGenerated.compactHausProbes.{u} A B)
      (MonoidalClosed.curry f (CartesianMonoidalCategory.snd A Y z)) :
        ContinuousMapGeneratedBy CompactlyGenerated.compactHausProbes.{u} A B)
      (CartesianMonoidalCategory.fst A Y z) = f z :=
  CGWH.internalHom_curry_apply f z
