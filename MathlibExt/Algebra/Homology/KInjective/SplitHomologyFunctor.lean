/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.SplitHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# K-injective images of actual split complexes

An additive functor maps an actual splitting. Main's native split-homology
comparison identifies the original homology of that mapped complex with
the images of the source homology objects. If those actual images are
injective, the unbounded split-homology criterion gives K-injectivity.

A right adjoint whose left adjoint preserves monomorphisms supplies the
required object injectivity through the native adjunction lemma. Neither
the image functor's exactness nor general preservation of K-injectives is
used by this split-complex argument.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- For an additive `F : C → D`, an actual splitting of an unbounded
cochain complex `I`, and injective objects `F(Hⁿ(I))`, the actual mapped
complex is K-injective. The native split-homology isomorphism earns its
injective homology, and the mapped splitting supplies the criterion. -/
theorem isKInjective_map_of_splitting_injective_homology_image
    (F : C ⥤ D) [F.Additive] (I : CochainComplex C ℤ)
    (s : HomologicalComplex.Splitting I)
    [∀ n : ℤ, Injective (F.obj (I.homology n))] :
    ((F.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective := by
  letI : ∀ n : ℤ, Injective (((F.mapHomologicalComplex (.up ℤ)).obj I).homology n) :=
    fun n => Injective.of_iso (s.mapHomologyIso F n).symm inferInstance
  exact isKInjective_of_splitting_injective_homology
    ((F.mapHomologicalComplex (.up ℤ)).obj I) (s.map F)

/-- Let `F : C → D` be additive and right adjoint to a functor
`L : D → C` preserving monomorphisms. An actual split cochain complex
with injective homology maps to a K-injective complex: the native
adjunction object lemma gives injective `F(Hⁿ(I))`, then the actual
mapped splitting and homology comparison finish the construction. -/
theorem isKInjective_map_of_splitting_injective_homology_of_adjunction
    (F : C ⥤ D) [F.Additive] (L : D ⥤ C) [L.PreservesMonomorphisms]
    (adj : L ⊣ F) (I : CochainComplex C ℤ) (s : HomologicalComplex.Splitting I)
    [∀ n : ℤ, Injective (I.homology n)] :
    ((F.mapHomologicalComplex (.up ℤ)).obj I).IsKInjective := by
  letI : ∀ n : ℤ, Injective (F.obj (I.homology n)) := fun n =>
    adj.map_injective (I.homology n) inferInstance
  exact isKInjective_map_of_splitting_injective_homology_image F I s

end CochainComplex
