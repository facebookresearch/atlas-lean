/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowKInjective
public import MathlibExt.Algebra.Homology.KInjective.SplitHomologyFunctor

/-!
# K-injective coefficient images of the actual CE rows

Apply an additive coefficient functor to the literal physical row of an
integer CE model. Its original stored resolutions give the source
splitting, and the existing native split-homology comparison identifies
the mapped homology. Injectivity is required only of those actual
coefficient images, or supplied by an adjunction preserving monomorphisms
on the left.

The mapped row is a cochain complex. No new CE-resolution record or
augmentation quasi-isomorphism is asserted for a nonexact functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.CartanEilenbergResolutionInt

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : ChainComplex Cᵒᵖ ℤ} (Q : CartanEilenbergResolutionInt A)

/-- For the actual physical row of `Q` at resolution degree `r`, an
additive coefficient functor gives a K-injective cochain complex when
the objects obtained by applying it to the original row homology are
injective. The original CE fields construct the splitting; injectivity
of mapped homology follows from Main's actual comparison isomorphism. -/
theorem row_unop_map_isKInjective_of_injective_homology_image
    (F : C ⥤ D) [F.Additive] (r : ℤ)
    [∀ q : ℤ, Injective (F.obj ((((Q.bicomplex.flip).X r).unop).homology q))] :
    ((F.mapHomologicalComplex (.up ℤ)).obj (((Q.bicomplex.flip).X r).unop)).IsKInjective :=
  CochainComplex.isKInjective_map_of_splitting_injective_homology_image
    F (((Q.bicomplex.flip).X r).unop) (Q.rowMainSplitting r).unop

/-- If the additive coefficient functor is right adjoint to a functor
preserving monomorphisms, every original physical CE row maps to a
K-injective cochain complex. Original injective row homology is earned
from the CE resolutions; the native adjunction lemma supplies its
injective coefficient images. There is no original-input bound. -/
theorem row_unop_map_isKInjective_of_adjunction
    (F : C ⥤ D) [F.Additive] (L : D ⥤ C) [L.PreservesMonomorphisms]
    (adj : L ⊣ F) (r : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (((Q.bicomplex.flip).X r).unop)).IsKInjective := by
  letI : ∀ q : ℤ, Injective ((((Q.bicomplex.flip).X r).unop).homology q) := fun q =>
    Q.row_unop_injective_homology r q
  exact CochainComplex.isKInjective_map_of_splitting_injective_homology_of_adjunction
    F L adj (((Q.bicomplex.flip).X r).unop) (Q.rowMainSplitting r).unop

end CategoryTheory.CartanEilenbergResolutionInt
