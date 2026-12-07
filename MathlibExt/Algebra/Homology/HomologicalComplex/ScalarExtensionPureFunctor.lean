/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCoefficientBifunctor
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionHomology

/-!
# Native scalar extension on the actual pure and projective-flat categories

Flat original terms and flat native homology define a full category.
An arbitrary scalar homomorphism sends it to the analogous target
category: flatness of the terms follows from native module base
change, and flatness of homology follows from the earned comparison.

The projective-flat subcategory retains its actual term projectivity
via the native adjunction. Its underlying maps are unchanged native
scalar-extension chain maps. These are categories of actual complexes,
not containers for a supplied homology comparison or output law.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.ChangeOfRings

universe u v w a b

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R
local notation "MS" => ModuleCat.{max u v w} S
local notation "ChR" => ChainComplex MR ℕ
local notation "ChS" => ChainComplex MS ℕ

/-- Flat original terms stay flat over the actual target scalar ring. -/
theorem extension_terms_flat (f : R →+* S) (K : ChR)
    (hX : ∀ n : ℕ, Module.Flat R (K.X n)) (n : ℕ) :
    Module.Flat S (((extension f).obj K).X n) := by
  letI : Algebra R S := f.toAlgebra
  letI : Module.Flat R (K.X n) := hX n
  change Module.Flat S (S ⊗[R] K.X n)
  infer_instance

/-- Native scalar extension sends the full pure-complex category to its target counterpart. -/
def extendPureFunctor (f : R →+* S) :
    FlatCoefficient.Eligible.{u, max v w} R ⥤ FlatCoefficient.Eligible.{v, max u w} S :=
  (FlatCoefficient.eligible S).lift
    ((FlatCoefficient.eligible R).ι ⋙ extension f) (fun K =>
      ⟨extension_terms_flat f K.obj K.property.1,
        scalarExtension_homology_flat f K.obj K.property.1 K.property.2⟩)

/-- The target category retains the actual native scalar-extended complex. -/
@[simp] theorem extendPureFunctor_obj (f : R →+* S)
    (K : FlatCoefficient.Eligible.{u, max v w} R) :
    ((extendPureFunctor f).obj K).obj = (extension f).obj K.obj := rfl

/-- Its actual map is the native scalar extension of the original chain map. -/
@[simp] theorem extendPureFunctor_map (f : R →+* S)
    {K L : FlatCoefficient.Eligible.{u, max v w} R} (g : K ⟶ L) :
    ((extendPureFunctor f).map g).hom = (extension f).map g.hom := rfl

/-- Homology after scalar extension and native extension of original homology are naturally isomorphic. -/
def pureHomologyNatIso (f : R →+* S) (n : ℕ) :
    extendPureFunctor f ⋙ (FlatCoefficient.eligible S).ι ⋙
        HomologicalComplex.homologyFunctor MS (.down ℕ) n ≅
      (FlatCoefficient.eligible R).ι ⋙
        HomologicalComplex.homologyFunctor MR (.down ℕ) n ⋙ ModuleCat.extendScalars f :=
  NatIso.ofComponents
    (fun K => scalarExtensionHomologyIso f K.obj K.property.1 K.property.2 n)
    (fun {K L} g => scalarExtensionHomologyIso_naturality f
      K.property.1 K.property.2 L.property.1 L.property.2 g.hom n)

/-- Every component is the actual earned S-linear native homology comparison. -/
@[simp] theorem pureHomologyNatIso_app (f : R →+* S)
    (K : FlatCoefficient.Eligible.{u, max v w} R) (n : ℕ) :
    (pureHomologyNatIso f n).app K =
      scalarExtensionHomologyIso f K.obj K.property.1 K.property.2 n := rfl

/-- The actual projective term and flat native homology input on a complex. -/
def projectiveEligible (A : Type a) [CommRing A] :
    ObjectProperty (ChainComplex (ModuleCat.{b} A) ℕ) := fun K =>
  (∀ n : ℕ, Projective (K.X n)) ∧ (∀ n : ℕ, Module.Flat A (K.homology n))

/-- The native full category selected by the original projective-flat coefficient input. -/
abbrev ProjectiveEligible (A : Type a) [CommRing A] :=
  (projectiveEligible.{a, b} A).FullSubcategory

/-- Actual projective terms earn entry into the pure-complex category. -/
def projectiveIntoPure :
    ProjectiveEligible.{u, max u v w} R ⥤ FlatCoefficient.Eligible.{u, max v w} R :=
  (FlatCoefficient.eligible R).lift (projectiveEligible R).ι (fun K =>
    ⟨HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective K.obj K.property.1,
      K.property.2⟩)

/-- Arbitrary native scalar extension preserves the whole original projective-flat input. -/
def extendProjectiveFunctor (f : R →+* S) :
    ProjectiveEligible.{u, max u v w} R ⥤ ProjectiveEligible.{v, max u v w} S :=
  (projectiveEligible S).lift
    ((projectiveEligible R).ι ⋙ extension f) (fun K =>
      ⟨scalarExtension_terms_projective f K.obj K.property.1,
        scalarExtension_homology_flat f K.obj
          (HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective K.obj K.property.1)
          K.property.2⟩)

/-- The actual extended projective object is the native extended complex. -/
@[simp] theorem extendProjectiveFunctor_obj (f : R →+* S)
    (K : ProjectiveEligible.{u, max u v w} R) :
    ((extendProjectiveFunctor f).obj K).obj = (extension f).obj K.obj := rfl

/-- The actual extended projective map retains the original native scalar-extension map. -/
@[simp] theorem extendProjectiveFunctor_map (f : R →+* S)
    {K L : ProjectiveEligible.{u, max u v w} R} (g : K ⟶ L) :
    ((extendProjectiveFunctor f).map g).hom = (extension f).map g.hom := rfl

/-- The projective-flat homology natural isomorphism is earned from the actual source properties. -/
def projectiveHomologyNatIso (f : R →+* S) (n : ℕ) :
    extendProjectiveFunctor f ⋙ (projectiveEligible S).ι ⋙
        HomologicalComplex.homologyFunctor MS (.down ℕ) n ≅
      (projectiveEligible R).ι ⋙
        HomologicalComplex.homologyFunctor MR (.down ℕ) n ⋙ ModuleCat.extendScalars f :=
  NatIso.ofComponents
    (fun K => scalarExtensionHomologyIso f K.obj
      (HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective K.obj K.property.1)
      K.property.2 n)
    (fun {K L} g => scalarExtensionHomologyIso_naturality f
      (HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective K.obj K.property.1)
      K.property.2
      (HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective L.obj L.property.1)
      L.property.2 g.hom n)

/-- Its component is the native comparison, with projectivity used only to earn term flatness. -/
@[simp] theorem projectiveHomologyNatIso_app (f : R →+* S)
    (K : ProjectiveEligible.{u, max u v w} R) (n : ℕ) :
    (projectiveHomologyNatIso f n).app K =
      scalarExtensionHomologyIso f K.obj
        (HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective K.obj K.property.1)
        K.property.2 n := rfl

end HomologicalComplex.ScalarBaseChange
