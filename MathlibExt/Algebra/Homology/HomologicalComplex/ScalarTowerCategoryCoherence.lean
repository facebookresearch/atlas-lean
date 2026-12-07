/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionComposition
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionIdentity

/-!
# Scalar-tower coherence on actual pure and projective-flat categories

The actual balanced scalar composition isomorphism lifts to the
native full categories of pure and projective-flat complexes.
Identity scalar cancellation lifts as well. Every component remains
the actual native complex comparison, while the object properties
are earned by the existing scalar-extension functors.

The resulting natural isomorphisms need no scalar-flatness or
supplied output comparison and retain independent original worlds.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w x

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]

/-- Direct and successive scalar extension agree on the actual pure-complex category. -/
def pureExtensionCompIso (f : R →+* S) (g : S →+* T) :
    extendPureFunctor.{u, w, max v x} (g.comp f) ≅
      extendPureFunctor.{u, v, max w x} f ⋙ extendPureFunctor.{v, w, max u x} g :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk (extensionCompComplexIso f g K.obj))
    (fun {K L} h => by
      apply (FlatCoefficient.eligible T).ι.map_injective
      exact extensionCompComplexIso_naturality f g h.hom)

/-- The actual pure-category component is the original balanced complex comparison. -/
@[simp] theorem pureExtensionCompIso_hom (f : R →+* S) (g : S →+* T)
    (K : FlatCoefficient.Eligible.{u, max v w x} R) :
    ((pureExtensionCompIso f g).hom.app K).hom = (extensionCompComplexIso f g K.obj).hom := rfl

/-- The inverse pure-category component is the actual inverse complex comparison. -/
@[simp] theorem pureExtensionCompIso_inv (f : R →+* S) (g : S →+* T)
    (K : FlatCoefficient.Eligible.{u, max v w x} R) :
    ((pureExtensionCompIso f g).inv.app K).hom = (extensionCompComplexIso f g K.obj).inv := rfl

/-- Direct and successive scalar extension agree on the actual projective-flat category. -/
def projectiveExtensionCompIso (f : R →+* S) (g : S →+* T) :
    extendProjectiveFunctor.{u, w, max v x} (g.comp f) ≅
      extendProjectiveFunctor.{u, v, max w x} f ⋙ extendProjectiveFunctor.{v, w, max u x} g :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk (extensionCompComplexIso f g K.obj))
    (fun {K L} h => by
      apply (projectiveEligible T).ι.map_injective
      exact extensionCompComplexIso_naturality f g h.hom)

/-- The actual projective-category component retains the balanced comparison on the original complex. -/
@[simp] theorem projectiveExtensionCompIso_hom (f : R →+* S) (g : S →+* T)
    (K : ProjectiveEligible.{u, max u v w x} R) :
    ((projectiveExtensionCompIso f g).hom.app K).hom = (extensionCompComplexIso f g K.obj).hom := rfl

/-- The actual inverse projective-category component retains the inverse native comparison. -/
@[simp] theorem projectiveExtensionCompIso_inv (f : R →+* S) (g : S →+* T)
    (K : ProjectiveEligible.{u, max u v w x} R) :
    ((projectiveExtensionCompIso f g).inv.app K).hom = (extensionCompComplexIso f g K.obj).inv := rfl

end HomologicalComplex.ScalarBaseChange

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} [CommRing R]

/-- The actual identity scalar functor is the identity of the full pure-complex category. -/
def pureExtensionIdIso :
    extendPureFunctor.{u, u, v} (RingHom.id R) ≅ 𝟭 (FlatCoefficient.Eligible.{u, v} R) :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk (extensionIdComplexIso K.obj))
    (fun {K L} h => by
      apply (FlatCoefficient.eligible R).ι.map_injective
      exact extensionIdComplexIso_naturality h.hom)

/-- Identity pure-category cancellation retains the actual underlying complex cancellation. -/
@[simp] theorem pureExtensionIdIso_hom (K : FlatCoefficient.Eligible.{u, v} R) :
    (pureExtensionIdIso.hom.app K).hom = (extensionIdComplexIso K.obj).hom := rfl

/-- The actual identity scalar functor is identity on the original projective-flat category. -/
def projectiveExtensionIdIso :
    extendProjectiveFunctor.{u, u, v} (RingHom.id R) ≅
      𝟭 (ProjectiveEligible.{u, max u v} R) :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk (extensionIdComplexIso K.obj))
    (fun {K L} h => by
      apply (projectiveEligible R).ι.map_injective
      exact extensionIdComplexIso_naturality h.hom)

/-- Identity projective-category cancellation retains the actual native complex cancellation. -/
@[simp] theorem projectiveExtensionIdIso_hom (K : ProjectiveEligible.{u, max u v} R) :
    (projectiveExtensionIdIso.hom.app K).hom = (extensionIdComplexIso K.obj).hom := rfl

end HomologicalComplex.ScalarBaseChange
