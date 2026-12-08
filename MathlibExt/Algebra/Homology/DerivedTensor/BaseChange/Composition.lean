/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.DerivedProjection

/-!
# Composition of projective scalar extension and derived restriction

Native scalar-extension composition is earned from the actual extension-restriction
adjunctions. Applying its module comparisons in every cochain degree gives an actual complex
isomorphism with the native associativity law. Extended projective complexes retain their
bounds and projectivity, so this actual complex comparison yields coherent full-derived
fixed-tensor comparison, without scalar flatness or an assumed output tensor isomorphism.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor.BaseChange

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- Actual scalar extension by a composite is naturally the iterated cochain extension. -/
def extensionCompNatIso (f : R →+* S) (g : S →+* T) :
    extension (g.comp f) ≅ extension f ⋙ extension g :=
  NatIso.ofComponents
    (fun P => HomologicalComplex.Hom.isoOfComponents
      (fun i => (ModuleCat.extendScalarsComp f g).app (P.X i))
      (fun i j _ => (ModuleCat.extendScalarsComp f g).hom.naturality (P.d i j)))
    (fun {P P'} p => by
      ext i
      exact (ModuleCat.extendScalarsComp f g).hom.naturality (p.f i))

/-- The actual complex comparison of composite and iterated extension. -/
abbrev extensionCompIso (f : R →+* S) (g : S →+* T) (P : Complex R) :
    (extension (g.comp f)).obj P ≅ (extension g).obj ((extension f).obj P) :=
  (extensionCompNatIso f g).app P

/-- Native extension associativity holds on the actual cochain maps, in every degree. -/
theorem extensionComp_assoc (f : R →+* S) (g : S →+* T) (h : T →+* U) (P : Complex R) :
    (extensionCompIso (g.comp f) h P).hom ≫
        (extension h).map (extensionCompIso f g P).hom =
      (extensionCompIso f (h.comp g) P).hom ≫
        (extensionCompIso g h ((extension f).obj P)).hom := by
  ext i
  exact congrArg (fun α => α.app (P.X i)) (ModuleCat.extendScalars_assoc f g h)

/-- Exact scalar restriction by a composite is naturally iterated cochain restriction. -/
def restrictionCompNatIso (f : R →+* S) (g : S →+* T) :
    restriction (g.comp f) ≅ restriction g ⋙ restriction f :=
  NatIso.ofComponents
    (fun L => HomologicalComplex.Hom.isoOfComponents
      (fun i => (ModuleCat.restrictScalarsComp f g).app (L.X i))
      (fun i j _ => (ModuleCat.restrictScalarsComp f g).hom.naturality (L.d i j)))
    (fun {L L'} p => by
      ext i
      exact (ModuleCat.restrictScalarsComp f g).hom.naturality (p.f i))

variable [HasDerivedCategory (ModuleCat.{u} R)] [HasDerivedCategory (ModuleCat.{u} S)]
  [HasDerivedCategory (ModuleCat.{u} T)]

/-- Full-derived scalar restriction respects ring-homomorphism composition. The actual
coefficient complex may be unbounded, and the comparison comes from exact native restriction. -/
def derivedRestrictionComp (f : R →+* S) (g : S →+* T) :
    derivedRestriction (g.comp f) ≅ derivedRestriction g ⋙ derivedRestriction f := by
  let A := restriction (g.comp f) ⋙ DerivedCategory.Q
  let B := restriction g ⋙ restriction f ⋙ DerivedCategory.Q
  let F := derivedRestriction g ⋙ derivedRestriction f
  letI : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{u} T))
      (HomologicalComplex.quasiIso (ModuleCat.{u} T) (ComplexShape.up ℤ)) B F :=
    ⟨Functor.isoWhiskerRight (derivedRestrictionComputation g) (derivedRestriction f) ≪≫
      Functor.isoWhiskerLeft (restriction g) (derivedRestrictionComputation f)⟩
  exact Localization.liftNatIso (DerivedCategory.Q (C := ModuleCat.{u} T))
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (ComplexShape.up ℤ)) A B _ F
    (Functor.isoWhiskerRight (restrictionCompNatIso f g) DerivedCategory.Q)

/-- Native exact restriction of scalars by the identity localizes to the identity functor. -/
def derivedRestrictionId : derivedRestriction (RingHom.id R) ≅
    𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (restriction (RingHom.id R) ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
    (Functor.isoWhiskerRight
      (NatIso.ofComponents
        (fun P => HomologicalComplex.Hom.isoOfComponents
          (fun i => (ModuleCat.restrictScalarsId R).app (P.X i))
          (fun i j _ => (ModuleCat.restrictScalarsId R).hom.naturality (P.d i j)))
        (fun {P P'} p => by ext i; exact (ModuleCat.restrictScalarsId R).hom.naturality (p.f i)))
      DerivedCategory.Q ≪≫ Functor.leftUnitor DerivedCategory.Q)

/-- The twice-extended projective complex constructs a genuine full-derived tensor functor.
Its projectivity and support are earned at both extension steps. -/
def nestedBaseChangedTensor (f : R →+* S) (g : S →+* T) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory (ModuleCat.{u} T) ⥤ DerivedCategory (ModuleCat.{u} T) := by
  letI : ((extension f).obj P).IsStrictlyLE d := extended_isStrictlyLE.{u, u, 0} f P d
  letI : ∀ i : ℤ, Projective (((extension f).obj P).X i) :=
    fun i => extended_term_projective.{u, u, 0} f P i
  exact baseChangedTensor g ((extension f).obj P) d

/-- Composite and iterated scalar extension yield naturally isomorphic fixed-tensor functors
on all derived target coefficients. The comparison is the actual cochain extension iso,
transported as a genuine tensor homotopy equivalence. -/
def baseChangedTensorCompIso (f : R →+* S) (g : S →+* T) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    baseChangedTensor (g.comp f) P d ≅ nestedBaseChangedTensor f g P d := by
  letI := extended_uniform_isKFlat (g.comp f) P d
  letI : ((extension f).obj P).IsStrictlyLE d := extended_isStrictlyLE.{u, u, 0} f P d
  letI : ∀ i : ℤ, Projective (((extension f).obj P).X i) :=
    fun i => extended_term_projective.{u, u, 0} f P i
  letI := extended_uniform_isKFlat g ((extension f).obj P) d
  exact localizedTensorHomotopyEquivIso (HomotopyEquiv.ofIso (extensionCompIso f g P))

end ModuleCat.DerivedTensor.BaseChange
