/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.ChainScalarComposition
public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ScalarTorAction

/-!
# The actual three-ring coefficient functor

For R→S→T and an arbitrary T-module N, extend an S input to T, tensor with N and restrict
along R→T. Native scalar-restriction composition and the existing balanced tensor
comparison identify this actual functor with tensor over S by restricted N, followed by
restriction to R. The comparison preserves input maps and T-linear coefficient maps.

Ordinary left derivation of this earned functor isomorphism compares the two S-stage
outer Tor names. It does not identify them with outer Tor over T of a new inner T-Tor
module, and no flatness of either scalar extension is required.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Tensor over T and restrict along the actual composite scalar map. -/
abbrev targetCoefficient (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T) :
    ModuleCat.{u} T ⥤ ModuleCat.{u} R := coefficientTensor (g.comp f) N

/-- The actual S-stage coefficient operation through T, with arbitrary T coefficient N. -/
abbrev stageCoefficient (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R := scalarExtension g ⋙ targetCoefficient f g N

instance stageCoefficient_additive (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T) :
    (stageCoefficient f g N).Additive := by
  letI := scalarExtension_additive g
  infer_instance

/-- Actual scalar extension, tensor and exact restriction make the stage operation right exact. -/
theorem stageCoefficient_preservesFiniteColimits (f : R →+* S) (g : S →+* T)
    (N : ModuleCat.{u} T) : PreservesFiniteColimits (stageCoefficient f g N) := by
  letI := scalarExtension_preservesFiniteColimits g
  letI := coefficientTensor_preservesFiniteColimits (g.comp f) N
  infer_instance

/-- The actual coefficient transformation induced by a T-linear coefficient map. -/
def stageCoefficientMap (f : R →+* S) (g : S →+* T) {N N' : ModuleCat.{u} T}
    (h : N ⟶ N') : stageCoefficient f g N ⟶ stageCoefficient f g N' :=
  whiskerLeft (scalarExtension g) (coefficientTransformation (g.comp f) h)

/-- The native restriction and balanced tensor comparisons identify the actual S-stage operation. -/
def stageCoefficientIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T) :
    stageCoefficient f g N ≅ coefficientTensor f ((ModuleCat.restrictScalars g).obj N) :=
  NatIso.ofComponents
    (fun X => (ModuleCat.restrictScalarsComp f g).app (N ⊗ ((scalarExtension g).obj X)) ≪≫
      (ModuleCat.restrictScalars f).mapIso ((ordinaryCompositeIso g N).app X))
    (fun {X X'} ν => by
      let v := ((curriedTensor (ModuleCat.{u} T)).obj N).map ((scalarExtension g).map ν)
      have h₁ := (ModuleCat.restrictScalarsComp f g).hom.naturality v
      have h₂ := congrArg (ModuleCat.restrictScalars f).map
        ((ordinaryCompositeIso g N).hom.naturality ν)
      simp only [Functor.map_comp] at h₂
      change (ModuleCat.restrictScalars (g.comp f)).map v ≫ (_ ≫ _) = (_ ≫ _) ≫ _
      rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc])

/-- The actual three-ring coefficient comparison preserves every T-linear coefficient map. -/
theorem stageCoefficientIso_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') :
    stageCoefficientMap f g h ≫ (stageCoefficientIso f g N').hom =
      (stageCoefficientIso f g N).hom ≫
        coefficientTransformation f ((ModuleCat.restrictScalars g).map h) := by
  apply NatTrans.ext
  funext X
  let v := ((curriedTensor (ModuleCat.{u} T)).map h).app ((scalarExtension g).obj X)
  have h₁ := (ModuleCat.restrictScalarsComp f g).hom.naturality v
  have h₂ := congrArg (ModuleCat.restrictScalars f).map
    (congrArg (fun τ => τ.app X) (ordinaryCompositeIso_coefficient_naturality g h))
  simp only [Functor.map_comp] at h₂
  change (ModuleCat.restrictScalars (g.comp f)).map v ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

/-- Deriving the earned actual coefficient isomorphism compares the two S-stage outer Tor functors. -/
def stageCoefficientDerivedIso (f : R →+* S) (g : S →+* T)
    (N : ModuleCat.{u} T) (p : ℕ) :
    (stageCoefficient f g N).leftDerived p ≅
      outerCoefficientTor f ((ModuleCat.restrictScalars g).obj N) p :=
  NatIso.leftDerived (stageCoefficientIso f g N) p

/-- The derived S-stage comparison preserves the actual derived coefficient transformations. -/
theorem stageCoefficientDerivedIso_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') (p : ℕ) :
    NatTrans.leftDerived (stageCoefficientMap f g h) p ≫ (stageCoefficientDerivedIso f g N' p).hom =
      (stageCoefficientDerivedIso f g N p).hom ≫
        NatTrans.leftDerived (coefficientTransformation f ((ModuleCat.restrictScalars g).map h)) p :=
  NatIso.leftDerived_hom_naturality (stageCoefficientIso f g N) (stageCoefficientIso f g N')
    (stageCoefficientMap f g h) (coefficientTransformation f ((ModuleCat.restrictScalars g).map h))
    (stageCoefficientIso_coefficient_naturality f g h) p

/-- Every actual projective S input is acyclic for the three-ring coefficient functor. -/
theorem stageCoefficient_projective_acyclic (f : R →+* S) (g : S →+* T)
    (N : ModuleCat.{u} T) (X : ModuleCat.{u} S) [Projective X] (n : ℕ) :
    IsZero (((stageCoefficient f g N).leftDerived (n + 1)).obj X) :=
  (stageCoefficient f g N).isZero_leftDerived_obj_projective_succ n X

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
