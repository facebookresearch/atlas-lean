/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.BalancedModule
public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.ScalarExtensionComplex
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The actual functor pair for the change-of-rings Tor sequence

For a commutative ring homomorphism f:R→S, scalar extension F sends actual projectives to
S-projectives. For an actual S-module N, tensoring with N and then exact scalar restriction
is an additive right-exact functor G_N:Mod_S→Mod_R. Consequently every F(P), for P projective,
is ordinarily G_N-acyclic. These are earned acyclicity hypotheses for the existing ordinary
CE composition engine, with no S-flat or spectral-page/convergence assumption.

The ordinary composite is naturally (restriction N)⊗[R]-, by actual balanced tensor
cancellation. Its derived abutment is therefore the existing ordinary Tor over R. The inner
derived scalar-extension value retains its genuine S-module coefficient action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual native extension-of-scalars functor. -/
abbrev scalarExtension (f : R →+* S) : ModuleCat.{u} R ⥤ ModuleCat.{u} S :=
  BaseChange.extendModules.{u, u, 0} f

/-- The actual R-valued coefficient tensor functor, with exact scalar restriction.
The S-module N is arbitrary; it is not assumed projective or flat. -/
abbrev coefficientTensor (f : R →+* S) (N : ModuleCat.{u} S) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R :=
  (curriedTensor (ModuleCat.{u} S)).obj N ⋙ ModuleCat.restrictScalars f

/-- The actual coefficient functor transformation, including exact scalar restriction. -/
def coefficientTransformation (f : R →+* S) {N N' : ModuleCat.{u} S} (g : N ⟶ N') :
    coefficientTensor f N ⟶ coefficientTensor f N' :=
  whiskerRight ((curriedTensor (ModuleCat.{u} S)).map g) (ModuleCat.restrictScalars f)

/-- Scalar extension is additive and right exact through its actual native adjunction. -/
theorem scalarExtension_additive (f : R →+* S) : (scalarExtension f).Additive :=
  BaseChange.extendModules_additive.{u, u, 0} f

/-- The coefficient tensor functor is additive, including its exact restriction step. -/
instance coefficientTensor_additive (f : R →+* S) (N : ModuleCat.{u} S) :
    (coefficientTensor f N).Additive := inferInstance

/-- Scalar extension preserves finite colimits, independently of S-flatness. -/
theorem scalarExtension_preservesFiniteColimits (f : R →+* S) :
    PreservesFiniteColimits (scalarExtension f) := by infer_instance

/-- Tensor with an arbitrary S-module followed by exact restriction is right exact. -/
theorem coefficientTensor_preservesFiniteColimits (f : R →+* S) (N : ModuleCat.{u} S) :
    PreservesFiniteColimits (coefficientTensor f N) := by infer_instance

/-- The actual extension functor sends every projective input to an S-projective object. -/
theorem scalarExtension_projective (f : R →+* S) (P : ModuleCat.{u} R) [Projective P] :
    Projective ((scalarExtension f).obj P) := by
  letI := BaseChange.extendModules_preservesProjective.{u, u, 0} f
  infer_instance

/-- Each actual scalar-extension image of a projective is ordinarily coefficient-Tor acyclic.
This supplies the composition hypothesis and assumes no desired E₂ or total comparison. -/
theorem scalarExtension_projective_coefficient_acyclic (f : R →+* S)
    (N : ModuleCat.{u} S) (P : ModuleCat.{u} R) [Projective P] (n : ℕ) :
    IsZero (((coefficientTensor f N).leftDerived (n + 1)).obj ((scalarExtension f).obj P)) := by
  letI := scalarExtension_projective f P
  exact (coefficientTensor f N).isZero_leftDerived_obj_projective_succ n _

/-- The inner Tor value is the actual scalar-extension derived module over S, retaining
its S-coefficient action before the outer Tor functor is applied. -/
def innerScalarTor (f : R →+* S) (q : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} S := by
  letI := scalarExtension_additive f
  exact (scalarExtension f).leftDerived q

/-- The outer coefficient Tor value is R-valued through actual exact restriction. -/
abbrev outerCoefficientTor (f : R →+* S) (N : ModuleCat.{u} S) (p : ℕ) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R :=
  (coefficientTensor f N).leftDerived p

/-- The ordinary composite compares to the actual R-tensor functor by native balanced maps. -/
def ordinaryCompositeIso (f : R →+* S) (N : ModuleCat.{u} S) :
    scalarExtension f ⋙ coefficientTensor f N ≅
      (curriedTensor (ModuleCat.{u} R)).obj ((ModuleCat.restrictScalars f).obj N) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.restrictScalars f).mapIso
        (β_ N ((scalarExtension f).obj M)) ≪≫
      BaseChange.moduleProjectionIso f M N ≪≫
        (β_ M ((ModuleCat.restrictScalars f).obj N)))
    (fun {M M'} g => by
      have hb := braiding_naturality (𝟙 N) ((scalarExtension f).map g)
      have hbR := congrArg (ModuleCat.restrictScalars f).map hb
      simp only [Functor.map_comp, id_tensorHom, tensorHom_id] at hbR
      have hp := BaseChange.moduleProjectionIso_naturality f g (𝟙 N)
      simp only [Functor.map_id, tensorHom_id, id_tensorHom] at hp
      have hlast := braiding_naturality g (𝟙 ((ModuleCat.restrictScalars f).obj N))
      simp only [tensorHom_id, id_tensorHom] at hlast
      change _ ≫ (_ ≫ _ ≫ _) = (_ ≫ _ ≫ _) ≫ _
      rw [← Category.assoc, hbR, Category.assoc, ← Category.assoc, hp,
        Category.assoc, hlast, ← Category.assoc])

/-- Balanced tensor cancellation is natural in the actual S-coefficient module. -/
theorem ordinaryCompositeIso_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') :
    whiskerLeft (scalarExtension f) (coefficientTransformation f g) ≫
        (ordinaryCompositeIso f N').hom =
      (ordinaryCompositeIso f N).hom ≫
        (curriedTensor (ModuleCat.{u} R)).map ((ModuleCat.restrictScalars f).map g) := by
  apply NatTrans.ext
  funext M
  have hb := braiding_naturality g (𝟙 ((scalarExtension f).obj M))
  have hbR := congrArg (ModuleCat.restrictScalars f).map hb
  simp only [Functor.map_comp, Functor.map_id, id_tensorHom, tensorHom_id] at hbR
  have hp := BaseChange.moduleProjectionIso_naturality f (𝟙 M) g
  simp only [Functor.map_id, tensorHom_id, id_tensorHom] at hp
  have hc := braiding_naturality (𝟙 M) ((ModuleCat.restrictScalars f).map g)
  simp only [tensorHom_id, id_tensorHom] at hc
  change _ ≫ (_ ≫ _ ≫ _) = (_ ≫ _ ≫ _) ≫ _
  rw [← Category.assoc, hbR, Category.assoc, ← Category.assoc, hp,
    Category.assoc, hc, ← Category.assoc]

end ModuleCat.DerivedTensor.ChangeOfRingsTor
