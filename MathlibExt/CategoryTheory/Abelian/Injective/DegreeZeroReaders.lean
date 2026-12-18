/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ZeroEdgeModels
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition

/-!
# Degree-zero readers in actual selected injective resolutions

Let P assign an actual injective resolution to each object of an abelian
category C. The selected cohomology objects are the homology of the original
mapped cocomplexes, and their maps retain the selected augmented cochain maps.

For a left exact additive F, the native degree-zero isomorphism and the native
resolution chart give a reader from these actual cohomology objects to F.
This reader recovers the original augmentation class, respects actual
augmentation-compatible maps, and commutes with changes of resolution and
coefficient. Arbitrary indexing categories retain the same natural squares.

All object and morphism universes are independent. The result uses the supplied
resolutions and the existing native comparison; it constructs no new resolution
factory or derived-coefficient factory.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P Q : ∀ X : C, InjectiveResolution X)
  (F : C ⥤ D) [F.Additive]

/-- **The reader of an actual degree-zero injective model.**

**Hypotheses.** C and D are abelian categories with independent object and
morphism universes; C has native injective resolutions. P supplies one actual
injective resolution P(X) for every X, and F : C → D is additive and left exact.

The reader H⁰(F(P(X))) → F(X) is the inverse native resolution chart followed
by the native isomorphism R⁰F(X) → F(X). It retains the actual cocomplex P(X).

Source: derived here. -/
def degreeZeroModelReader [PreservesFiniteLimits F] :
    cohomologyModels P F 0 ⟶ F :=
  (nativeDerivedIso P F 0).inv ≫ F.rightDerivedZeroIsoSelf.hom

/-- **The reader component uses the actual native resolution chart.**

**Hypotheses.** Use the abelian categories, actual family P and additive left
exact F above. For an actual X in C, the component H⁰(F(P(X))) → F(X) is
(P(X).isoRightDerivedObj F 0).inv followed by F.rightDerivedZeroIsoSelf at X.

Source: derived here. -/
theorem degreeZeroModelReader_app [PreservesFiniteLimits F] (X : C) :
    (degreeZeroModelReader P F).app X =
      ((P X).isoRightDerivedObj F 0).inv ≫
        F.rightDerivedZeroIsoSelf.hom.app X := rfl

/-- **The reader recovers the original augmentation class.**

**Hypotheses.** Let C,D be abelian, let P be an actual injective-resolution
family in C, and let F : C → D be additive and left exact. The actual native
unit is F(X) → H⁰(F(P(X))), formed from P(X)'s augmentation-to-cycles map.

The unit followed by the reader is the identity natural transformation of F.
Thus no new identification of the original augmentation is assumed.

Source: derived here. -/
theorem unitModels_comp_degreeZeroModelReader [PreservesFiniteLimits F] :
    unitModels P F ≫ degreeZeroModelReader P F = 𝟙 F := by
  change (F.toRightDerivedZero ≫ (nativeDerivedIso P F 0).hom) ≫
      ((nativeDerivedIso P F 0).inv ≫ F.rightDerivedZeroIsoSelf.hom) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact F.rightDerivedZeroIsoSelf_inv_hom_id

/-- **The original unit also recovers every degree-zero model class.**

**Hypotheses.** Use actual P and additive left exact F between the abelian
categories C,D above. The reader followed by the original augmentation unit
is the identity of the actual cohomology functor X ↦ H⁰(F(P(X))).

Source: derived here. -/
theorem degreeZeroModelReader_comp_unitModels [PreservesFiniteLimits F] :
    degreeZeroModelReader P F ≫ unitModels P F =
      𝟙 (cohomologyModels P F 0) := by
  calc
    _ = (nativeDerivedIso P F 0).inv ≫
        ((F.rightDerivedZeroIsoSelf.hom ≫ F.toRightDerivedZero) ≫
          (nativeDerivedIso P F 0).hom) := by
      simp only [degreeZeroModelReader, unitModels, Category.assoc]
    _ = (nativeDerivedIso P F 0).inv ≫ (nativeDerivedIso P F 0).hom := by
      rw [F.rightDerivedZeroIsoSelf_hom_inv_id, Category.id_comp]
    _ = 𝟙 _ := (nativeDerivedIso P F 0).inv_hom_id

/-- **An actual augmented cochain map retains the reader square.**

**Hypotheses.** Let C,D,P,F be as above. For actual f : X → Y, supply an
actual map φ : P(X) → P(Y) of injective resolutions retaining f's augmentation.
Its mapped cochain map induces H⁰(F(φ)). The exact equality is
H⁰(F(φ)); reader_Y = reader_X; F(f), of morphisms H⁰(F(P(X))) → F(Y).
Semicolons denote the native order of composition.

Source: derived here. -/
theorem degreeZeroModelReader_naturality_of_augmented
    [PreservesFiniteLimits F] {X Y : C} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom (P X) (P Y) f) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) 0 ≫
        (degreeZeroModelReader P F).app Y =
      (degreeZeroModelReader P F).app X ≫ F.map f := by
  rw [← cohomologyModels_map_of_augmented P F 0 φ]
  exact (degreeZeroModelReader P F).naturality f

/-- **Changing the actual resolution family preserves the reader.**

**Hypotheses.** Use the abelian C,D and additive left exact F above. Let P,Q
be two actual injective-resolution families. Their existing canonical
cohomology comparison c : H⁰(F(P(-))) ≅ H⁰(F(Q(-))) obeys
c.hom; reader_Q = reader_P, as natural transformations to F.

Source: derived here. -/
theorem degreeZeroModelReader_comparison [PreservesFiniteLimits F] :
    (cohomologyComparison P Q F 0).hom ≫ degreeZeroModelReader Q F =
      degreeZeroModelReader P F := by
  letI : IsIso (unitModels P F) := by
    dsimp [unitModels]
    infer_instance
  apply (cancel_epi (unitModels P F)).mp
  calc
    _ = (unitModels P F ≫ (cohomologyComparison P Q F 0).hom) ≫
        degreeZeroModelReader Q F := (Category.assoc _ _ _).symm
    _ = unitModels Q F ≫ degreeZeroModelReader Q F := by
      rw [unitModels_comparison P Q F]
    _ = 𝟙 F := unitModels_comp_degreeZeroModelReader Q F
    _ = unitModels P F ≫ degreeZeroModelReader P F :=
      (unitModels_comp_degreeZeroModelReader P F).symm

variable {F} {G : C ⥤ D} [G.Additive]

/-- **Every additive coefficient transformation retains the original model unit.**

**Hypotheses.** Let C,D be abelian with native injective resolutions in C,
let P be an actual resolution family, and let F,G : C → D be additive.
An actual coefficient τ : F ⇒ G induces the native cohomology coefficient map.

The equality unit_P,F; H⁰(τ_P) = τ; unit_P,G holds as natural transformations
F ⇒ H⁰(G(P(-))). No left exactness is required for this unit square.

Source: derived here. -/
theorem unitModels_coefficient_naturality (τ : F ⟶ G) :
    unitModels P F ≫ cohomologyCoefficientMap P τ 0 =
      τ ≫ unitModels P G := by
  have hτ : F.toRightDerivedZero ≫ NatTrans.rightDerived τ 0 =
      τ ≫ G.toRightDerivedZero := by
    apply NatTrans.ext'
    funext X
    exact NatTrans.rightDerived_toRightDerivedZero τ X
  calc
    _ = F.toRightDerivedZero ≫
        ((nativeDerivedIso P F 0).hom ≫ cohomologyCoefficientMap P τ 0) :=
      Category.assoc _ _ _
    _ = F.toRightDerivedZero ≫
        (NatTrans.rightDerived τ 0 ≫ (nativeDerivedIso P G 0).hom) := by
      rw [← nativeDerivedIso_coefficient P τ 0]
    _ = (F.toRightDerivedZero ≫ NatTrans.rightDerived τ 0) ≫
        (nativeDerivedIso P G 0).hom := (Category.assoc _ _ _).symm
    _ = (τ ≫ G.toRightDerivedZero) ≫ (nativeDerivedIso P G 0).hom := by rw [hτ]
    _ = τ ≫ unitModels P G := Category.assoc _ _ _

/-- **Left exact coefficient transformations commute with actual readers.**

**Hypotheses.** Use actual P in abelian C and additive left exact
F,G : C → D, with τ : F ⇒ G arbitrary. The exact reader equation is
H⁰(τ_P); reader_G = reader_F; τ, as natural transformations
H⁰(F(P(-))) ⇒ G. Both sides use the original native units and charts.

Source: derived here. -/
theorem degreeZeroModelReader_coefficient
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (τ : F ⟶ G) :
    cohomologyCoefficientMap P τ 0 ≫ degreeZeroModelReader P G =
      degreeZeroModelReader P F ≫ τ := by
  letI : IsIso (unitModels P F) := by
    dsimp [unitModels]
    infer_instance
  apply (cancel_epi (unitModels P F)).mp
  calc
    _ = (unitModels P F ≫ cohomologyCoefficientMap P τ 0) ≫
        degreeZeroModelReader P G := (Category.assoc _ _ _).symm
    _ = (τ ≫ unitModels P G) ≫ degreeZeroModelReader P G := by
      rw [unitModels_coefficient_naturality P τ]
    _ = τ ≫ (unitModels P G ≫ degreeZeroModelReader P G) := Category.assoc _ _ _
    _ = τ := by rw [unitModels_comp_degreeZeroModelReader, Category.comp_id]
    _ = (unitModels P F ≫ degreeZeroModelReader P F) ≫ τ := by
      rw [unitModels_comp_degreeZeroModelReader, Category.id_comp]
    _ = unitModels P F ≫ (degreeZeroModelReader P F ≫ τ) := Category.assoc _ _ _

variable {J : Type uJ} [Category.{vJ} J]
variable (F)

/-- **Any independently indexed source diagram retains the actual reader.**

**Hypotheses.** Let J be an arbitrary category with independent object and
morphism universes, A : J → C a source diagram, P an actual resolution family,
and F : C → D additive and left exact. Whiskering gives the original reader
A; H⁰(F(P(-))) ⇒ A; F, with the stated actual component at every object of J.

Source: derived here. -/
def degreeZeroDiagramReader [PreservesFiniteLimits F] (A : J ⥤ C) :
    A ⋙ cohomologyModels P F 0 ⟶ A ⋙ F :=
  Functor.whiskerLeft A (degreeZeroModelReader P F)

/-- **A source-diagram transformation retains the reader square.**

**Hypotheses.** Use arbitrary J, actual P and additive left exact F above.
For A,B : J → C and σ : A ⇒ B, the two native whiskers of σ commute with
the actual degree-zero readers, as natural transformations A; H⁰(F(P(-))) ⇒ B; F.

Source: derived here. -/
theorem degreeZeroDiagramReader_source_naturality [PreservesFiniteLimits F]
    (A B : J ⥤ C) (σ : A ⟶ B) :
    Functor.whiskerRight σ (cohomologyModels P F 0) ≫ degreeZeroDiagramReader P F B =
      degreeZeroDiagramReader P F A ≫ Functor.whiskerRight σ F := by
  apply NatTrans.ext'
  funext j
  exact (degreeZeroModelReader P F).naturality (σ.app j)

/-- **An arbitrary source diagram retains the coefficient reader square.**

**Hypotheses.** Use J,A,P and additive left exact F,G : C → D above,
with τ : F ⇒ G actual. Whiskering the coefficient map and the readers gives
H⁰(τ_P)|_A; reader_G|_A = reader_F|_A; τ|_A, as actual natural transformations.

Source: derived here. -/
theorem degreeZeroDiagramReader_coefficient
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (A : J ⥤ C) (τ : F ⟶ G) :
    Functor.whiskerLeft A (cohomologyCoefficientMap P τ 0) ≫
        degreeZeroDiagramReader P G A =
      degreeZeroDiagramReader P F A ≫ Functor.whiskerLeft A τ := by
  apply NatTrans.ext'
  funext j
  exact NatTrans.congr_app (degreeZeroModelReader_coefficient P τ) (A.obj j)

end CategoryTheory.InjectiveResolution.Selected
