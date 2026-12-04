/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# K-injective resolutions in the homotopy category

The right orthogonal of the acyclic homotopy subcategory is the full subcategory
of K-injective models. Actual K-injective resolutions in a Grothendieck abelian
category give object resolutions into this subcategory. Locality uniquely lifts
maps across their quasi-isomorphism units, producing a resolution functor and
genuine resolutions of arrows in the homotopy category.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HomotopyCategory.KInjectiveResolution

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- K-injective models form the right orthogonal of the acyclic homotopy subcategory. -/
def property : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
  (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal

/-- The full homotopy subcategory of K-injective models. -/
abbrev Model := (property C).FullSubcategory

/-- The actual full-subcategory inclusion of K-injective models. -/
abbrev inclusion : Model C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  (property C).ι

/-- Quasi-isomorphisms in the homotopy category. -/
abbrev weakEquivalences :
    MorphismProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
  HomotopyCategory.quasiIso C (ComplexShape.up ℤ)

/-- The localizer induced by the inclusion of K-injective models. -/
abbrev localizer :
    LocalizerMorphism ((weakEquivalences C).inverseImage (inclusion C))
      (weakEquivalences C) where
  functor := inclusion C
  map := le_rfl

instance : (property C).IsClosedUnderIsomorphisms := by
  dsimp [property]
  infer_instance

instance : (property C).IsTriangulated := by
  dsimp [property]
  infer_instance

/-- K-injective homotopy models are local for quasi-isomorphisms. -/
theorem model_isLocal (I : Model C) : (weakEquivalences C).isLocal I.obj := by
  dsimp [weakEquivalences]
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    ObjectProperty.isLocal_trW]
  exact I.property

variable [IsGrothendieckAbelian.{w} C]

/-- Every homotopy object has a genuine right resolution obtained from the
functorial K-injective factory on a representing cochain complex. -/
theorem objectResolution_nonempty (X : HomotopyCategory C (ComplexShape.up ℤ)) :
    Nonempty ((localizer C).RightResolution X) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  let I := (CochainComplex.kInjectiveResolutionFunctor C).obj K
  let q := (CochainComplex.kInjectiveResolutionInclusion C).app K
  refine ⟨{
    X₁ := ⟨(HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I, ?_⟩
    w := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map q
    hw := ?_ }⟩
  · change (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)
    exact CochainComplex.IsKInjective.rightOrthogonal I
  · change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map q)
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff]
    dsimp [q]
    infer_instance

/-- A chosen right resolution whose comparison is the image of a factory
quasi-isomorphism. -/
def objectResolution (X : HomotopyCategory C (ComplexShape.up ℤ)) :
    (localizer C).RightResolution X :=
  Classical.choice (objectResolution_nonempty C X)

instance : (localizer C).HasRightResolutions := objectResolution_nonempty C

/-- The unique map between chosen K-injective models lifting a homotopy map. -/
def lift {X Y : HomotopyCategory C (ComplexShape.up ℤ)} (f : X ⟶ Y) :
    (objectResolution C X).X₁.obj ⟶ (objectResolution C Y).X₁.obj :=
  Classical.choose
    (((model_isLocal C (objectResolution C Y).X₁)
      (objectResolution C X).w (objectResolution C X).hw).surjective
        (f ≫ (objectResolution C Y).w))

/-- The lifted map gives the actual commuting square with the two resolution units. -/
theorem lift_fac {X Y : HomotopyCategory C (ComplexShape.up ℤ)} (f : X ⟶ Y) :
    (objectResolution C X).w ≫ lift C f = f ≫ (objectResolution C Y).w :=
  Classical.choose_spec
    (((model_isLocal C (objectResolution C Y).X₁)
      (objectResolution C X).w (objectResolution C X).hw).surjective
        (f ≫ (objectResolution C Y).w))

/-- Locality makes the lifted map unique. -/
theorem lift_unique {X Y : HomotopyCategory C (ComplexShape.up ℤ)} (f : X ⟶ Y)
    (g : (objectResolution C X).X₁.obj ⟶ (objectResolution C Y).X₁.obj)
    (hg : (objectResolution C X).w ≫ g = f ≫ (objectResolution C Y).w) :
    g = lift C f :=
  ((model_isLocal C (objectResolution C Y).X₁)
    (objectResolution C X).w (objectResolution C X).hw).injective
      (hg.trans (lift_fac C f).symm)

/-- The chosen object resolutions and their uniquely lifted maps form a functor
from the homotopy category into the full K-injective subcategory. -/
def functor : HomotopyCategory C (ComplexShape.up ℤ) ⥤ Model C where
  obj X := (objectResolution C X).X₁
  map f := ObjectProperty.homMk (lift C f)
  map_id X := by
    apply ObjectProperty.hom_ext
    change lift C (𝟙 X) = 𝟙 (objectResolution C X).X₁.obj
    apply ((model_isLocal C (objectResolution C X).X₁)
      (objectResolution C X).w (objectResolution C X).hw).injective
    change (objectResolution C X).w ≫ lift C (𝟙 X) =
      (objectResolution C X).w ≫ 𝟙 (objectResolution C X).X₁.obj
    rw [lift_fac]
    exact (Category.id_comp (objectResolution C X).w).trans
      (Category.comp_id (objectResolution C X).w).symm
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    change lift C (f ≫ g) = lift C f ≫ lift C g
    apply ((model_isLocal C (objectResolution C Z).X₁)
      (objectResolution C X).w (objectResolution C X).hw).injective
    change (objectResolution C X).w ≫ lift C (f ≫ g) =
      (objectResolution C X).w ≫ (lift C f ≫ lift C g)
    calc
      (objectResolution C X).w ≫ lift C (f ≫ g) =
          (f ≫ g) ≫ (objectResolution C Z).w := lift_fac C (f ≫ g)
      _ = f ≫ (g ≫ (objectResolution C Z).w) := Category.assoc _ _ _
      _ = f ≫ ((objectResolution C Y).w ≫ lift C g) :=
        congrArg (fun h => f ≫ h) (lift_fac C g).symm
      _ = (f ≫ (objectResolution C Y).w) ≫ lift C g :=
        (Category.assoc _ _ _).symm
      _ = ((objectResolution C X).w ≫ lift C f) ≫ lift C g :=
        congrArg (fun h => h ≫ lift C g) (lift_fac C f).symm
      _ = (objectResolution C X).w ≫ (lift C f ≫ lift C g) :=
        Category.assoc _ _ _

/-- The natural quasi-isomorphism from an object to its chosen K-injective model. -/
def unit : 𝟭 (HomotopyCategory C (ComplexShape.up ℤ)) ⟶ functor C ⋙ inclusion C where
  app X := (objectResolution C X).w
  naturality {X Y} f := by
    change f ≫ (objectResolution C Y).w = (objectResolution C X).w ≫ lift C f
    exact (lift_fac C f).symm

/-- Every component of the natural resolution unit is a quasi-isomorphism. -/
theorem unit_mem (X : HomotopyCategory C (ComplexShape.up ℤ)) :
    weakEquivalences C ((unit C).app X) :=
  (objectResolution C X).hw

/-- A concrete arrow resolution uses the actual lifted model arrow and the two
quasi-isomorphism components of the natural unit. -/
def arrowResolution (f : Arrow (HomotopyCategory C (ComplexShape.up ℤ))) :
    (localizer C).arrow.RightResolution f where
  X₁ := Arrow.mk ((functor C).map f.hom)
  w := Arrow.homMk ((unit C).app _) ((unit C).app _) ((unit C).naturality f.hom).symm
  hw := ⟨unit_mem C _, unit_mem C _⟩

/-- The K-injective homotopy localizer has genuine right resolutions of all arrows. -/
theorem hasRightResolutions_arrow : (localizer C).arrow.HasRightResolutions :=
  fun f => ⟨arrowResolution C f⟩

end HomotopyCategory.KInjectiveResolution
