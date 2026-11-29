/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracyNaturality
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionComparison
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# The actual normalized adjunction-bar resolution functor

Normalize the canonical comonadic bar and retain its actual maps. Its augmentation is a
natural transformation to the complex concentrated in degree zero. Raw projectivity and
the native extra degeneracy after a conservative homology-preserving right adjoint make
each object a projective resolution, even when its augmentation target is nonprojective.
The literal maps compare with the native projective lifts, and the resulting homotopy
functor is naturally isomorphic to the native chosen-resolution functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] {L : D ⥤ C} {U : C ⥤ D} (adj : L ⊣ U)

/-- The point of the actual comonadic bar is canonically the original object. -/
def resolutionPointIso (M : C) :
    (Comonad.resolutionAugmented adj.toComonad M).right ≅ M :=
  eqToIso (Comonad.resolutionAugmented_point adj.toComonad M)

/-- The point identification is natural in actual coefficient maps. -/
def resolutionPointFunctorIso :
    Comonad.resolutionAugmentedFunctor adj.toComonad ⋙ SimplicialObject.Augmented.point ≅ 𝟭 C :=
  NatIso.ofComponents (resolutionPointIso adj) (by
    intro M N f
    change (Comonad.resolutionHom adj.toComonad f).right ≫ (resolutionPointIso adj N).hom =
      (resolutionPointIso adj M).hom ≫ f
    rw [Comonad.resolutionHom_right]
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [Category.comp_id, Category.id_comp])

/-- The actual normalized bar functor, using the native bar and Moore functors. -/
def normalizedResolutionFunctor : C ⥤ ChainComplex C ℕ :=
  Comonad.resolutionAugmentedFunctor adj.toComonad ⋙
    SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C

/-- Object evaluation retains Moore normalization of the original bar. -/
@[simp]
theorem normalizedResolutionFunctor_obj (M : C) :
    (normalizedResolutionFunctor adj).obj M =
      (normalizedMooreComplex C).obj (Comonad.resolutionAugmented adj.toComonad M).left := rfl

/-- Map evaluation is the actual Moore map of the coefficient bar morphism. -/
@[simp]
theorem normalizedResolutionFunctor_map {M N : C} (f : M ⟶ N) :
    (normalizedResolutionFunctor adj).map f =
      (normalizedMooreComplex C).map (Comonad.resolutionHom adj.toComonad f).left := rfl

/-- The actual normalized bar augmentation, with its canonical point identification. -/
def normalizedResolutionAugmentation :
    normalizedResolutionFunctor adj ⟶ ChainComplex.single₀ C where
  app M := NormalizedAugmentation.augmentation (Comonad.resolutionAugmented adj.toComonad M) ≫
    (ChainComplex.single₀ C).map (resolutionPointIso adj M).hom
  naturality {M N} f := by
    have hp := (resolutionPointFunctorIso adj).hom.naturality f
    change (Comonad.resolutionHom adj.toComonad f).right ≫ (resolutionPointIso adj N).hom =
      (resolutionPointIso adj M).hom ≫ f at hp
    change (normalizedMooreComplex C).map (Comonad.resolutionHom adj.toComonad f).left ≫
        (NormalizedAugmentation.augmentation (Comonad.resolutionAugmented adj.toComonad N) ≫
          (ChainComplex.single₀ C).map (resolutionPointIso adj N).hom) = _
    rw [← Category.assoc, NormalizedAugmentation.augmentation_naturality, Category.assoc,
      ← (ChainComplex.single₀ C).map_comp, hp, (ChainComplex.single₀ C).map_comp,
      ← Category.assoc]
    rfl

/-- The coefficient square is the naturality of the constructed augmentation. -/
@[reassoc]
theorem normalizedResolutionAugmentation_naturality {M N : C} (f : M ⟶ N) :
    (normalizedResolutionFunctor adj).map f ≫ (normalizedResolutionAugmentation adj).app N =
      (normalizedResolutionAugmentation adj).app M ≫ (ChainComplex.single₀ C).map f :=
  (normalizedResolutionAugmentation adj).naturality f

/-- The degree-zero equation retains the actual coefficient map. -/
@[reassoc]
theorem normalizedResolutionAugmentation_naturality_zero {M N : C} (f : M ⟶ N) :
    ((normalizedResolutionFunctor adj).map f).f 0 ≫
        ((normalizedResolutionAugmentation adj).app N).f 0 =
      ((normalizedResolutionAugmentation adj).app M).f 0 ≫ f := by
  have h := congrArg (fun g : (normalizedResolutionFunctor adj).obj M ⟶
      (ChainComplex.single₀ C).obj N => g.f 0)
    (normalizedResolutionAugmentation_naturality adj f)
  simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using h

section Projectivity

variable [Abelian D] [U.Additive] [U.PreservesHomology] [U.ReflectsIsomorphisms]

/-- Raw projectivity makes the normalized bar a projective resolution of its actual target.
Only the point-identification iso is added to the existing native-left factory. -/
def normalizedResolution (M : C)
    (hM : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌))) :
    ProjectiveResolution M where
  complex := (normalizedResolutionFunctor adj).obj M
  projective n :=
    (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy U
      (Comonad.resolutionAugmented adj.toComonad M) hM
      (resolutionExtraDegeneracy adj M)).projective n
  hasHomology n := inferInstance
  π := (normalizedResolutionAugmentation adj).app M
  quasiIso := by
    let P := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy U
      (Comonad.resolutionAugmented adj.toComonad M) hM (resolutionExtraDegeneracy adj M)
    let _ : QuasiIso P.π := P.quasiIso
    let _ : IsIso ((ChainComplex.single₀ C).map (resolutionPointIso adj M).hom) := inferInstance
    change QuasiIso (P.π ≫ (ChainComplex.single₀ C).map (resolutionPointIso adj M).hom)
    infer_instance

/-- The projective resolution uses the same actual normalized bar functor object. -/
@[simp]
theorem normalizedResolution_complex (M : C)
    (hM : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌))) :
    (normalizedResolution adj M hM).complex = (normalizedResolutionFunctor adj).obj M := rfl

/-- The projective augmentation is the constructed natural bar augmentation. -/
@[simp]
theorem normalizedResolution_π (M : C)
    (hM : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌))) :
    (normalizedResolution adj M hM).π = (normalizedResolutionAugmentation adj).app M := rfl

/-- Actual coefficient maps commute with the projective augmentations. -/
@[reassoc]
theorem normalizedResolution_map_comp_π {M N : C} (f : M ⟶ N)
    (hM : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌)))
    (hN : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad N).left.obj (op ⦋n⦌))) :
    (normalizedResolutionFunctor adj).map f ≫ (normalizedResolution adj N hN).π =
      (normalizedResolution adj M hM).π ≫ (ChainComplex.single₀ C).map f :=
  normalizedResolutionAugmentation_naturality adj f

/-- The actual coefficient chain map is homotopic to the native projective-resolution lift. -/
def normalizedResolutionLiftHomotopy {M N : C} (f : M ⟶ N)
    (hM : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌)))
    (hN : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad N).left.obj (op ⦋n⦌))) :
    _root_.Homotopy ((normalizedResolutionFunctor adj).map f)
      (ProjectiveResolution.lift f (normalizedResolution adj M hM)
        (normalizedResolution adj N hN)) :=
  ProjectiveResolution.liftHomotopy f _ _ (normalizedResolution_map_comp_π adj f hM hN)
    (ProjectiveResolution.lift_commutes f _ _)

/-- The literal coefficient map and native lift induce equal homology maps. -/
theorem normalizedResolution_homologyMap_eq_lift {M N : C} (f : M ⟶ N)
    (hM : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌)))
    (hN : ∀ n : ℕ, Projective ((Comonad.resolutionAugmented adj.toComonad N).left.obj (op ⦋n⦌)))
    (n : ℕ) :
    HomologicalComplex.homologyMap ((normalizedResolutionFunctor adj).map f) n =
      HomologicalComplex.homologyMap (ProjectiveResolution.lift f
        (normalizedResolution adj M hM) (normalizedResolution adj N hN)) n :=
  (normalizedResolutionLiftHomotopy adj f hM hN).homologyMap_eq n

/-- A projective raw bar for every target supplies projective resolutions of all objects,
without requiring projectivity of the targets themselves. -/
theorem hasProjectiveResolutionsOfNormalizedAdjunction
    (h : ∀ (M : C) (n : ℕ),
      Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌))) :
    HasProjectiveResolutions C :=
  ⟨fun M => ⟨⟨normalizedResolution adj M (h M)⟩⟩⟩

section Chosen

variable [HasProjectiveResolutions C]

/-- The actual normalized bar homotopy functor is naturally isomorphic to the native
chosen-resolution functor. Naturality comes from the earned augmentation equation. -/
def chosenResolutionFunctorIso
    (h : ∀ (M : C) (n : ℕ),
      Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌))) :
    projectiveResolutions C ≅ normalizedResolutionFunctor adj ⋙
      HomotopyCategory.quotient C (ComplexShape.down ℕ) :=
  NatIso.ofComponents (fun M => (normalizedResolution adj M (h M)).iso) (by
    intro M N f
    exact ProjectiveResolution.iso_hom_naturality f
      (normalizedResolution adj M (h M)) (normalizedResolution adj N (h N))
      ((normalizedResolutionFunctor adj).map f)
      (normalizedResolutionAugmentation_naturality_zero adj f))

/-- The chosen comparison is the native projective-resolution iso at each target. -/
@[simp]
theorem chosenResolutionFunctorIso_app
    (h : ∀ (M : C) (n : ℕ),
      Projective ((Comonad.resolutionAugmented adj.toComonad M).left.obj (op ⦋n⦌))) (M : C) :
    (chosenResolutionFunctorIso adj h).app M = (normalizedResolution adj M (h M)).iso := rfl

end Chosen
end Projectivity

end CategoryTheory.Adjunction

end
