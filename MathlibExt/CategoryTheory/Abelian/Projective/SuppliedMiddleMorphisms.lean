/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.Projective.ShortExactMiddle
public import MathlibExt.CategoryTheory.Abelian.Projective.HorseshoeComparison
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Supplied augmented row maps and native middle-resolution morphisms

The supplied middle resolution is inserted into the existing horseshoe data, with its literal
complex and augmentation. An actual map of chain rows commuting with their original augmentation
rows gives the two endpoint resolution morphisms and the strict middle comparison. The existing
conversion gives the native middle-resolution morphism; its identity, composition, casts and
functor transport are the existing native comparison operations.

The actual middle chain map has the original augmentation square, its original H0 normalization,
and the native chosen-resolution left-derived computation. No homology square or quasi-isomorphism
is an additional input.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual supplied middle data use the existing horseshoe structure without reconstructing
or replacing the supplied chain complex or augmentation. -/
def horseshoeOfDegreewiseShortExact (A : ShortComplex C) (hA : A.ShortExact)
    (P₁ : ProjectiveResolution A.X₁) (P₃ : ProjectiveResolution A.X₃)
    (K₂ : ChainComplex C ℕ) (f : P₁.complex ⟶ K₂) (g : K₂ ⟶ P₃.complex)
    (hfg : f ≫ g = 0)
    (hRows : ∀ n, ((ShortComplex.mk f g hfg).map (eval C (ComplexShape.down ℕ) n)).ShortExact)
    (π₂ : K₂ ⟶ (ChainComplex.single₀ C).obj A.X₂)
    (hleft : P₁.π ≫ (ChainComplex.single₀ C).map A.f = f ≫ π₂)
    (hright : π₂ ≫ (ChainComplex.single₀ C).map A.g = g ≫ P₃.π) :
    HorseshoeData hA P₁ P₃ where
  middle := ofDegreewiseShortExact A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright
  i := f
  p := g
  zero := hfg
  shortExact := suppliedChainRow_shortExact A P₁ P₃ K₂ f g hfg hRows
  i_augmentation := hleft.symm
  p_augmentation := hright.symm

namespace HorseshoeData

variable {A B : ShortComplex C} {hA : A.ShortExact} {hB : B.ShortExact}
  {P₁ : ProjectiveResolution A.X₁} {P₃ : ProjectiveResolution A.X₃}
  {Q₁ : ProjectiveResolution B.X₁} {Q₃ : ProjectiveResolution B.X₃}
  (H : HorseshoeData hA P₁ P₃) (H' : HorseshoeData hB Q₁ Q₃)

/-- The original projective augmentations form the actual augmentation-row map. -/
def augmentationRowHom : ShortComplex.mk H.i H.p H.zero ⟶ A.map (ChainComplex.single₀ C) where
  τ₁ := P₁.π
  τ₂ := H.middle.π
  τ₃ := P₃.π
  comm₁₂ := H.i_augmentation.symm
  comm₂₃ := H.p_augmentation.symm

variable (φ : A ⟶ B)
  (μ : ShortComplex.mk H.i H.p H.zero ⟶ ShortComplex.mk H'.i H'.p H'.zero)
  (hAug : μ ≫ augmentationRowHom H' = augmentationRowHom H ≫
    (ChainComplex.single₀ C).mapShortComplex.map φ)

/-- The actual augmented chain-row square gives the left endpoint's native resolution morphism.
-/
def leftResolutionHom : ProjectiveResolution.Hom P₁ Q₁ φ.τ₁ where
  hom := μ.τ₁
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.τ₁) hAug
    change μ.τ₁ ≫ Q₁.π = P₁.π ≫ (ChainComplex.single₀ C).map φ.τ₁ at h
    simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom h 0

/-- The same actual augmentation square gives the right endpoint's native resolution morphism.
-/
def rightResolutionHom : ProjectiveResolution.Hom P₃ Q₃ φ.τ₃ where
  hom := μ.τ₃
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.τ₃) hAug
    change μ.τ₃ ≫ Q₃.π = P₃.π ≫ (ChainComplex.single₀ C).map φ.τ₃ at h
    simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom h 0

/-- The actual chain-row map is a strict horseshoe comparison. Its supplied middle component is
retained, and the existing conversion gives its native middle-resolution morphism. -/
def strictHomOfAugmentedRow : HorseshoeData.Hom
    (H := H) (H' := H') (φ := φ)
    (u := leftResolutionHom H H' φ μ hAug) (w := rightResolutionHom H H' φ μ hAug) where
  hom := μ.τ₂
  comm_i := μ.comm₁₂.symm
  comm_p := μ.comm₂₃
  augmentation := by
    have h := congrArg (fun f => f.τ₂) hAug
    change μ.τ₂ ≫ H'.middle.π = H.middle.π ≫ (ChainComplex.single₀ C).map φ.τ₂ at h
    exact h

/-- The native converted middle-resolution map is exactly the supplied middle chain-row map. -/
theorem strictHomOfAugmentedRow_middle_hom :
    (strictHomOfAugmentedRow H H' φ μ hAug).toProjectiveResolutionHom.hom = μ.τ₂ := rfl

/-- The actual identity augmented row map gives the existing native identity resolution morphism.
-/
theorem identityRow_middleResolutionHom :
    (strictHomOfAugmentedRow H H (𝟙 A) (𝟙 (ShortComplex.mk H.i H.p H.zero))
      (by simp only [Functor.map_id, Category.id_comp, Category.comp_id])).
        toProjectiveResolutionHom = ProjectiveResolution.Hom.id H.middle := by
  apply ProjectiveResolution.Hom.ext
  rfl

include hAug in
/-- The supplied middle component retains the entire original augmentation square, not merely
its induced degree-zero homology map. -/
@[reassoc]
theorem suppliedMiddle_augmentation :
    μ.τ₂ ≫ H'.middle.π = H.middle.π ≫ (ChainComplex.single₀ C).map φ.τ₂ :=
  (strictHomOfAugmentedRow H H' φ μ hAug).augmentation

include hAug in
/-- The native original single-complex normalization preserves the supplied middle map on H0.
-/
theorem suppliedMiddle_homologyZero_normalization :
    homologyMap μ.τ₂ 0 ≫ homologyMap H'.middle.π 0 ≫
        ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app B.X₂).hom =
      homologyMap H.middle.π 0 ≫
        ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app A.X₂).hom ≫ φ.τ₂ := by
  have h := congrArg (homologyFunctor C (ComplexShape.down ℕ) 0).map
    (suppliedMiddle_augmentation H H' φ μ hAug)
  simp only [Functor.map_comp] at h
  calc
    _ = (homologyMap H.middle.π 0 ≫
        homologyMap ((ChainComplex.single₀ C).map φ.τ₂) 0) ≫
          ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app B.X₂).hom := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫
        ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app B.X₂).hom) h
    _ = _ := by
      rw [Category.assoc,
        (homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).hom.naturality φ.τ₂]

section Composition

variable {D₀ : ShortComplex C} {hD₀ : D₀.ShortExact}
  {R₁ : ProjectiveResolution D₀.X₁} {R₃ : ProjectiveResolution D₀.X₃}
  (H'' : HorseshoeData hD₀ R₁ R₃) (φ' : B ⟶ D₀)
  (μ' : ShortComplex.mk H'.i H'.p H'.zero ⟶ ShortComplex.mk H''.i H''.p H''.zero)
  (hAug' : μ' ≫ augmentationRowHom H'' = augmentationRowHom H' ≫
    (ChainComplex.single₀ C).mapShortComplex.map φ')

include hAug hAug' in
/-- Actual compatible augmented row maps compose using the native single-row functor. -/
theorem augmentationRowSquare_comp :
    (μ ≫ μ') ≫ augmentationRowHom H'' = augmentationRowHom H ≫
      (ChainComplex.single₀ C).mapShortComplex.map (φ ≫ φ') := by
  rw [Functor.map_comp, Category.assoc, hAug', ← Category.assoc, hAug, Category.assoc]

/-- The actual composite augmented row map gives the native composite resolution morphism,
retaining the exact supplied middle chain maps. -/
theorem compositeRow_middleResolutionHom :
    (strictHomOfAugmentedRow H H'' (φ ≫ φ') (μ ≫ μ')
      (augmentationRowSquare_comp H H' φ μ hAug H'' φ' μ' hAug')).toProjectiveResolutionHom =
      (strictHomOfAugmentedRow H H' φ μ hAug).toProjectiveResolutionHom.comp
        (strictHomOfAugmentedRow H' H'' φ' μ' hAug').toProjectiveResolutionHom := by
  apply ProjectiveResolution.Hom.ext
  rfl

end Composition

include hAug in
/-- The supplied middle map is homotopic to the native chosen projective-resolution lift of the
same original middle object map. -/
def suppliedMiddleHomotopyToLift :
    Homotopy μ.τ₂ (ProjectiveResolution.lift φ.τ₂ H.middle H'.middle) :=
  ProjectiveResolution.liftHomotopy φ.τ₂ μ.τ₂
    (ProjectiveResolution.lift φ.τ₂ H.middle H'.middle)
    (suppliedMiddle_augmentation H H' φ μ hAug)
    (ProjectiveResolution.lift_commutes φ.τ₂ H.middle H'.middle)

section Target

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

include hAug in
/-- Any additive target sends the actual supplied middle map and the native chosen lift to the
same typed degree-n homology map. -/
theorem suppliedMiddle_mapped_homology_eq_lift (n : ℕ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map μ.τ₂) n =
      homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift φ.τ₂ H.middle H'.middle)) n :=
  (F.mapHomotopy (suppliedMiddleHomotopyToLift H H' φ μ hAug)).homologyMap_eq n

variable [HasProjectiveResolutions C]

include hAug in
/-- Native derived functors are computed by the exact supplied middle map and the two actual
middle resolutions, with no comparison-map or homology premise. -/
theorem suppliedMiddle_leftDerived_map (n : ℕ) :
    (F.leftDerived n).map φ.τ₂ =
      (H.middle.isoLeftDerivedObj F n).hom ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ homologyFunctor D
          (ComplexShape.down ℕ) n).map μ.τ₂ ≫ (H'.middle.isoLeftDerivedObj F n).inv :=
  F.leftDerived_map_eq n φ.τ₂ μ.τ₂ (suppliedMiddle_augmentation H H' φ μ hAug)

end Target

end HorseshoeData

end CategoryTheory.ProjectiveResolution
