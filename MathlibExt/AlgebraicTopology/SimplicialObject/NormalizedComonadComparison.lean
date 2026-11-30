/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.BarResolutionMap
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedProjectiveResolution
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionDerivedDiagram
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.Additive

/-!
# Normalized comparisons of actual comonad bars

A native comonad morphism gives its literal normalized bar map. The augmentation square
comes from the actual augmented map. When raw projectivity and extra degeneracies after a
conservative homology-preserving functor earn both projective resolutions, the comparison
is a quasi-isomorphism and is homotopic to the native projective lift of the point map.
Two actual comonad maps induce the same homology comparison. An additive coefficient
functor retains that homotopy without an exactness hypothesis on the coefficient functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicTopology

universe uC vC uD vD uA vA

namespace CategoryTheory.Comonad

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {G H J : Comonad C}

/-- The literal Moore map of the actual augmented comonad-change map. -/
def normalizedResolutionChange (φ : G ⟶ H) (M : C) :
    NormalizedAugmentation.complex (resolutionAugmented G M) ⟶
      NormalizedAugmentation.complex (resolutionAugmented H M) :=
  (normalizedMooreComplex C).map (resolutionChange φ M).left

/-- The actual augmented point map gives the normalized augmentation square. -/
@[reassoc]
theorem normalizedResolutionChange_augmentation (φ : G ⟶ H) (M : C) :
    normalizedResolutionChange φ M ≫ NormalizedAugmentation.augmentation (resolutionAugmented H M) =
      NormalizedAugmentation.augmentation (resolutionAugmented G M) ≫
        (ChainComplex.single₀ C).map (resolutionChange φ M).right :=
  NormalizedAugmentation.augmentation_naturality (resolutionChange φ M)

/-- The augmentation point of the actual comonad change is an isomorphism, earned from identity. -/
theorem resolutionChange_point_isIso (φ : G ⟶ H) (M : C) :
    IsIso (resolutionChange φ M).right := by
  rw [resolutionChange_right]
  infer_instance

/-- Identity comonad changes retain the same normalized complex map. -/
@[simp]
theorem normalizedResolutionChange_id (G : Comonad C) (M : C) :
    normalizedResolutionChange (𝟙 G) M = 𝟙 _ := by
  calc
    _ = (normalizedMooreComplex C).map (𝟙 (resolutionAugmented G M).left) :=
      congrArg (fun f => (normalizedMooreComplex C).map f.left) (resolutionChange_id G M)
    _ = _ := (normalizedMooreComplex C).map_id _

/-- Composition is retained by the actual normalized maps. -/
@[reassoc]
theorem normalizedResolutionChange_comp (φ : G ⟶ H) (ψ : H ⟶ J) (M : C) :
    normalizedResolutionChange φ M ≫ normalizedResolutionChange ψ M =
      normalizedResolutionChange (φ ≫ ψ) M := by
  rw [normalizedResolutionChange, normalizedResolutionChange, normalizedResolutionChange,
    ← (normalizedMooreComplex C).map_comp]
  exact congrArg (fun f => (normalizedMooreComplex C).map f.left)
    (resolutionChange_comp φ ψ M)

/-- An actual coefficient map commutes with normalized comonad change. -/
@[reassoc]
theorem normalizedResolutionChange_naturality (φ : G ⟶ H) {M N : C} (f : M ⟶ N) :
    normalizedResolutionChange φ M ≫ (normalizedMooreComplex C).map (resolutionHom H f).left =
      (normalizedMooreComplex C).map (resolutionHom G f).left ≫ normalizedResolutionChange φ N := by
  rw [normalizedResolutionChange, normalizedResolutionChange,
    ← (normalizedMooreComplex C).map_comp, ← (normalizedMooreComplex C).map_comp]
  exact congrArg (fun g => (normalizedMooreComplex C).map g.left)
    (resolutionChange_naturality φ f)

/-- Normalization sends an actual comonad iso to the actual bar-complex iso. -/
def normalizedResolutionIso (e : G ≅ H) (M : C) :
    NormalizedAugmentation.complex (resolutionAugmented G M) ≅
      NormalizedAugmentation.complex (resolutionAugmented H M) :=
  (normalizedMooreComplex C).mapIso
    (SimplicialObject.Augmented.drop.mapIso (resolutionIso e M))

/-- The forward normalized iso is the actual normalized comonad-change map. -/
@[simp]
theorem normalizedResolutionIso_hom (e : G ≅ H) (M : C) :
    (normalizedResolutionIso e M).hom = normalizedResolutionChange e.hom M := rfl

/-- The inverse normalized iso uses the actual inverse comonad change. -/
@[simp]
theorem normalizedResolutionIso_inv (e : G ≅ H) (M : C) :
    (normalizedResolutionIso e M).inv = normalizedResolutionChange e.inv M := rfl

/-- Identity comonad isomorphisms give the actual identity normalized bar isomorphism. -/
@[simp]
theorem normalizedResolutionIso_refl (G : Comonad C) (M : C) :
    normalizedResolutionIso (Iso.refl G) M = Iso.refl _ := by
  apply Iso.ext
  exact normalizedResolutionChange_id G M

/-- The actual normalized bar isomorphisms retain composition of comonad isomorphisms. -/
theorem normalizedResolutionIso_trans (e : G ≅ H) (e' : H ≅ J) (M : C) :
    normalizedResolutionIso (e ≪≫ e') M =
      normalizedResolutionIso e M ≪≫ normalizedResolutionIso e' M := by
  apply Iso.ext
  exact (normalizedResolutionChange_comp e.hom e'.hom M).symm

/-- An actual normalized bar isomorphism commutes with coefficient morphisms. -/
@[reassoc]
theorem normalizedResolutionIso_naturality (e : G ≅ H) {M N : C} (f : M ⟶ N) :
    (normalizedResolutionIso e M).hom ≫
        (normalizedMooreComplex C).map (resolutionHom H f).left =
      (normalizedMooreComplex C).map (resolutionHom G f).left ≫
        (normalizedResolutionIso e N).hom :=
  normalizedResolutionChange_naturality e.hom f

/-- The actual normalized iso intertwines the canonical augmentations. -/
@[reassoc]
theorem normalizedResolutionIso_augmentation (e : G ≅ H) (M : C) :
    (normalizedResolutionIso e M).hom ≫
        NormalizedAugmentation.augmentation (resolutionAugmented H M) =
      NormalizedAugmentation.augmentation (resolutionAugmented G M) ≫
        (ChainComplex.single₀ C).map (resolutionIso e M).hom.right :=
  normalizedResolutionChange_augmentation e.hom M

/-- Homology of the actual bar iso is identified by the native homology functor. -/
def normalizedResolutionHomologyIso (e : G ≅ H) (M : C) (n : ℕ) :
    (NormalizedAugmentation.complex (resolutionAugmented G M)).homology n ≅
      (NormalizedAugmentation.complex (resolutionAugmented H M)).homology n :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).mapIso
    (normalizedResolutionIso e M)

section MappedIsomorphism

variable {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive]

/-- An additive coefficient functor maps the actual normalized bar iso to a complex iso. -/
def mappedNormalizedResolutionIso (e : G ≅ H) (M : C) :
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (resolutionAugmented G M)) ≅
      (K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (resolutionAugmented H M)) :=
  (K.mapHomologicalComplex (ComplexShape.down ℕ)).mapIso (normalizedResolutionIso e M)

/-- The mapped complex iso has the actual coefficient-mapped Moore comparison as its hom. -/
@[simp]
theorem mappedNormalizedResolutionIso_hom (e : G ≅ H) (M : C) :
    (mappedNormalizedResolutionIso K e M).hom =
      (K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange e.hom M) :=
  rfl

/-- Its inverse is the coefficient image of the actual inverse comonad map. -/
@[simp]
theorem mappedNormalizedResolutionIso_inv (e : G ≅ H) (M : C) :
    (mappedNormalizedResolutionIso K e M).inv =
      (K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange e.inv M) :=
  rfl

/-- Actual comonad isomorphisms give homology isos after any additive coefficient functor. -/
def mappedNormalizedResolutionHomologyIso (e : G ≅ H) (M : C) (n : ℕ) :
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (resolutionAugmented G M))).homology n ≅
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (resolutionAugmented H M))).homology n :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n).mapIso
    (mappedNormalizedResolutionIso K e M)

/-- The actual forward comonad map remains the forward homology map under coefficients. -/
@[simp]
theorem mappedNormalizedResolutionHomologyIso_hom (e : G ≅ H) (M : C) (n : ℕ) :
    (mappedNormalizedResolutionHomologyIso K e M n).hom =
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (normalizedResolutionChange e.hom M)) n := rfl

/-- The actual inverse comonad map remains the inverse homology map under coefficients. -/
@[simp]
theorem mappedNormalizedResolutionHomologyIso_inv (e : G ≅ H) (M : C) (n : ℕ) :
    (mappedNormalizedResolutionHomologyIso K e M n).inv =
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (normalizedResolutionChange e.inv M)) n := rfl

/-- Identity comonad isos give the identity on the actual coefficient homology objects. -/
@[simp]
theorem mappedNormalizedResolutionHomologyIso_refl (G : Comonad C) (M : C) (n : ℕ) :
    mappedNormalizedResolutionHomologyIso K (Iso.refl G) M n = Iso.refl _ := by
  apply Iso.ext
  rw [mappedNormalizedResolutionHomologyIso_hom, normalizedResolutionChange_id,
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_id, HomologicalComplex.homologyMap_id]

/-- Actual comonad iso composition is retained on the literal coefficient homology. -/
theorem mappedNormalizedResolutionHomologyIso_trans
    (e : G ≅ H) (e' : H ≅ J) (M : C) (n : ℕ) :
    mappedNormalizedResolutionHomologyIso K (e ≪≫ e') M n =
      mappedNormalizedResolutionHomologyIso K e M n ≪≫
        mappedNormalizedResolutionHomologyIso K e' M n := by
  apply Iso.ext
  simp only [mappedNormalizedResolutionHomologyIso_hom, Iso.trans_hom]
  rw [← HomologicalComplex.homologyMap_comp,
    ← (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map f) n)
      (normalizedResolutionChange_comp e.hom e'.hom M).symm

variable {K} {K' : C ⥤ A} [K'.Additive]

/-- The canonical mapped bar-iso comparison commutes with the actual coefficient map. -/
@[reassoc]
theorem mappedNormalizedResolutionHomologyIso_coefficient
    (τ : K ⟶ K') (e : G ≅ H) (M : C) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
          (NormalizedAugmentation.complex (resolutionAugmented G M))) n ≫
      (mappedNormalizedResolutionHomologyIso K' e M n).hom =
    (mappedNormalizedResolutionHomologyIso K e M n).hom ≫
      HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
          (NormalizedAugmentation.complex (resolutionAugmented H M))) n := by
  simpa only [HomologicalComplex.homologyMap_comp, mappedNormalizedResolutionHomologyIso_hom]
    using congrArg (fun f => HomologicalComplex.homologyMap f n)
      (τ.mapHomologicalComplex_naturality (normalizedResolutionChange e.hom M)).symm

end MappedIsomorphism

section CoefficientAugmentation

variable {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive]

/-- The augmentation after applying a coefficient functor to the normalized complex.
The native single-complex comparison identifies its target with K(M)[0]. -/
def coefficientNormalizedResolutionAugmentation (G : Comonad C) (M : C) :
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (resolutionAugmented G M)) ⟶
      (ChainComplex.single₀ A).obj (K.obj M) :=
  (K.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (NormalizedAugmentation.augmentation (resolutionAugmented G M)) ≫
    (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app M

/-- The coefficient augmentation retains the actual degree-zero comparison maps. -/
theorem coefficientNormalizedResolutionAugmentation_zero (G : Comonad C) (M : C) :
    (coefficientNormalizedResolutionAugmentation K G M).f 0 =
      K.map ((NormalizedAugmentation.augmentation (resolutionAugmented G M)).f 0) ≫
        K.map (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 M).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (K.obj M)).inv := by
  change K.map ((NormalizedAugmentation.augmentation (resolutionAugmented G M)).f 0) ≫
    ((HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app M).f 0 = _
  rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]

/-- The actual normalized comonad change preserves the coefficient augmentation to its point. -/
@[reassoc]
theorem coefficientNormalizedResolutionAugmentation_change (φ : G ⟶ H) (M : C) :
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M) ≫
        coefficientNormalizedResolutionAugmentation K H M =
      coefficientNormalizedResolutionAugmentation K G M := by
  change (K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M) ≫
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (NormalizedAugmentation.augmentation (resolutionAugmented H M)) ≫
        (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app M) =
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (NormalizedAugmentation.augmentation (resolutionAugmented G M)) ≫
      (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app M
  rw [← Category.assoc, ← (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp,
    normalizedResolutionChange_augmentation, resolutionChange_right,
    (ChainComplex.single₀ C).map_id, Category.comp_id]

/-- Actual object maps commute with the coefficient augmentation of the same bar. -/
@[reassoc]
theorem coefficientNormalizedResolutionAugmentation_naturality
    (G : Comonad C) {M N : C} (f : M ⟶ N) :
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map
        ((normalizedMooreComplex C).map (resolutionHom G f).left) ≫
      coefficientNormalizedResolutionAugmentation K G N =
    coefficientNormalizedResolutionAugmentation K G M ≫
      (ChainComplex.single₀ A).map (K.map f) := by
  have h := NormalizedAugmentation.augmentation_naturality (resolutionHom G f)
  rw [resolutionHom_right] at h
  have hs :=
    (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.naturality f
  change (K.mapHomologicalComplex (ComplexShape.down ℕ)).map
      ((normalizedMooreComplex C).map (resolutionHom G f).left) ≫
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
            (NormalizedAugmentation.augmentation (resolutionAugmented G N)) ≫
          (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app N) =
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (NormalizedAugmentation.augmentation (resolutionAugmented G M)) ≫
      (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app M) ≫
        (ChainComplex.single₀ A).map (K.map f)
  rw [← Category.assoc, ← (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp, h,
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp, Category.assoc, hs,
    ← Category.assoc]

variable {K} {K' : C ⥤ A} [K'.Additive]

/-- Coefficient natural transformations preserve the actual augmentation diagram.
This uses the native transformation on complexes and its single-object comparison. -/
@[reassoc]
theorem coefficientNormalizedResolutionAugmentation_coefficient
    (τ : K ⟶ K') (G : Comonad C) (M : C) :
    (τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (NormalizedAugmentation.complex (resolutionAugmented G M)) ≫
      coefficientNormalizedResolutionAugmentation K' G M =
    coefficientNormalizedResolutionAugmentation K G M ≫
      (ChainComplex.single₀ A).map (τ.app M) := by
  have hs : (τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
      ((ChainComplex.single₀ C).obj M) ≫
        (HomologicalComplex.singleMapHomologicalComplex K' (ComplexShape.down ℕ) 0).hom.app M =
    (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app M ≫
      (ChainComplex.single₀ A).map (τ.app M) := by
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj
      τ (ComplexShape.down ℕ) 0 M]
    simp only [Category.assoc,
      ((HomologicalComplex.singleMapHomologicalComplex K'
        (ComplexShape.down ℕ) 0).app M).inv_hom_id,
      Category.comp_id]
  change (τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (NormalizedAugmentation.complex (resolutionAugmented G M)) ≫
        ((K'.mapHomologicalComplex (ComplexShape.down ℕ)).map
            (NormalizedAugmentation.augmentation (resolutionAugmented G M)) ≫
          (HomologicalComplex.singleMapHomologicalComplex K' (ComplexShape.down ℕ) 0).hom.app M) =
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (NormalizedAugmentation.augmentation (resolutionAugmented G M)) ≫
      (HomologicalComplex.singleMapHomologicalComplex K (ComplexShape.down ℕ) 0).hom.app M) ≫
        (ChainComplex.single₀ A).map (τ.app M)
  rw [← Category.assoc,
    ← τ.mapHomologicalComplex_naturality
      (NormalizedAugmentation.augmentation (resolutionAugmented G M)), Category.assoc, hs,
    ← Category.assoc]

end CoefficientAugmentation

section ProjectiveComparison

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  (φ : G ⟶ H) (M : C)
  (hG : ∀ n : ℕ,
    Projective ((resolutionAugmented G M).left.obj (Opposite.op (SimplexCategory.mk n))))
  (hH : ∀ n : ℕ,
    Projective ((resolutionAugmented H M).left.obj (Opposite.op (SimplexCategory.mk n))))
  (edG : SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (resolutionAugmented G M)))
  (edH : SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (resolutionAugmented H M)))

/-- The actual comonad change intertwines the two earned native projective augmentations. -/
@[reassoc]
theorem normalizedResolutionChange_projective_π :
    normalizedResolutionChange φ M ≫
        (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
          (resolutionAugmented H M) hH edH).π =
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
        (resolutionAugmented G M) hG edG).π ≫
        (ChainComplex.single₀ C).map (resolutionChange φ M).right :=
  normalizedResolutionChange_augmentation φ M

/-- The literal normalized comonad change is homotopic to the native point-map lift. -/
def normalizedResolutionChangeLiftHomotopy :
    _root_.Homotopy (normalizedResolutionChange φ M)
      (ProjectiveResolution.lift (resolutionChange φ M).right
        (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
          (resolutionAugmented G M) hG edG)
        (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
          (resolutionAugmented H M) hH edH)) :=
  ProjectiveResolution.liftHomotopy
    (P := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
      (resolutionAugmented G M) hG edG)
    (Q := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
      (resolutionAugmented H M) hH edH) (resolutionChange φ M).right
    (normalizedResolutionChange φ M)
    (ProjectiveResolution.lift (resolutionChange φ M).right
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
        (resolutionAugmented G M) hG edG)
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
        (resolutionAugmented H M) hH edH))
    (normalizedResolutionChange_projective_π F φ M hG hH edG edH)
    (ProjectiveResolution.lift_commutes _ _ _)

/-- The normalized comparison quasi-isomorphism is earned from the two projective augmentations. -/
theorem normalizedResolutionChange_quasiIso : QuasiIso (normalizedResolutionChange φ M) := by
  let PG := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
    (resolutionAugmented G M) hG edG
  let PH := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
    (resolutionAugmented H M) hH edH
  let _ : QuasiIso PG.π := PG.quasiIso
  let _ : QuasiIso PH.π := PH.quasiIso
  let _ : IsIso (resolutionChange φ M).right := resolutionChange_point_isIso φ M
  have hComp : QuasiIso (normalizedResolutionChange φ M ≫ PH.π) := by
    rw [normalizedResolutionChange_projective_π F φ M hG hH edG edH]
    infer_instance
  exact quasiIso_of_comp_right (normalizedResolutionChange φ M) PH.π
    (hφφ' := hComp)

/-- The actual normalized comonad change and native lift induce the same homology map. -/
theorem normalizedResolutionChange_homologyMap_eq_lift (n : ℕ) :
    HomologicalComplex.homologyMap (normalizedResolutionChange φ M) n =
      HomologicalComplex.homologyMap (ProjectiveResolution.lift (resolutionChange φ M).right
        (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
          (resolutionAugmented G M) hG edG)
        (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
          (resolutionAugmented H M) hH edH)) n :=
  (normalizedResolutionChangeLiftHomotopy F φ M hG hH edG edH).homologyMap_eq n

/-- The actual comonad comparison is a homotopy equivalence, obtained by replacing the
forward native projective comparison by its earned homotopic Moore map. -/
def normalizedResolutionChangeHomotopyEquiv :
    _root_.HomotopyEquiv
      (NormalizedAugmentation.complex (resolutionAugmented G M))
      (NormalizedAugmentation.complex (resolutionAugmented H M)) := by
  let PG : ProjectiveResolution M :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
      (resolutionAugmented G M) hG edG
  let PH : ProjectiveResolution M :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
      (resolutionAugmented H M) hH edH
  let E := ProjectiveResolution.homotopyEquiv PG PH
  have h : _root_.Homotopy (normalizedResolutionChange φ M) E.hom := by
    simpa only [ProjectiveResolution.homotopyEquiv, resolutionChange_right] using
      normalizedResolutionChangeLiftHomotopy F φ M hG hH edG edH
  exact {
    hom := normalizedResolutionChange φ M
    inv := E.inv
    homotopyHomInvId := (h.compRight E.inv).trans E.homotopyHomInvId
    homotopyInvHomId := (h.compLeft E.inv).trans E.homotopyInvHomId }

/-- The forward map of the earned homotopy equivalence is the actual normalized comparison. -/
@[simp]
theorem normalizedResolutionChangeHomotopyEquiv_hom :
    (normalizedResolutionChangeHomotopyEquiv F φ M hG hH edG edH).hom =
      normalizedResolutionChange φ M := rfl

/-- Actual normalized comonad comparison earns an isomorphism on homology in every degree. -/
def normalizedResolutionComparisonHomologyIso (n : ℕ) :
    (NormalizedAugmentation.complex (resolutionAugmented G M)).homology n ≅
      (NormalizedAugmentation.complex (resolutionAugmented H M)).homology n :=
  (normalizedResolutionChangeHomotopyEquiv F φ M hG hH edG edH).toHomologyIso n

/-- The homology comparison retains the actual Moore-map direction. -/
@[simp]
theorem normalizedResolutionComparisonHomologyIso_hom (n : ℕ) :
    (normalizedResolutionComparisonHomologyIso F φ M hG hH edG edH n).hom =
      HomologicalComplex.homologyMap (normalizedResolutionChange φ M) n := rfl

/-- Any additive coefficient functor preserves the earned homotopy equivalence of bars. -/
def mappedNormalizedResolutionChangeHomotopyEquiv
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] :
    _root_.HomotopyEquiv
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (resolutionAugmented G M)))
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (resolutionAugmented H M))) :=
  K.mapHomotopyEquiv (normalizedResolutionChangeHomotopyEquiv F φ M hG hH edG edH)

/-- The coefficient-mapped actual comparison is a quasi-isomorphism, without exactness
of the coefficient functor being an input. -/
theorem mappedNormalizedResolutionChange_quasiIso
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] :
    QuasiIso ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (normalizedResolutionChange φ M)) :=
  (mappedNormalizedResolutionChangeHomotopyEquiv F φ M hG hH edG edH K).quasiIso_hom

/-- Homology after any additive coefficient functor receives the actual comparison iso. -/
def mappedNormalizedResolutionComparisonHomologyIso
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] (n : ℕ) :
    (((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (NormalizedAugmentation.complex (resolutionAugmented G M))).homology n) ≅
    (((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (NormalizedAugmentation.complex (resolutionAugmented H M))).homology n) :=
  (mappedNormalizedResolutionChangeHomotopyEquiv F φ M hG hH edG edH K).toHomologyIso n

/-- The coefficient homology iso retains the actual mapped comparison as its forward map. -/
@[simp]
theorem mappedNormalizedResolutionComparisonHomologyIso_hom
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] (n : ℕ) :
    (mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K n).hom =
      HomologicalComplex.homologyMap ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (normalizedResolutionChange φ M)) n := rfl

/-- Two actual comonad maps with the same identity point comparison are homotopic after
normalization. -/
def normalizedResolutionChangeMapHomotopy (ψ : G ⟶ H) :
    _root_.Homotopy (normalizedResolutionChange φ M) (normalizedResolutionChange ψ M) := by
  apply ProjectiveResolution.liftHomotopy
    (P := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
      (resolutionAugmented G M) hG edG)
    (Q := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
      (resolutionAugmented H M) hH edH) (resolutionChange φ M).right
  · exact normalizedResolutionChange_projective_π F φ M hG hH edG edH
  · simpa only [resolutionChange_right] using
      normalizedResolutionChange_projective_π F ψ M hG hH edG edH

/-- An additive coefficient functor preserves the earned comparison homotopy. -/
def mappedNormalizedResolutionChangeMapHomotopy
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] (ψ : G ⟶ H) :
    _root_.Homotopy
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M))
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange ψ M)) :=
  K.mapHomotopy (normalizedResolutionChangeMapHomotopy F φ M hG hH edG edH ψ)

/-- The coefficient-mapped normalized comparison is independent on homology of the comonad map. -/
theorem mappedNormalizedResolutionChange_homologyMap_eq
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] (ψ : G ⟶ H) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M)) n =
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange ψ M)) n :=
  (mappedNormalizedResolutionChangeMapHomotopy F φ M hG hH edG edH K ψ).homologyMap_eq n

section CoefficientCoherence

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  {K K' : C ⥤ A} [K.Additive] [K'.Additive]

/-- For a genuine comonad iso, the projective comparison agrees with the canonical mapped iso.
The equality follows from the actual forward Moore map, independently of the chosen lifts. -/
theorem mappedNormalizedResolutionComparisonHomologyIso_of_iso (e : G ≅ H) (n : ℕ) :
    mappedNormalizedResolutionComparisonHomologyIso F e.hom M hG hH edG edH K n =
      mappedNormalizedResolutionHomologyIso K e M n := by
  apply Iso.ext
  rfl

/-- A coefficient natural transformation commutes with the actual normalized comparison.
The square is the native chain-transformation naturality square. -/
@[reassoc]
theorem mappedNormalizedResolutionChange_coefficient (τ : K ⟶ K') :
    (τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (NormalizedAugmentation.complex (resolutionAugmented G M)) ≫
      (K'.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M) =
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M) ≫
      (τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (NormalizedAugmentation.complex (resolutionAugmented H M)) :=
  (τ.mapHomologicalComplex_naturality (normalizedResolutionChange φ M)).symm

/-- The earned comparison isomorphisms commute with arbitrary additive coefficient maps. -/
@[reassoc]
theorem mappedNormalizedResolutionComparisonHomologyIso_coefficient_hom (τ : K ⟶ K') (n : ℕ) :
    HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
          (NormalizedAugmentation.complex (resolutionAugmented G M))) n ≫
      (mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K' n).hom =
    (mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K n).hom ≫
      HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
          (NormalizedAugmentation.complex (resolutionAugmented H M))) n := by
  simpa only [HomologicalComplex.homologyMap_comp,
    mappedNormalizedResolutionComparisonHomologyIso_hom] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (mappedNormalizedResolutionChange_coefficient φ M τ)

/-- Inverse homology comparisons retain the same coefficient transformation direction. -/
@[reassoc]
theorem mappedNormalizedResolutionComparisonHomologyIso_coefficient_inv (τ : K ⟶ K') (n : ℕ) :
    (mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K n).inv ≫
        HomologicalComplex.homologyMap
          ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
            (NormalizedAugmentation.complex (resolutionAugmented G M))) n =
      HomologicalComplex.homologyMap
          ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
            (NormalizedAugmentation.complex (resolutionAugmented H M))) n ≫
        (mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K' n).inv := by
  let e := mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K n
  let e' := mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K' n
  let a := HomologicalComplex.homologyMap
    ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (NormalizedAugmentation.complex (resolutionAugmented G M))) n
  let b := HomologicalComplex.homologyMap
    ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (NormalizedAugmentation.complex (resolutionAugmented H M))) n
  have h : a ≫ e'.hom = e.hom ≫ b :=
    mappedNormalizedResolutionComparisonHomologyIso_coefficient_hom
      F φ M hG hH edG edH τ n
  change e.inv ≫ a = b ≫ e'.inv
  rw [← cancel_epi e.hom]
  calc
    e.hom ≫ (e.inv ≫ a) = a := by
      rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    _ = (e.hom ≫ b) ≫ e'.inv := by
      rw [← h, Category.assoc, e'.hom_inv_id, Category.comp_id]
    _ = e.hom ≫ (b ≫ e'.inv) := Category.assoc _ _ _

/-- Identity comonad maps give identity coefficient-homology comparisons. -/
@[simp]
theorem mappedNormalizedResolutionComparisonHomologyIso_id (n : ℕ) :
    mappedNormalizedResolutionComparisonHomologyIso F (𝟙 G) M hG hG edG edG K n =
      Iso.refl _ := by
  apply Iso.ext
  change HomologicalComplex.homologyMap
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (normalizedResolutionChange (𝟙 G) M)) n = 𝟙 _
  rw [normalizedResolutionChange_id,
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_id, HomologicalComplex.homologyMap_id]

/-- Composing actual comonad morphisms composes their earned coefficient-homology isos. -/
theorem mappedNormalizedResolutionComparisonHomologyIso_comp (ψ : H ⟶ J)
    (hJ : ∀ n : ℕ,
      Projective ((resolutionAugmented J M).left.obj (Opposite.op (SimplexCategory.mk n))))
    (edJ : SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped F (resolutionAugmented J M))) (n : ℕ) :
    mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K n ≪≫
        mappedNormalizedResolutionComparisonHomologyIso F ψ M hH hJ edH edJ K n =
      mappedNormalizedResolutionComparisonHomologyIso F (φ ≫ ψ) M hG hJ edG edJ K n := by
  apply Iso.ext
  change HomologicalComplex.homologyMap
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M)) n ≫
        HomologicalComplex.homologyMap
          ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
            (normalizedResolutionChange ψ M)) n =
    HomologicalComplex.homologyMap
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (normalizedResolutionChange (φ ≫ ψ) M)) n
  rw [← HomologicalComplex.homologyMap_comp,
    ← (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map f) n)
      (normalizedResolutionChange_comp φ ψ M)

/-- Distinct actual comonad maps give the same coefficient-homology comparison iso. -/
theorem mappedNormalizedResolutionComparisonHomologyIso_map_eq (ψ : G ⟶ H) (n : ℕ) :
    mappedNormalizedResolutionComparisonHomologyIso F φ M hG hH edG edH K n =
      mappedNormalizedResolutionComparisonHomologyIso F ψ M hG hH edG edH K n := by
  apply Iso.ext
  exact mappedNormalizedResolutionChange_homologyMap_eq F φ M hG hH edG edH K ψ n

end CoefficientCoherence

end ProjectiveComparison

section DiagramComparison

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  (φ : G ⟶ H)
  (hG : ∀ (M : C) (n : ℕ),
    Projective ((resolutionAugmented G M).left.obj (Opposite.op (SimplexCategory.mk n))))
  (hH : ∀ (M : C) (n : ℕ),
    Projective ((resolutionAugmented H M).left.obj (Opposite.op (SimplexCategory.mk n))))
  (edG : ∀ M : C, SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (resolutionAugmented G M)))
  (edH : ∀ M : C, SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (resolutionAugmented H M)))
  {A : Type uA} [Category.{vA} A] [Abelian A]

/-- The actual normalized comonad comparisons assemble on the existing homology diagrams.
Their naturality needs no compatibility between the chosen extra degeneracies. -/
def mappedNormalizedResolutionComparisonNatIso (K : C ⥤ A) [K.Additive] (n : ℕ) :
    NormalizedResolutionDerivedDiagram.homologyDiagram (resolutionAugmentedFunctor G) K n ≅
      NormalizedResolutionDerivedDiagram.homologyDiagram (resolutionAugmentedFunctor H) K n :=
  NatIso.ofComponents
    (fun M => mappedNormalizedResolutionComparisonHomologyIso
      F φ M (hG M) (hH M) (edG M) (edH M) K n) (by
    intro M N f
    change HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((normalizedMooreComplex C).map (resolutionHom G f).left)) n ≫
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ N)) n =
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M)) n ≫
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((normalizedMooreComplex C).map (resolutionHom H f).left)) n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp,
      ← (K.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp]
    exact congrArg (fun g => HomologicalComplex.homologyMap
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map g) n)
        (normalizedResolutionChange_naturality φ f).symm)

/-- The diagram comparison component is the homology map of the actual Moore comparison. -/
@[simp]
theorem mappedNormalizedResolutionComparisonNatIso_hom_app
    (K : C ⥤ A) [K.Additive] (n : ℕ) (M : C) :
    (mappedNormalizedResolutionComparisonNatIso F φ hG hH edG edH K n).hom.app M =
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedResolutionChange φ M)) n :=
  rfl

/-- The inverse component is the inverse of the independently earned point comparison. -/
@[simp]
theorem mappedNormalizedResolutionComparisonNatIso_inv_app
    (K : C ⥤ A) [K.Additive] (n : ℕ) (M : C) :
    (mappedNormalizedResolutionComparisonNatIso F φ hG hH edG edH K n).inv.app M =
      (mappedNormalizedResolutionComparisonHomologyIso
        F φ M (hG M) (hH M) (edG M) (edH M) K n).inv := rfl

/-- The actual diagram isomorphism commutes with any additive coefficient transformation. -/
@[reassoc]
theorem mappedNormalizedResolutionComparisonNatIso_coefficient
    {K K' : C ⥤ A} [K.Additive] [K'.Additive] (τ : K ⟶ K') (n : ℕ) :
    Functor.whiskerLeft
        (resolutionAugmentedFunctor G ⋙ SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C)
        (Functor.whiskerRight (τ.mapHomologicalComplex (ComplexShape.down ℕ))
          (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n)) ≫
      (mappedNormalizedResolutionComparisonNatIso F φ hG hH edG edH K' n).hom =
    (mappedNormalizedResolutionComparisonNatIso F φ hG hH edG edH K n).hom ≫
      Functor.whiskerLeft
        (resolutionAugmentedFunctor H ⋙ SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C)
        (Functor.whiskerRight (τ.mapHomologicalComplex (ComplexShape.down ℕ))
          (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n)) := by
  apply NatTrans.ext
  funext M
  exact mappedNormalizedResolutionComparisonHomologyIso_coefficient_hom
    F φ M (hG M) (hH M) (edG M) (edH M) τ n

/-- Identity comonad morphisms retain the identity on the existing coefficient homology diagram. -/
@[simp]
theorem mappedNormalizedResolutionComparisonNatIso_id (K : C ⥤ A) [K.Additive] (n : ℕ) :
    mappedNormalizedResolutionComparisonNatIso F (𝟙 G) hG hG edG edG K n = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  exact congrArg Iso.hom
    (mappedNormalizedResolutionComparisonHomologyIso_id F M (hG M) (edG M) (K := K) n)

/-- Changing comonad maps does not change the earned natural coefficient-homology iso. -/
theorem mappedNormalizedResolutionComparisonNatIso_map_eq
    (K : C ⥤ A) [K.Additive] (ψ : G ⟶ H) (n : ℕ) :
    mappedNormalizedResolutionComparisonNatIso F φ hG hH edG edH K n =
      mappedNormalizedResolutionComparisonNatIso F ψ hG hH edG edH K n := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  exact congrArg Iso.hom
    (mappedNormalizedResolutionComparisonHomologyIso_map_eq
      F φ M (hG M) (hH M) (edG M) (edH M) (K := K) ψ n)

/-- Actual comonad composition coheres on the existing coefficient homology diagrams. -/
theorem mappedNormalizedResolutionComparisonNatIso_comp (K : C ⥤ A) [K.Additive]
    (ψ : H ⟶ J)
    (hJ : ∀ (M : C) (n : ℕ),
      Projective ((resolutionAugmented J M).left.obj (Opposite.op (SimplexCategory.mk n))))
    (edJ : ∀ M : C, SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped F (resolutionAugmented J M))) (n : ℕ) :
    mappedNormalizedResolutionComparisonNatIso F φ hG hH edG edH K n ≪≫
        mappedNormalizedResolutionComparisonNatIso F ψ hH hJ edH edJ K n =
      mappedNormalizedResolutionComparisonNatIso F (φ ≫ ψ) hG hJ edG edJ K n := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  exact congrArg Iso.hom
    (mappedNormalizedResolutionComparisonHomologyIso_comp
      F φ M (hG M) (hH M) (edG M) (edH M) (K := K) ψ (hJ M) (edJ M) n)

end DiagramComparison

end CategoryTheory.Comonad

end
