/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalHomologyComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalCoefficientComposition
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalLocalizedComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalComparisonLeftDerived
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public meta import Mathlib.Tactic

/-!
# Scalar-normalized rational CE models for homology comparison

The actual original complex has a nonzero differential. Invertible rational
coefficient maps normalize its degree-zero augmentation; the boundary and
homology augmentations and all twelve CE fields are then reconstructed before
using the bounded total theorem, with independently supplied valid bounds.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CategoryTheory.CartanEilenbergResolutionInt

namespace MathlibExtTest.CartanEilenbergIntTotalHomologyComparison

private abbrev C := ModuleCat ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ

private instance intGridHasTotal
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) :
    K.HasTotal (ComplexShape.down ℤ) := fun n => by
  infer_instance

/-- A genuine nonnegative complex: its first differential is the identity,
and all original terms are nonzero rational modules. -/
private def originalNat : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => V)
    (fun n => if n = 0 then 𝟙 V else 0)
    (fun n => by
      change (if n + 1 = 0 then 𝟙 V else 0) ≫
        (if n = 0 then 𝟙 V else 0) = 0
      rw [if_neg (by omega), zero_comp])

private def original (b : ℤ) : ChainComplex C ℤ :=
  originalNat.extend (ComplexShape.embeddingDownNatToIntShift b)

private theorem original_zero_below (b p : ℤ) (hp : p < b) :
    IsZero ((original b).X p) :=
  HomologicalComplex.isZero_extendDownNatToIntShift_X_lt originalNat b p hp

private def originalAtBoundIso (b : ℤ) : (original b).X b ≅ V :=
  originalNat.extendXIso (ComplexShape.embeddingDownNatToIntShift b) (by
    change b + 0 = b
    exact add_zero b)

private def bicomplex (b : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  resolutionZeroTarget (original b)

/-- The actual rational coefficient automorphism, not a supplied model isomorphism. -/
private def coefficientIso (u : ℚˣ) (A : ChainComplex C ℤ) : A ≅ A where
  hom := u • 𝟙 A
  inv := u⁻¹ • 𝟙 A
  hom_inv_id := by
    rw [Linear.units_smul_comp, Category.id_comp, smul_smul]
    simp only [mul_inv_cancel, one_smul]
  inv_hom_id := by
    rw [Linear.units_smul_comp, Category.id_comp, smul_smul]
    simp only [inv_mul_cancel, one_smul]

private def augmentationIso (u : ℚˣ) (b : ℤ) : (bicomplex b).flip.X 0 ≅ original b :=
  HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (original b) ≪≫
    coefficientIso u (original b)

private abbrev augmentation (u : ℚˣ) (b : ℤ) : (bicomplex b).flip.X 0 ⟶ original b :=
  (augmentationIso u b).hom

private theorem cell_isZero (b p q : ℤ) (hq : q ≠ 0) :
    IsZero (((bicomplex b).X p).X q) :=
  resolutionZeroTarget_cell_isZero (original b) p q hq

private theorem row_isZero (b q : ℤ) (hq : q ≠ 0) :
    IsZero ((bicomplex b).flip.X q) := by
  change IsZero (((HomologicalComplex.single (ChainComplex C ℤ)
    (ComplexShape.down ℤ) 0).obj (original b)).X q)
  exact HomologicalComplex.isZero_single_obj_X
    (ComplexShape.down ℤ) 0 (original b) q hq

private theorem vertical_zero (b : ℤ) : (bicomplex b).flip.d 1 0 = 0 := by
  change ((HomologicalComplex.single (ChainComplex C ℤ)
    (ComplexShape.down ℤ) 0).obj (original b)).d 1 0 = 0
  rw [HomologicalComplex.single_obj_d]

private def boundaryAugmentation (u : ℚˣ) (b p : ℤ) :
    hBoundaries (bicomplex b) p ⟶ (ChainComplex.single₀ C).obj ((original b).boundaries p) :=
  (ChainComplex.toSingle₀Equiv (hBoundaries (bicomplex b) p)
    ((original b).boundaries p)).symm
    ⟨boundariesMap (augmentation u b) p, by
      change boundariesMap ((bicomplex b).flip.d 1 0) p ≫
        boundariesMap (augmentation u b) p = 0
      rw [vertical_zero, boundariesMap_zero, zero_comp]⟩

private def homologyAugmentation (u : ℚˣ) (b p : ℤ) :
    hHomologyCx (bicomplex b) p ⟶ (ChainComplex.single₀ C).obj ((original b).homology p) :=
  (ChainComplex.toSingle₀Equiv (hHomologyCx (bicomplex b) p)
    ((original b).homology p)).symm
    ⟨homologyMap (augmentation u b) p, by
      change homologyMap ((bicomplex b).flip.d 1 0) p ≫
        homologyMap (augmentation u b) p = 0
      rw [vertical_zero, homologyMap_zero, zero_comp]⟩

private theorem boundaryAugmentation_component_isIso (u : ℚˣ) (b p : ℤ) (n : ℕ) :
    IsIso ((boundaryAugmentation u b p).f n) := by
  cases n with
  | zero =>
      have h : (boundaryAugmentation u b p).f 0 = boundariesMap (augmentation u b) p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (boundariesMap (augmentation u b) p) := by
        change IsIso ((boundariesFunctor C (ComplexShape.down ℤ) p).map (augmentation u b))
        infer_instance
      exact h.symm ▸ hMap
  | succ n =>
      have hSource : IsZero ((hBoundaries (bicomplex b) p).X (n + 1)) :=
        (boundariesFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero b ((n + 1 : ℕ) : ℤ) (by omega))
      exact hSource.isIso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
          ((original b).boundaries p) (n + 1) (by omega)) _

private theorem homologyAugmentation_component_isIso (u : ℚˣ) (b p : ℤ) (n : ℕ) :
    IsIso ((homologyAugmentation u b p).f n) := by
  cases n with
  | zero =>
      have h : (homologyAugmentation u b p).f 0 = homologyMap (augmentation u b) p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (homologyMap (augmentation u b) p) := by
        change IsIso ((homologyFunctor C (ComplexShape.down ℤ) p).map (augmentation u b))
        infer_instance
      exact h.symm ▸ hMap
  | succ n =>
      have hSource : IsZero ((hHomologyCx (bicomplex b) p).X (n + 1)) :=
        (homologyFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero b ((n + 1 : ℕ) : ℤ) (by omega))
      exact hSource.isIso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
          ((original b).homology p) (n + 1) (by omega)) _

private def boundaryResolution (u : ℚˣ) (b p : ℤ) : ProjectiveResolution ((original b).boundaries p) where
  complex := hBoundaries (bicomplex b) p
  projective n := by
    letI : Module.Projective ℚ ((hBoundaries (bicomplex b) p).X n) := Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  π := boundaryAugmentation u b p
  quasiIso := by
    let _ : ∀ n : ℕ, IsIso ((boundaryAugmentation u b p).f n) :=
      boundaryAugmentation_component_isIso u b p
    let _ : IsIso (boundaryAugmentation u b p) := HomologicalComplex.Hom.isIso_of_components _
    infer_instance

private def homologyResolution (u : ℚˣ) (b p : ℤ) : ProjectiveResolution ((original b).homology p) where
  complex := hHomologyCx (bicomplex b) p
  projective n := by
    letI : Module.Projective ℚ ((hHomologyCx (bicomplex b) p).X n) := Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  π := homologyAugmentation u b p
  quasiIso := by
    let _ : ∀ n : ℕ, IsIso ((homologyAugmentation u b p).f n) :=
      homologyAugmentation_component_isIso u b p
    let _ : IsIso (homologyAugmentation u b p) := HomologicalComplex.Hom.isIso_of_components _
    infer_instance

private def model (u : ℚˣ) (b : ℤ) : CartanEilenbergResolutionInt (original b) where
  bicomplex := bicomplex b
  vanishes p q hq := cell_isZero b p q (by omega)
  col_zero p hp q := by
    by_cases hq : q = 0
    · subst q
      rw [IsZero.iff_id_eq_zero]
      let e : ((bicomplex b).X p).X 0 ≅ (original b).X p :=
        (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso (augmentationIso u b)
      apply (cancel_mono e.hom).1
      exact (Category.id_comp e.hom).trans
        ((hp.eq_of_tgt e.hom 0).trans
          (zero_comp : (0 : ((bicomplex b).X p).X 0 ⟶ _) ≫ e.hom = 0).symm)
    · exact cell_isZero b p q hq
  projective p q := by
    letI : Module.Projective ℚ (((bicomplex b).X p).X q) := Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  aug := augmentation u b
  aug_vertical_zero p := by
    change ((bicomplex b).flip.d 1 0).f p ≫ (augmentation u b).f p = 0
    rw [vertical_zero, HomologicalComplex.zero_f, zero_comp]
  boundariesAug := boundaryAugmentation u b
  homologyAug := homologyAugmentation u b
  boundaries_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  homology_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  boundaries_resolution p := ⟨boundaryResolution u b p, rfl, rfl⟩
  homology_resolution p := ⟨homologyResolution u b p, rfl, rfl⟩

/-- A second genuine normalization of the same original rational complex. -/
private def three : ℚˣ := ⟨3, 1 / 3, by norm_num, by norm_num⟩

/-- A nonidentity original and bicomplex map for the naturality caller. -/
private def two : ℚˣ := ⟨2, 1 / 2, by norm_num, by norm_num⟩

private def scalarBicomplexMap (s : ℚˣ) (b : ℤ) :
    bicomplex b ⟶ bicomplex b := s • 𝟙 (bicomplex b)

private theorem scalar_augmentation_square (u s : ℚˣ) (b : ℤ) :
    colZeroMap (scalarBicomplexMap s b) ≫ (model u b).aug =
      (model u b).aug ≫ (coefficientIso s (original b)).hom := by
  change (s • 𝟙 ((bicomplex b).flip.X 0)) ≫
      (augmentationIso u b).hom = (augmentationIso u b).hom ≫ (s • 𝟙 (original b))
  simp only [Linear.units_smul_comp, Linear.comp_units_smul,
    Category.id_comp, Category.comp_id]

/-- The actual reciprocal-scalar bicomplex map respects the differently
normalized stored augmentations over the identity original map. -/
private theorem reciprocal_augmentation_square (b : ℤ) :
    colZeroMap (scalarBicomplexMap three⁻¹ b) ≫ (model three b).aug =
      (model 1 b).aug := by
  rw [scalar_augmentation_square]
  let A := original b
  let e : (bicomplex b).flip.X 0 ≅ A :=
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (original b)
  let q : A ≅ A := coefficientIso three A
  change (e.hom ≫ q.hom) ≫ q.inv = e.hom ≫ ((1 : ℚˣ) • 𝟙 A)
  rw [one_smul]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun f : A ⟶ A => e.hom ≫ f) q.hom_inv_id)

private theorem original_zero_below_minus_four (p : ℤ) (hp : p < -4) :
    IsZero ((original (-3)).X p) :=
  original_zero_below (-3) p (by omega)

private theorem original_zero_below_minus_five (p : ℤ) (hp : p < -5) :
    IsZero ((original (-3)).X p) :=
  original_zero_below (-3) p (by omega)

/-- Degree two of the original nonnegative complex has zero incoming and
outgoing differentials; the shifted integer degree is minus one. -/
private def originalNonzeroHomologyIso : (original (-3)).homology (-1) ≅ V :=
  originalNat.extendHomologyIso (ComplexShape.embeddingDownNatToIntShift (-3))
      (j := (2 : ℕ)) (j' := (-1 : ℤ)) (by
        change -3 + (2 : ℤ) = -1
        norm_num) ≪≫
    (originalNat.isoHomologyπ 3 2
      ((ComplexShape.down ℕ).prev_eq' (by change 2 + 1 = 3; omega))
      (by rfl)).symm ≪≫
    originalNat.iCyclesIso 2 1
      ((ComplexShape.down ℕ).next_eq' (by change 1 + 1 = 2; omega)) (by rfl)

private theorem not_isZero_of_iso_V {W : C} (e : W ≅ V) : ¬ IsZero W := by
  intro h
  have hz : e.inv = 0 := h.eq_of_tgt _ _
  have hV : (𝟙 V) = 0 := by
    rw [← e.inv_hom_id, hz, zero_comp]
  have hv := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) hV
  norm_num at hv

example : ¬ IsZero ((original (-3)).homology (-1)) :=
  not_isZero_of_iso_V originalNonzeroHomologyIso

/-- The differently normalized total has actual nonzero homology in the
comparison degree, earned from its constructed twelve-field CE model. -/
example : ¬ IsZero ((model three (-3)).totalComplex.homology (-1)) :=
  not_isZero_of_iso_V
    ((model three (-3)).totalAugmentationHomologyIso
      (-3) (original_zero_below (-3)) (-1) ≪≫ originalNonzeroHomologyIso)

example : originalNat.d 1 0 = 𝟙 V := by rfl

example : QuasiIso (model 1 (-3)).totalAugmentation :=
  (model 1 (-3)).quasiIso_totalAugmentation_of_termwise_bound
    (-3) (original_zero_below (-3))

example : QuasiIso (model three (-3)).totalAugmentation :=
  (model three (-3)).quasiIso_totalAugmentation_of_termwise_bound
    (-3) (original_zero_below (-3))

/-- The supplied reciprocal-scalar map represents the comparison in an
actual nonzero homology degree. Its augmentation square was proved above. -/
example :
    homologyMap (HomologicalComplex₂.total.map (scalarBicomplexMap three⁻¹ (-3))
      (ComplexShape.down ℤ)) (-1) =
    (totalHomologyComparisonIso (model 1 (-3)) (model three (-3))
      (-3) (original_zero_below (-3)) (-1)).hom :=
  homologyMap_totalMap_eq_totalHomologyComparisonIso
    (model 1 (-3)) (model three (-3)) (scalarBicomplexMap three⁻¹ (-3))
    (reciprocal_augmentation_square (-3)) (-3) (original_zero_below (-3)) (-1)

example :
    totalHomologyComparisonIso (model 1 (-3)) (model two (-3))
        (-3) (original_zero_below (-3)) (-1) ≪≫
      totalHomologyComparisonIso (model two (-3)) (model three (-3))
        (-3) (original_zero_below (-3)) (-1) =
      totalHomologyComparisonIso (model 1 (-3)) (model three (-3))
        (-3) (original_zero_below (-3)) (-1) :=
  totalHomologyComparisonIso_trans (model 1 (-3)) (model two (-3))
    (model three (-3)) (-3) (original_zero_below (-3)) (-1)

example :
    (model three (-3)).totalAugmentationHomologyIso
        (-4) original_zero_below_minus_four (-1) =
      (model three (-3)).totalAugmentationHomologyIso
        (-3) (original_zero_below (-3)) (-1) :=
  (model three (-3)).totalAugmentationHomologyIso_bound_independent
    (-4) (-3) original_zero_below_minus_four (original_zero_below (-3)) (-1)

/-- The reciprocal map also represents the comparison after localization,
with independent valid bounds on its actual source and target totals. -/
example [HasDerivedCategory C] :
    (DerivedCategory.Minus.Q C).map
        ((model 1 (-3)).totalCochainMinusMap (model three (-3))
          (scalarBicomplexMap three⁻¹ (-3)) (-4) (-3)
          original_zero_below_minus_four (original_zero_below (-3))) =
      (localizedTotalComparisonIso (model 1 (-3)) (model three (-3))
        (-4) (-3) original_zero_below_minus_four (original_zero_below (-3))).hom :=
  localizedTotalMap_eq_localizedTotalComparisonIso
    (model 1 (-3)) (model three (-3)) (scalarBicomplexMap three⁻¹ (-3))
    (reciprocal_augmentation_square (-3)) (-4) (-3)
    original_zero_below_minus_four (original_zero_below (-3))

example [HasDerivedCategory C] :
    localizedTotalComparisonIso (model 1 (-3)) (model two (-3))
        (-5) (-4) original_zero_below_minus_five original_zero_below_minus_four ≪≫
      localizedTotalComparisonIso (model two (-3)) (model three (-3))
        (-4) (-3) original_zero_below_minus_four (original_zero_below (-3)) =
      localizedTotalComparisonIso (model 1 (-3)) (model three (-3))
        (-5) (-3) original_zero_below_minus_five (original_zero_below (-3)) :=
  localizedTotalComparisonIso_trans (model 1 (-3)) (model two (-3))
    (model three (-3)) (-5) (-4) (-3) original_zero_below_minus_five
    original_zero_below_minus_four (original_zero_below (-3))

/-- Scalar-two original and bicomplex maps give the actual localized
comparison square for four independently chosen valid bounds. -/
example [HasDerivedCategory C] :
    (DerivedCategory.Minus.Q C).map
        ((model 1 (-3)).totalCochainMinusMap (model 1 (-3))
          (scalarBicomplexMap two (-3)) (-5) (-3)
          original_zero_below_minus_five (original_zero_below (-3))) ≫
        (localizedTotalComparisonIso (model 1 (-3)) (model three (-3))
          (-3) (-4) (original_zero_below (-3)) original_zero_below_minus_four).hom =
      (localizedTotalComparisonIso (model 1 (-3)) (model three (-3))
        (-5) (-4) original_zero_below_minus_five original_zero_below_minus_four).hom ≫
        (DerivedCategory.Minus.Q C).map
          ((model three (-3)).totalCochainMinusMap (model three (-3))
            (scalarBicomplexMap two (-3)) (-4) (-4)
            original_zero_below_minus_four original_zero_below_minus_four) :=
  localizedTotalComparisonIso_naturality
    (model 1 (-3)) (model three (-3)) (model 1 (-3)) (model three (-3))
    (coefficientIso two (original (-3))).hom
    (scalarBicomplexMap two (-3)) (scalarBicomplexMap two (-3))
    (scalar_augmentation_square 1 two (-3))
    (scalar_augmentation_square three two (-3))
    (-5) (-4) (-3) (-4) original_zero_below_minus_five original_zero_below_minus_four
    (original_zero_below (-3)) original_zero_below_minus_four

/-- Both scalar-normalized models and their twelve fields are constructed above.
The supplied original and bicomplex maps multiply by two, and the two valid
source/target bounds differ. No desired comparison or quasi-isomorphism is an input. -/
example (n : ℤ) :
    homologyMap (HomologicalComplex₂.total.map (scalarBicomplexMap two (-3))
      (ComplexShape.down ℤ)) n ≫
        (totalHomologyComparisonIso (model 1 (-3)) (model three (-3))
          (-3) (original_zero_below (-3)) n).hom =
      (totalHomologyComparisonIso (model 1 (-3)) (model three (-3))
        (-4) original_zero_below_minus_four n).hom ≫
          homologyMap (HomologicalComplex₂.total.map (scalarBicomplexMap two (-3))
            (ComplexShape.down ℤ)) n :=
  totalHomologyComparisonIso_naturality
    (model 1 (-3)) (model three (-3)) (model 1 (-3)) (model three (-3))
    (coefficientIso two (original (-3))).hom
    (scalarBicomplexMap two (-3)) (scalarBicomplexMap two (-3))
    (scalar_augmentation_square 1 two (-3))
    (scalar_augmentation_square three two (-3))
    (-4) (-3) original_zero_below_minus_four (original_zero_below (-3)) n

/-- The actual left-derived identity counit transports the universal comparison
to the mapped models, at two independent valid bounds. -/
example [HasDerivedCategory C] [EnoughProjectives C] :
    (𝟭 C).leftDerivedFunctorMinus.map
        (localizedTotalComparisonIso (model 1 (-3)) (model three (-3))
          (-4) (-3) original_zero_below_minus_four (original_zero_below (-3))).hom ≫
        (𝟭 C).leftDerivedFunctorMinusCounit.app
          ((model three (-3)).totalCochainMinus (-3) (original_zero_below (-3))) =
      (𝟭 C).leftDerivedFunctorMinusCounit.app
          ((model 1 (-3)).totalCochainMinus (-4) original_zero_below_minus_four) ≫
        (mappedTotalModelComparisonIso (𝟭 C) (model 1 (-3)) (model three (-3))
          (-4) original_zero_below_minus_four).hom :=
  localizedTotalComparisonIso_leftDerivedFunctorMinus (𝟭 C)
    (model 1 (-3)) (model three (-3)) (-4) (-3)
    original_zero_below_minus_four (original_zero_below (-3))

/-- An actual additive coefficient functor, with two rational coordinates. -/
private def doublingFunctor : C ⥤ C where
  obj X := X ⊞ X
  map f := biprod.map f f
  map_id X := by
    apply biprod.hom_ext <;> simp
  map_comp f g := by
    apply biprod.hom_ext <;> simp [Category.assoc]

private instance doublingFunctor_additive : doublingFunctor.Additive where
  map_add {X Y f g} := by
    change biprod.map (f + g) (f + g) =
      (biprod.map f f : X ⊞ X ⟶ Y ⊞ Y) + biprod.map g g
    apply biprod.hom_ext
    · simp only [biprod.map_fst, Preadditive.add_comp, Preadditive.comp_add]
    · simp only [biprod.map_snd, Preadditive.add_comp, Preadditive.comp_add]

/-- Projection to the first coordinate followed by its injection is a genuine
noninvertible coefficient natural transformation. -/
private def coefficientProjection : doublingFunctor ⟶ doublingFunctor where
  app X := (biprod.fst : X ⊞ X ⟶ X) ≫ (biprod.inl : X ⟶ X ⊞ X)
  naturality {X Y} f := by
    dsimp [doublingFunctor]
    simp [Category.assoc]

example :
    (biprod.inl : V ⟶ V ⊞ V) ≫ coefficientProjection.app V ≫
      (biprod.fst : V ⊞ V ⟶ V) = 𝟙 V := by
  change (biprod.inl : V ⟶ V ⊞ V) ≫
    ((biprod.fst : V ⊞ V ⟶ V) ≫ (biprod.inl : V ⟶ V ⊞ V)) ≫
      (biprod.fst : V ⊞ V ⟶ V) = 𝟙 V
  simp only [Category.assoc, biprod.inl_fst_assoc (X := V) (Y := V),
    biprod.inl_fst (X := V) (Y := V), Category.id_comp, Category.comp_id]

example : (biprod.inr : V ⟶ V ⊞ V) ≫ coefficientProjection.app V = 0 := by
  change (biprod.inr : V ⟶ V ⊞ V) ≫
    (biprod.fst : V ⊞ V ⟶ V) ≫ (biprod.inl : V ⟶ V ⊞ V) = 0
  rw [← Category.assoc, biprod.inr_fst (X := V) (Y := V), zero_comp]

example : ¬ IsIso (coefficientProjection.app V) := by
  intro h
  letI := h
  have hi : (biprod.inr : V ⟶ V ⊞ V) = 0 := by
    apply (cancel_mono (coefficientProjection.app V)).1
    change (biprod.inr : V ⟶ V ⊞ V) ≫
      (biprod.fst : V ⊞ V ⟶ V) ≫ (biprod.inl : V ⟶ V ⊞ V) =
      (0 : V ⟶ V ⊞ V) ≫ (biprod.fst : V ⊞ V ⟶ V) ≫
        (biprod.inl : V ⟶ V ⊞ V)
    simp only [← Category.assoc, biprod.inr_fst (X := V) (Y := V), zero_comp]
  have hV : (𝟙 V) = 0 := by
    calc
      (𝟙 V) = (biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.snd : V ⊞ V ⟶ V) := by simp
      _ = 0 := by rw [hi, zero_comp]
  have hv := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) hV
  norm_num at hv

/-- Native counit naturality computes the actual noninvertible coefficient map
on a constructed scalar-three CE model. -/
example [HasDerivedCategory C] [EnoughProjectives C] :
    coefficientProjection.leftDerivedFunctorMinus.app
        ((DerivedCategory.Minus.Q C).obj
          (originalCochainMinus (original (-3)) (-3) (original_zero_below (-3)))) ≫
        ((model three (-3)).leftDerivedTotalModelIso doublingFunctor
          (-3) (original_zero_below (-3))).hom =
      ((model three (-3)).leftDerivedTotalModelIso doublingFunctor
        (-3) (original_zero_below (-3))).hom ≫
        (DerivedCategory.Minus.Q C).map
          (coefficientProjection.mapCochainComplexMinus.app
            ((model three (-3)).totalCochainMinus (-3) (original_zero_below (-3)))) :=
  (model three (-3)).leftDerivedTotalModelIso_coefficient_naturality
    coefficientProjection (-3) (original_zero_below (-3))

/-- The two actual normalized models and independent bounds give comparison
naturality for the noninvertible first-coordinate coefficient projection. -/
example [HasDerivedCategory C] [EnoughProjectives C] :
    (mappedTotalModelComparisonIso doublingFunctor (model 1 (-3)) (model three (-3))
      (-4) original_zero_below_minus_four).hom ≫
        (DerivedCategory.Minus.Q C).map
          (coefficientProjection.mapCochainComplexMinus.app
            ((model three (-3)).totalCochainMinus (-3) (original_zero_below (-3)))) =
      (DerivedCategory.Minus.Q C).map
          (coefficientProjection.mapCochainComplexMinus.app
            ((model 1 (-3)).totalCochainMinus (-4) original_zero_below_minus_four)) ≫
        (mappedTotalModelComparisonIso doublingFunctor (model 1 (-3)) (model three (-3))
          (-4) original_zero_below_minus_four).hom :=
  mappedTotalModelComparisonIso_coefficient_naturality
    (model 1 (-3)) (model three (-3)) coefficientProjection (-4) (-3)
    original_zero_below_minus_four (original_zero_below (-3))

/-- The first coefficient projection kills the second inner coordinate in
the first outer block after composition with the actual doubling functor. -/
example :
    ((biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V))) ≫
        (Functor.whiskerRight coefficientProjection doublingFunctor).app V = 0 := by
  change ((biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V))) ≫
    biprod.map ((biprod.fst : V ⊞ V ⟶ V) ≫ (biprod.inl : V ⟶ V ⊞ V))
      ((biprod.fst : V ⊞ V ⟶ V) ≫ (biprod.inl : V ⟶ V ⊞ V)) = 0
  simp [Category.assoc]

/-- The target coefficient projection retains that same actual coordinate.
The two whiskered transformations therefore test different composite maps. -/
example :
    ((biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V))) ≫
        (Functor.whiskerLeft doublingFunctor coefficientProjection).app V =
      (biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V)) := by
  change ((biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V))) ≫
    ((biprod.fst : (V ⊞ V) ⊞ (V ⊞ V) ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V))) = _
  simp [Category.assoc]

/-- The retained coordinate is nonzero over the actual rational module, so
the two composite projection tests distinguish nonzero maps. -/
example :
    ((biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V)) :
      V ⟶ (V ⊞ V) ⊞ (V ⊞ V)) ≠ 0 := by
  intro h
  have hV : (𝟙 V) = 0 := by
    calc
      (𝟙 V) = ((biprod.inr : V ⟶ V ⊞ V) ≫ (biprod.inl : V ⊞ V ⟶ (V ⊞ V) ⊞ (V ⊞ V))) ≫
          (biprod.fst : (V ⊞ V) ⊞ (V ⊞ V) ⟶ V ⊞ V) ≫
            (biprod.snd : V ⊞ V ⟶ V) := by
            simp [Category.assoc]
      _ = 0 := by rw [h]; simp
  have hv := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) hV
  norm_num at hv

/-- The genuine noninvertible source projection commutes with the native
derived composition map for the two actual doubling functors. -/
example [HasDerivedCategory C] [EnoughProjectives C] :
    Functor.whiskerRight coefficientProjection.leftDerivedFunctorMinus
        doublingFunctor.leftDerivedFunctorMinus ≫
        doublingFunctor.leftDerivedFunctorMinusComp doublingFunctor =
      doublingFunctor.leftDerivedFunctorMinusComp doublingFunctor ≫
        (Functor.whiskerRight coefficientProjection doublingFunctor).leftDerivedFunctorMinus :=
  Functor.leftDerivedFunctorMinusComp_naturality_source
    (G := doublingFunctor) coefficientProjection

/-- The genuine noninvertible target projection gives the other native
composition square, through naturality along the first derived counit. -/
example [HasDerivedCategory C] [EnoughProjectives C] :
    Functor.whiskerLeft doublingFunctor.leftDerivedFunctorMinus
        coefficientProjection.leftDerivedFunctorMinus ≫
        doublingFunctor.leftDerivedFunctorMinusComp doublingFunctor =
      doublingFunctor.leftDerivedFunctorMinusComp doublingFunctor ≫
        (Functor.whiskerLeft doublingFunctor coefficientProjection).leftDerivedFunctorMinus :=
  Functor.leftDerivedFunctorMinusComp_naturality_target
    (F := doublingFunctor) coefficientProjection

/-- The actual scalar-three CE total computes the composite coefficient
functor through the canonical derived composition map and native target counit. -/
example [HasDerivedCategory C] [EnoughProjectives C] :
    (doublingFunctor.leftDerivedFunctorMinusComp doublingFunctor).app
        ((DerivedCategory.Minus.Q C).obj
          (originalCochainMinus (original (-3)) (-3) (original_zero_below (-3)))) ≫
        ((model three (-3)).leftDerivedTotalModelIso
          (doublingFunctor ⋙ doublingFunctor) (-3) (original_zero_below (-3))).hom =
      doublingFunctor.leftDerivedFunctorMinus.map
        ((model three (-3)).leftDerivedTotalModelIso
          doublingFunctor (-3) (original_zero_below (-3))).hom ≫
        doublingFunctor.leftDerivedFunctorMinusCounit.app
          (doublingFunctor.mapCochainComplexMinus.obj
            ((model three (-3)).totalCochainMinus (-3) (original_zero_below (-3)))) :=
  leftDerivedTotalModelIso_comp_counit doublingFunctor doublingFunctor
    (model three (-3)) (-3) (original_zero_below (-3))

/-- Two normalized CE models with independent bounds give actual composition
coherence of their canonical mapped-total comparison through the native
target counits. -/
example [HasDerivedCategory C] [EnoughProjectives C] :
    doublingFunctor.leftDerivedFunctorMinus.map
        (mappedTotalModelComparisonIso doublingFunctor (model 1 (-3)) (model three (-3))
          (-4) original_zero_below_minus_four).hom ≫
        doublingFunctor.leftDerivedFunctorMinusCounit.app
          (doublingFunctor.mapCochainComplexMinus.obj
            ((model three (-3)).totalCochainMinus (-3) (original_zero_below (-3)))) =
      doublingFunctor.leftDerivedFunctorMinusCounit.app
          (doublingFunctor.mapCochainComplexMinus.obj
            ((model 1 (-3)).totalCochainMinus (-4) original_zero_below_minus_four)) ≫
        (mappedTotalModelComparisonIso (doublingFunctor ⋙ doublingFunctor)
          (model 1 (-3)) (model three (-3)) (-4) original_zero_below_minus_four).hom :=
  mappedTotalModelComparisonIso_comp_counit doublingFunctor doublingFunctor
    (model 1 (-3)) (model three (-3)) (-4) (-3)
    original_zero_below_minus_four (original_zero_below (-3))

#print axioms CategoryTheory.CartanEilenbergResolutionInt.totalHomologyComparisonIso_naturality
#print axioms CategoryTheory.CartanEilenbergResolutionInt.localizedTotalComparisonIso_naturality
#print axioms CategoryTheory.CartanEilenbergResolutionInt.localizedTotalComparisonIso_leftDerivedFunctorMinus
#print axioms CategoryTheory.CartanEilenbergResolutionInt.mappedTotalModelComparisonIso_coefficient_naturality

#print axioms CategoryTheory.Functor.leftDerivedFunctorMinusComp_fac_app
#print axioms CategoryTheory.Functor.leftDerivedFunctorMinusComp_naturality_source
#print axioms CategoryTheory.Functor.leftDerivedFunctorMinusComp_naturality_target
#print axioms CategoryTheory.CartanEilenbergResolutionInt.mappedTotalModelComparisonIso_comp_counit

end MathlibExtTest.CartanEilenbergIntTotalHomologyComparison
