/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionDefect
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic

/-!
# Native unit Hom-complex homology over a commutative ring

The integer-graded unit complex has a native linear Hom complex whose
degree-zero homology is canonically `R`. Its class map is the original
kernel/cokernel projection. Scalar coefficient maps act by the same scalar
on classes, and their convolution defect on the unit reads `a*a-a`.
Consequently that defect class is nonzero exactly when `a*a-a` is nonzero.

The ring universe is arbitrary. The module category uses that same universe,
as in the native monoidal module-category construction. No field,
nontriviality or expected homology-isomorphism premise is imposed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomComplex.Cochain

universe u

namespace CochainComplex

variable (R : Type u) [CommRing R]
private abbrev M := ModuleCat.{u} R
private abbrev H := CochainComplex (M R) ℤ
local instance instUnitGradedTensor : ∀ (X Y : GradedObject ℤ (M R)),
    GradedObject.HasTensor X Y := by
  intro X Y; dsimp only [GradedObject.HasTensor, GradedObject.HasMap]; intro i; infer_instance
local instance instUnitEmptyLeft : ∀ (X : M R), PreservesColimit (Functor.empty.{0} (M R))
    ((curriedTensor (M R)).obj X) := by intros; infer_instance
local instance instUnitEmptyRight : ∀ (X : M R), PreservesColimit (Functor.empty.{0} (M R))
    ((curriedTensor (M R)).flip.obj X) := by intros; infer_instance
local instance instUnitThreeLeft : ∀ (X Y Z : GradedObject ℤ (M R)),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance instUnitThreeRight : ∀ (X Y Z : GradedObject ℤ (M R)),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance instUnitFour : ∀ (W X Y Z : GradedObject ℤ (M R)),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance
private abbrev I : H R := 𝟙_ (H R)
local instance instCanonicalUnitCoalgebra : ComonObj (I R) := ComonObj.instTensorUnit (H R)
private abbrev K := linearHomComplex R (I R) (I R)
private abbrev S := (K R).sc' (-1) 0 1
private abbrev coord : (I R).X 0 ≅ ModuleCat.of R R :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)

private lemma cochain_other (i : ℤ) (hi : i ≠ 0) (z : HomComplex.Cochain (I R) (I R) i) :
    z = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp : p = 0
  · subst p
    have hq : q ≠ 0 := by omega
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ (M R)) q hq).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ (M R)) p hp).eq_of_src _ _
private lemma left_zero : (S R).f = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change HomComplex.δ (-1) 0 z = 0
  rw [cochain_other R (-1) (by decide) z, HomComplex.δ_zero]
private lemma right_zero : (S R).g = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  exact cochain_other R 1 (by decide) (HomComplex.δ 0 1 z)
private abbrev zeroData := ShortComplex.LeftHomologyData.ofZeros (S R)
  (left_zero R) (right_zero R)
private abbrev scIso := (K R).homologyIsoSc' (-1) 0 1
  (CochainComplex.prev ℤ 0) (CochainComplex.next ℤ 0)
private abbrev termIso : (K R).homology 0 ≅ (K R).X 0 := scIso R ≪≫ (zeroData R).homologyIso

private def evalUnit : (K R).X 0 →ₗ[R] R where
  toFun z := (coord R).hom.hom ((z.v 0 0 rfl).hom ((coord R).inv.hom 1))
  map_add' := by intros; simp [HomComplex.Cochain.add_v]
  map_smul' := by intros; simp [HomComplex.Cochain.smul_v]
private lemma eval_id : evalUnit R (HomComplex.Cochain.ofHom (𝟙 (I R))) = 1 := by
  simp [evalUnit, coord, HomComplex.Cochain.ofHom]
private lemma eval_injective : Function.Injective (evalUnit R) := by
  intro x y h
  apply HomComplex.Cochain.ext
  intro p q hpq
  have hq : q = p := by omega
  subst q
  by_cases hp : p = 0
  · subst p
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    simpa [evalUnit, coord] using h
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ (M R)) p hp).eq_of_src _ _
private lemma eval_scalar (a : R) :
    evalUnit R (HomComplex.Cochain.ofHom (a • 𝟙 (I R))) = a := by
  simp only [HomComplex.Cochain.ofHom_smul, map_smul, eval_id, smul_eq_mul, mul_one]

/-- The canonical native degree-zero unit Hom-complex homology isomorphism. -/
def unitHomComplexHomologyIso :
    (linearHomComplex R (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
      (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))).homology 0 ≅ ModuleCat.of R R := by
  exact termIso R ≪≫ LinearEquiv.toModuleIso (LinearEquiv.ofBijective (evalUnit R)
    ⟨eval_injective R, fun a => ⟨HomComplex.Cochain.ofHom (a • 𝟙 (I R)), eval_scalar R a⟩⟩)

/-- The original native class map; all degree-zero unit Hom cochains are closed. -/
def unitHomComplexClass :
    HomComplex.Cochain (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
      (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) 0 →ₗ[R]
        (linearHomComplex R (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
          (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))).homology 0 := by
  exact (termIso R).inv.hom

private lemma class_is_original_pi : (termIso R).inv =
    (zeroData R).cyclesIso.inv ≫ (S R).homologyπ ≫ (scIso R).inv := by
  have h := (zeroData R).π_comp_homologyIso_inv
  change (𝟙 _) ≫ (zeroData R).homologyIso.inv =
    (zeroData R).cyclesIso.inv ≫ (S R).homologyπ at h
  simp only [Category.id_comp] at h
  simp only [termIso, Iso.trans_inv, h, Category.assoc]

private lemma class_read (z : HomComplex.Cochain (I R) (I R) 0) :
    (unitHomComplexHomologyIso R).hom (unitHomComplexClass R z) = evalUnit R z := by
  change evalUnit R ((termIso R).hom ((termIso R).inv z)) = evalUnit R z
  exact congrArg (evalUnit R) (by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom (termIso R).inv_hom_id z)

/-- Scalar multiplication as an actual coefficient map of the native unit complex. -/
def unitCoefficientMap (a : R) : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) ⟶
    (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) := a • 𝟙 _

/-- Actual coefficient-map composition has the original scalar multiplication law. -/
theorem unitCoefficientMap_comp (a b : R) :
    unitCoefficientMap R a ≫ unitCoefficientMap R b = unitCoefficientMap R (a * b) := by
  simp only [unitCoefficientMap, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, smul_smul]

private lemma unit_convolution (f g : I R ⟶ I R) :
    conv (HomComplex.Cochain.ofHom f) (HomComplex.Cochain.ofHom g) =
      HomComplex.Cochain.ofHom (f ≫ g) := by
  change ((HomComplex.Cochain.ofHom (λ_ (I R)).inv).comp
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom f)
        (HomComplex.Cochain.ofHom g)) (by decide)).comp
      (HomComplex.Cochain.ofHom (λ_ (I R)).hom) (by decide) = _
  rw [HomComplex.Cochain.tensor_ofHom, ← HomComplex.Cochain.ofHom_comp,
    ← HomComplex.Cochain.ofHom_comp]
  apply congrArg HomComplex.Cochain.ofHom
  have hu : (λ_ (I R)).hom = (ρ_ (I R)).hom := by monoidal_coherence
  have hr : f ▷ I R ≫ (λ_ (I R)).hom = (λ_ (I R)).hom ≫ f := by
    rw [hu]; exact MonoidalCategory.rightUnitor_naturality f
  have hr' : f ▷ I R ≫ ((λ_ (I R)).hom ≫ g) = (λ_ (I R)).hom ≫ (f ≫ g) := by
    calc
      _ = (f ▷ I R ≫ (λ_ (I R)).hom) ≫ g := (Category.assoc _ _ _).symm
      _ = ((λ_ (I R)).hom ≫ f) ≫ g := by rw [hr]
      _ = _ := Category.assoc _ _ _
  simp only [MonoidalCategory.tensorHom_def, Category.assoc,
    MonoidalCategory.leftUnitor_naturality]
  rw [hr']
  exact (λ_ (I R)).inv_hom_id_assoc (f ≫ g)

private lemma coefficient_action (a : R) (z : HomComplex.Cochain (I R) (I R) 0) :
    sourceTargetMap (𝟙 (I R)) (unitCoefficientMap R a) z = a • z := by
  simp only [sourceTargetMap_apply, unitCoefficientMap, HomComplex.Cochain.ofHom_smul,
    HomComplex.Cochain.comp_smul, HomComplex.Cochain.id_comp, HomComplex.Cochain.comp_id]

/-- The coefficient action on original native classes is the intrinsic scalar action. -/
theorem unitHomComplexClass_action (a : R) (z : HomComplex.Cochain
    (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) 0) :
    unitHomComplexClass R (sourceTargetMap (𝟙 _) (unitCoefficientMap R a) z) =
      a • unitHomComplexClass R z := by
  rw [coefficient_action, map_smul]

/-- The scalar coefficient map on the original unit class reads the same scalar. -/
theorem unitHomComplexClass_scalar (a : R) :
    (unitHomComplexHomologyIso R).hom
      (unitHomComplexClass R (HomComplex.Cochain.ofHom (unitCoefficientMap R a))) = a := by
  rw [class_read]
  exact eval_scalar R a

private lemma original_unit_defect (a : R) :
    coefficientConvolutionDefect (unitCoefficientMap R a)
      (HomComplex.Cochain.ofHom (𝟙 (I R))) (HomComplex.Cochain.ofHom (𝟙 (I R))) =
        (a * a - a) • HomComplex.Cochain.ofHom (𝟙 (I R)) := by
  have h : conv (HomComplex.Cochain.ofHom (𝟙 (I R)))
      (HomComplex.Cochain.ofHom (𝟙 (I R))) = HomComplex.Cochain.ofHom (𝟙 (I R)) := by
    simpa only [Category.id_comp] using unit_convolution R (𝟙 (I R)) (𝟙 (I R))
  simp only [coefficientConvolutionDefect, coefficient_action, h]
  simp only [← HomComplex.Cochain.ofHom_smul]
  rw [unit_convolution R]
  have hc : (a • 𝟙 (I R)) ≫ (a • 𝟙 (I R)) = (a * a) • 𝟙 (I R) := by
    simpa only [unitCoefficientMap] using unitCoefficientMap_comp R a a
  rw [hc, ← HomComplex.Cochain.ofHom_sub, ← sub_smul, HomComplex.Cochain.ofHom_smul]

/-- The original coefficient defect on the native unit homology class reads `a²-a`. -/
theorem unitCoefficientDefect_class (a : R) :
    (unitHomComplexHomologyIso R).hom (unitHomComplexClass R
      (coefficientConvolutionDefect (unitCoefficientMap R a)
        (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))))
        (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)))))) = a * a - a := by
  rw [original_unit_defect, class_read]
  simp only [map_smul, eval_id, smul_eq_mul, mul_one]

/-- Nonzero scalar defect is characterized without a field or nontrivial-ring hypothesis. -/
theorem unitCoefficientDefect_nonzero_iff (a : R) :
    unitHomComplexClass R (coefficientConvolutionDefect (unitCoefficientMap R a)
      (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))))
      (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))))) ≠ 0 ↔
        a * a - a ≠ 0 := by
  constructor
  · intro h hn
    apply h
    apply (unitHomComplexHomologyIso R).toLinearEquiv.injective
    simpa only [Iso.toLinearEquiv_apply, unitCoefficientDefect_class, map_zero] using hn
  · intro h hz
    apply h
    simpa only [unitCoefficientDefect_class, map_zero] using
      congrArg (fun x : (K R).homology 0 => (unitHomComplexHomologyIso R).hom x) hz

end CochainComplex
