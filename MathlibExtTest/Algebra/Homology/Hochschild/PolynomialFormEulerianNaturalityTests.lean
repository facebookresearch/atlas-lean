/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.PolynomialDifferentialFormAlgebraNaturality
public import MathlibExt.Algebra.Homology.Hochschild.PolynomialDifferentialFormCoefficientNaturality
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricEulerianCoefficientNaturality
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Tactic.NormNum

/-!
# Nonzero polynomial forms and coefficient naturality

The degree-one signed cycle over ℚ[X] has differential-form coordinate 2. Coefficient
multiplication by 3 gives 6, and the algebra map X ↦ 2X gives coordinate 4. The Eulerian
image cases start from the directly projected raw tensor, with the same nonzero coordinate.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.PolynomialDiagonal
open ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct BigOperators

namespace PolynomialFormEulerianNaturalityTests

private abbrev k := ℚ
private abbrev σ := Fin 1
private abbrev A := MvPolynomial σ k
private abbrev Ω := KaehlerDifferential k A
private abbrev Forms := coefficientDifferentialFormComplex k A A
private abbrev HH := Symmetric.chainComplex k A A
private abbrev e := polynomialDifferentialFormHomologyIso k σ A 1
private def ω (r : k) : A ⊗[A] (⋀[A]^1 Ω) :=
  algebraMap k A r ⊗ₜ[A] exteriorPower.ιMulti A 1
    (fun _ => KaehlerDifferential.D k A (MvPolynomial.X 0))
private def rawWord (r : k) : A ⊗[k] TensorPower k 1 A :=
  algebraMap k A r ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => MvPolynomial.X 0)
private def evalZero : A →ₐ[k] k := MvPolynomial.aeval (fun _ => 0)
private def coordinate : A ⊗[A] (⋀[A]^1 Ω) →ₗ[k] k :=
  evalZero.toLinearMap.comp
    ((((KaehlerDifferential.mvPolynomialBasis k σ).coord 0).comp
      ((exteriorPower.oneEquiv A Ω).toLinearMap.comp
        (TensorProduct.lid A (⋀[A]^1 Ω)).toLinearMap)).restrictScalars k)
private def rawCoordinate : A ⊗[k] TensorPower k 1 A →ₗ[k] k :=
  coordinate.comp (coefficientFormProjection k A A 1)

private theorem coordinate_ω (r : k) : coordinate (ω r) = r := by
  change evalZero ((KaehlerDifferential.mvPolynomialBasis k σ).repr
    (exteriorPower.oneEquiv A Ω ((TensorProduct.lid A (⋀[A]^1 Ω)) (ω r))) 0) = r
  dsimp only [ω]
  rw [TensorProduct.lid_tmul, map_smul, exteriorPower.oneEquiv_ιMulti,
    map_smul, KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  simp [evalZero]

private theorem rawCoordinate_word (r : k) : rawCoordinate (rawWord r) = r := by
  change coordinate (coefficientFormProjection k A A 1
    (algebraMap k A r ⊗ₜ[k] PiTensorProduct.tprod k
      (fun _ : Fin 1 => MvPolynomial.X 0))) = r
  rw [coefficientFormProjection_tprod]
  exact coordinate_ω r

private def freeInput : A ⊗[k] (⋀[k]^1 (σ →₀ k)) :=
  (2 : A) ⊗ₜ[k] exteriorPower.ιMulti k 1 (fun _ => Finsupp.single 0 (1 : k))
private def z : HH.homology 1 :=
  HomologicalComplex.moduleCatCycleClass HH 1
    (polynomialSignedRepresentative k σ A 1 freeInput)
    (polynomialSignedRepresentative_cycle k σ A 1 freeInput)

private theorem class_form : e.hom.hom z = ULift.up (ω 2) := by
  change e.hom.hom (HomologicalComplex.moduleCatCycleClass HH 1
    (polynomialSignedRepresentative k σ A 1 freeInput)
    (polynomialSignedRepresentative_cycle k σ A 1 freeInput)) = _
  rw [← polynomialAntisymmetricExteriorClass_eq_cycle]
  apply ULift.ext
  rw [polynomialDifferentialFormHomologyIso_hom_down]
  change KaehlerDifferential.mvPolynomialCoefficientExteriorEquiv k σ A 1
    (symmetricHochschildFreeExteriorEquiv k σ A 1
      (polynomialAntisymmetricExteriorClass k σ A 1 freeInput)) = ω 2
  rw [polynomialAntisymmetricExteriorClass_coordinates]
  dsimp only [freeInput]
  simp only [KaehlerDifferential.mvPolynomialCoefficientExteriorEquiv_tmul_basis, ω, map_ofNat]

private def triple : A →ₗ[A] A := (3 : A) • LinearMap.id
private theorem triple_scalar (r : k) :
    triple (algebraMap k A r) = algebraMap k A (3 * r) := by
  change (3 : A) * algebraMap k A r = algebraMap k A (3 * r)
  rw [map_mul, map_ofNat]
private abbrev coefficientForms := coefficientDifferentialFormComplexMap k A triple
private theorem coefficient_form (r : k) :
    (coefficientForms.f 1).hom (ULift.up (ω r)) = ULift.up (ω (3 * r)) := by
  change (coefficientForms.f 1).hom
    (ULift.up (algebraMap k A r ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ => KaehlerDifferential.D k A (MvPolynomial.X 0)))) = _
  rw [polynomialFormCoefficientMap_basis, triple_scalar]
  rfl

private theorem coefficient_class_coordinate :
    coordinate ((e.hom.hom ((HomologicalComplex.homologyMap
      (symmetricOriginalCoefficientChainMap k A A triple) 1).hom z)).down) = 6 := by
  have h := congrArg (fun t : HH.homology 1 ⟶ Forms.X 1 => coordinate ((t.hom z).down))
    (polynomialDifferentialFormHomologyIso_coefficient k σ triple 1)
  change coordinate ((e.hom.hom ((HomologicalComplex.homologyMap
    (symmetricOriginalCoefficientChainMap k A A triple) 1).hom z)).down) =
      coordinate (((coefficientForms.f 1).hom (e.hom.hom z)).down) at h
  rw [class_form, coefficient_form, coordinate_ω] at h
  norm_num at h
  exact h

private def scaleX : A →ₐ[k] A := MvPolynomial.aeval (fun _ => (2 : A) * MvPolynomial.X 0)
private theorem scaleX_compatible (a m : A) :
    scaleX.toLinearMap (a • m) = scaleX a • scaleX.toLinearMap m := scaleX.map_mul a m
private abbrev algebraForms :=
  coefficientFormAlgebraComplexMap k scaleX scaleX.toLinearMap scaleX_compatible

private theorem algebra_form :
    (algebraForms.f 1).hom (ULift.up (ω 2)) = ULift.up (ω 4) := by
  let w : ⋀[A]^1 Ω := exteriorPower.ιMulti A 1
    (fun _ => KaehlerDifferential.D k A (MvPolynomial.X 0))
  have hx : scaleX (MvPolynomial.X 0) = (2 : A) * MvPolynomial.X 0 :=
    MvPolynomial.aeval_X _ _
  have hd : KaehlerDifferential.D k A (scaleX (MvPolynomial.X 0)) =
      (2 : A) • KaehlerDifferential.D k A (MvPolynomial.X 0) := by
    rw [hx, Derivation.leibniz]
    have hc : KaehlerDifferential.D k A (2 : A) = 0 :=
      Derivation.map_natCast (KaehlerDifferential.D k A) 2
    rw [hc, smul_zero, add_zero]
  have hw : exteriorPower.ιMulti A 1
      (fun _ => (2 : A) • KaehlerDifferential.D k A (MvPolynomial.X 0)) =
        (2 : A) • w := by
    dsimp only [w]
    apply (exteriorPower.oneEquiv A Ω).injective
    rw [exteriorPower.oneEquiv_ιMulti, map_smul, exteriorPower.oneEquiv_ιMulti]
  have hword : coefficientFormAlgebraLinearMap scaleX scaleX.toLinearMap
      scaleX_compatible 1 (ω 2) = scaleX (algebraMap k A (2 : k)) ⊗ₜ[A]
        exteriorPower.ιMulti A 1
          (fun _ => KaehlerDifferential.D k A (scaleX (MvPolynomial.X 0))) :=
    coefficientFormAlgebraLinearMap_differentialWord scaleX scaleX.toLinearMap
      scaleX_compatible 1 (algebraMap k A (2 : k)) (fun _ => MvPolynomial.X 0)
  rw [scaleX.commutes (2 : k), hd, hw] at hword
  have hm : (2 : A) * algebraMap k A (2 : k) = algebraMap k A (4 : k) := by
    simp only [map_ofNat]
    norm_num
  have hform : coefficientFormAlgebraLinearMap scaleX scaleX.toLinearMap
      scaleX_compatible 1 (ω 2) = ω 4 := by
    calc
      _ = algebraMap k A (2 : k) ⊗ₜ[A] ((2 : A) • w) := hword
      _ = ((2 : A) * algebraMap k A (2 : k)) ⊗ₜ[A] w := by
        simpa only [smul_eq_mul] using
          (TensorProduct.smul_tmul (R := A) (2 : A) (algebraMap k A (2 : k)) w).symm
      _ = ω 4 := by rw [hm]; rfl
  change ULift.up (coefficientFormAlgebraLinearMap scaleX scaleX.toLinearMap
    scaleX_compatible 1 (ω 2)) = ULift.up (ω 4)
  exact congrArg ULift.up hform

private theorem algebra_class_coordinate :
    coordinate ((e.hom.hom ((HomologicalComplex.homologyMap
      (originalAlgebraCoefficientChainMap k scaleX scaleX.toLinearMap scaleX_compatible)
        1).hom z)).down) = 4 := by
  have h := congrArg (fun t : HH.homology 1 ⟶ Forms.X 1 => coordinate ((t.hom z).down))
    (polynomialDifferentialFormHomologyIso_algebra k scaleX scaleX.toLinearMap
      scaleX_compatible 1)
  change coordinate ((e.hom.hom ((HomologicalComplex.homologyMap
    (originalAlgebraCoefficientChainMap k scaleX scaleX.toLinearMap scaleX_compatible)
      1).hom z)).down) = coordinate (((algebraForms.f 1).hom (e.hom.hom z)).down) at h
  rw [class_form, algebra_form, coordinate_ω] at h
  exact h

private abbrev Raw := algebraRawComplex k A A
private abbrev Positive := algebraPositiveQuotientComplex k A A
private abbrev projector := algebraFirstEulerianChainMap k A A
private abbrev Image := algebraFirstEulerianImageComplex k A A
private abbrev imageIso := algebraFirstEulerianQuotientIso k A A
private def q (r : k) : Positive.X 1 := (algebraPositiveRelations k A A 1).mkQ (rawWord r)
private theorem first_one : algebraFirstEulerianOperator k A A 1 = LinearMap.id := by
  have hsum : (∑ i : Fin 2, algebraEulerianOperator k A A 1 i.val) = LinearMap.id :=
    algebraEulerianOperator_sum k A A 1
  change algebraEulerianOperator k A A 1 0 + algebraEulerianOperator k A A 1 1 = _
  exact (Fin.sum_univ_two (fun i : Fin 2 => algebraEulerianOperator k A A 1 i.val)).symm.trans
    hsum

private theorem image_inclusion_q (r : k) :
    ((image.ι projector).f 1).hom ((imageIso.hom.f 1).hom (q r)) = rawWord r := by
  have he : (imageIso.hom : Positive ⟶ image projector) =
      algebraPositiveEulerianSection k A A ≫ factorThruImage projector :=
    algebraFirstEulerianQuotientIso_hom k A A
  have hf : (algebraPositiveEulerianSection k A A ≫ factorThruImage projector) ≫
      image.ι projector = algebraPositiveEulerianSection k A A ≫ projector := by
    calc
      _ = algebraPositiveEulerianSection k A A ≫
          (factorThruImage projector ≫ image.ι projector) := Category.assoc _ _ _
      _ = algebraPositiveEulerianSection k A A ≫ projector :=
        congrArg (fun t : Raw ⟶ Raw => algebraPositiveEulerianSection k A A ≫ t)
          (image.fac projector)
  have hc : imageIso.hom ≫ image.ι projector =
      algebraPositiveEulerianSection k A A ≫ projector :=
    (congrArg (fun t : Positive ⟶ image projector => t ≫ image.ι projector) he).trans hf
  have h := congrArg (fun t : Positive ⟶ Raw => (t.f 1).hom (q r)) hc
  change ((image.ι projector).f 1).hom ((imageIso.hom.f 1).hom (q r)) =
    algebraFirstEulerianOperator k A A 1 (algebraPositiveEulerianSectionLevel k A A 1
      ((algebraPositiveRelations k A A 1).mkQ (rawWord r))) at h
  simpa only [algebraPositiveEulerianSectionLevel_mkQ, first_one, LinearMap.id_apply] using h

private theorem q_coefficient (r : k) :
    ((algebraPositiveCoefficientMap k A triple).f 1).hom (q r) = q (3 * r) := by
  change ((algebraPositiveCoefficientMap k A triple).f 1).hom
    ((algebraPositiveRelations k A A 1).mkQ (rawWord r)) = _
  rw [algebraPositiveCoefficientMap_f_mkQ]
  dsimp only [rawWord]
  rw [algebraCoefficientLevelMap_tmul, triple_scalar]
  rfl

private theorem image_coefficient_coordinate :
    rawCoordinate (((image.ι projector).f 1).hom
      (((algebraFirstEulerianImageCoefficientMap k A triple).f 1).hom
        ((imageIso.hom.f 1).hom (q 2)))) = 6 := by
  have h := congrArg (fun t : Positive ⟶ Image => (t.f 1).hom (q 2))
    (algebraFirstEulerianQuotientIso_coefficient k A triple)
  change (imageIso.hom.f 1).hom (((algebraPositiveCoefficientMap k A triple).f 1).hom
    (q 2)) = ((algebraFirstEulerianImageCoefficientMap k A triple).f 1).hom
      ((imageIso.hom.f 1).hom (q 2)) at h
  rw [q_coefficient] at h
  have hr := congrArg (fun x : Image.X 1 => rawCoordinate (((image.ι projector).f 1).hom x)) h
  rw [image_inclusion_q, rawCoordinate_word] at hr
  norm_num at hr
  exact hr.symm

-- A signed cycle constructed independently of the tested homology comparison is nonzero.
example : coordinate ((e.hom.hom z).down) = (2 : k) := by
  rw [class_form, coordinate_ω]

example : z ≠ 0 := by
  let down : Forms.X 1 →ₗ[k] (A ⊗[A] (⋀[A]^1 Ω)) :=
    (ULift.moduleEquiv (R := k) : ULift.{0} (A ⊗[A] (⋀[A]^1 Ω)) ≃ₗ[k]
      (A ⊗[A] (⋀[A]^1 Ω))).toLinearMap
  let d : HH.homology 1 →ₗ[k] k := coordinate.comp (down.comp e.hom.hom)
  have hv : d z = 2 := by
    change coordinate ((e.hom.hom z).down) = 2
    rw [class_form, coordinate_ω]
  intro hz
  have h : d z = d 0 := congrArg d hz
  have hc : (2 : k) = 0 := hv.symm.trans (h.trans d.map_zero)
  norm_num at hc

-- Both coefficient routes compute 6 on the same degree-one class.
example : coordinate ((e.hom.hom ((HomologicalComplex.homologyMap
    (symmetricOriginalCoefficientChainMap k A A triple) 1).hom z)).down) = (6 : k) ∧
    coordinate (((coefficientForms.f 1).hom (e.hom.hom z)).down) = (6 : k) := by
  constructor
  · exact coefficient_class_coordinate
  · rw [class_form, coefficient_form, coordinate_ω]
    norm_num

-- The nonidentity algebra map doubles dX and moves the class coordinate from 2 to 4.
example : coordinate ((e.hom.hom ((HomologicalComplex.homologyMap
    (originalAlgebraCoefficientChainMap k scaleX scaleX.toLinearMap scaleX_compatible)
      1).hom z)).down) = (4 : k) ∧
    coordinate (((algebraForms.f 1).hom (e.hom.hom z)).down) = (4 : k) := by
  constructor
  · exact algebra_class_coordinate
  · rw [class_form, algebra_form, coordinate_ω]

-- Completeness of the two degree-one Eulerian weights preserves the raw coordinate 2.
example : rawCoordinate ((∑ i : Fin 2,
    (algebraEulerianChainMap k A A i.val).f 1).hom (rawWord 2)) = (2 : k) := by
  rw [algebraEulerianChainMap_sum]
  exact rawCoordinate_word 2

example : rawCoordinate (((image.ι projector).f 1).hom
    ((imageIso.hom.f 1).hom (q 2))) = (2 : k) := by
  rw [image_inclusion_q, rawCoordinate_word]

example : (imageIso.hom.f 1).hom (q 2) ≠ 0 := by
  let d : (image projector).X 1 →+ k := rawCoordinate.toAddMonoidHom.comp
    (((image.ι projector).f 1).hom.toAddMonoidHom)
  have hv : d ((imageIso.hom.f 1).hom (q 2)) = 2 := by
    change rawCoordinate (((image.ι projector).f 1).hom ((imageIso.hom.f 1).hom (q 2))) = 2
    rw [image_inclusion_q, rawCoordinate_word]
  intro hz
  have h : d ((imageIso.hom.f 1).hom (q 2)) = d 0 := congrArg d hz
  have hc : (2 : k) = 0 := hv.symm.trans (h.trans d.map_zero)
  norm_num at hc

example : rawCoordinate (((image.ι projector).f 1).hom ((imageIso.hom.f 1).hom
    (((algebraPositiveCoefficientMap k A triple).f 1).hom (q 2)))) = (6 : k) ∧
    rawCoordinate (((image.ι projector).f 1).hom
      (((algebraFirstEulerianImageCoefficientMap k A triple).f 1).hom
        ((imageIso.hom.f 1).hom (q 2)))) = (6 : k) := by
  constructor
  · rw [q_coefficient, image_inclusion_q, rawCoordinate_word]
    norm_num
  · exact image_coefficient_coordinate

end PolynomialFormEulerianNaturalityTests
