/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageGerms
public import MathlibExt.AlgebraicGeometry.Sites.FieldFiniteEtaleBasis
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.FinitePresentation
public meta import Mathlib.Tactic.NormNum

/-!
# Integer germs across the real-to-complex inverse image

For `Spec ℂ → Spec ℝ`, use the geometric point `id : Spec ℂ → Spec ℂ` and coefficients
`ULift.{1} ℤ`. The finite étale object `Spec ℂ` over `Spec ℝ` has distinct identity and
conjugation coordinates. A skyscraper section has values `3` and `−3` at those coordinates.

The source germs are formed before the stalk comparison and evaluated by the native skyscraper
adjunction. The inverse-image unit constructs the target germs independently. The original-germ
formula compares these actual representatives, and the inverse right-adjoint comparison
reindexes a separately constructed section at the inverse base-change coordinate.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleInverseImageGermIntegerTests

private instance : IsSepClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
private instance realComplexEtale : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation :=
    (Algebra.FinitePresentation.of_finiteType (R := ℝ) (A := ℂ)).mp inferInstance
private abbrev X := Spec (.of ℂ)
private abbrev Y := Spec (.of ℝ)
private abbrev f : X ⟶ Y := Spec.algebraMap ℝ ℂ
private abbrev x : Spec (.of ℂ) ⟶ X := 𝟙 X
private abbrev coefficients : AddCommGrpCat.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
private def unitCoefficient : coefficients := ULift.up 1
private abbrev Φ := smallEtaleGeometricPointCommon.{0, 1} x
private abbrev I := smallEtaleGeometricPointCommon.{0, 1} (x ≫ f)
private abbrev finiteComplex := CommAlgCat.FiniteEtale.of ℝ ℂ
private abbrev U : Y.Etale := (fieldFiniteEtaleToEtale ℝ).obj (op finiteComplex)
private abbrev V : X.Etale := (smallEtaleBaseChange f).obj U
private abbrev Q := I.skyscraperSheafFunctor.obj coefficients
private abbrev pullbackQ := (smallEtaleInverseImage.{0, 1} f).obj Q
private abbrev β := smallEtaleBaseChangeCommonPointFiberIso.{0, 1} f x
private abbrev τ := smallEtaleInverseImageCommonGeometricStalkIso.{0, 1} f x
private abbrev ρ := smallEtaleInverseImageCommonGeometricStalkRightIso.{0, 1} f x

private def coordinates : I.fiber.obj U ≃ (ℂ →ₐ[ℝ] ℂ) := by
  change ULift.{1} ((Scheme.pointSmallEtale (x ≫ f)).fiber.obj U) ≃ _
  rw [show x ≫ f = Spec.algebraMap ℝ ℂ from Category.id_comp f]
  exact Equiv.ulift.trans (fieldFiniteEtaleFiberEquiv ℝ ℂ (op finiteComplex))
private def identityCoordinate : I.fiber.obj U := coordinates.symm (AlgHom.id ℝ ℂ)
private def conjugateCoordinate : I.fiber.obj U := coordinates.symm Complex.conjAe.toAlgHom
private lemma coordinates_distinct : conjugateCoordinate ≠ identityCoordinate := by
  intro h
  change coordinates.symm Complex.conjAe.toAlgHom = coordinates.symm (AlgHom.id ℝ ℂ) at h
  have hh := coordinates.symm.injective h
  have hi := congrArg (fun g : ℂ →ₐ[ℝ] ℂ => g Complex.I) hh
  have him := congrArg Complex.im hi
  norm_num at him

private def scalar (n : ℤ) : coefficients ⟶ coefficients :=
  AddCommGrpCat.ofHom (n • AddMonoidHom.id (ULift.{1} ℤ))
private lemma scalar_value (n : ℤ) :
    (scalar n).hom unitCoefficient = (ULift.up n : coefficients) := by
  change n • (ULift.up (1 : ℤ) : ULift.{1} ℤ) = ULift.up n
  apply ULift.ext
  change n • (1 : ℤ) = n
  rw [zsmul_eq_mul, mul_one]
private def color (z : I.fiber.obj U) : ℤ := by
  classical
  exact if z = identityCoordinate then 3 else -3
private def sectionMap : coefficients ⟶ Q.obj.obj (op U) := by
  classical
  change coefficients ⟶ ∏ᶜ (fun _ : I.fiber.obj U => coefficients)
  exact Pi.lift (fun z => scalar (color z))
private lemma section_projection (z : I.fiber.obj U) :
    sectionMap ≫ Pi.π (fun _ : I.fiber.obj U => coefficients) z = scalar (color z) := by
  classical
  change Pi.lift (fun w : I.fiber.obj U => scalar (color w)) ≫
    Pi.π (fun _ : I.fiber.obj U => coefficients) z = _
  exact Pi.lift_comp_π (f := fun _ : I.fiber.obj U => coefficients)
    (fun w => scalar (color w)) z

private def sourceDetector : I.sheafFiber.obj Q ⟶ coefficients :=
  I.skyscraperPresheafHomEquiv.symm (𝟙 Q.obj)
private def sourceGermMap (z : I.fiber.obj U) : coefficients ⟶ I.sheafFiber.obj Q :=
  sectionMap ≫ I.toPresheafFiber U z Q.obj
private lemma source_germ_coordinate (z : I.fiber.obj U) :
    sourceGermMap z ≫ sourceDetector = scalar (color z) := by
  have h := I.toPresheafFiber_skyscraperPresheafHomEquiv_symm (𝟙 Q.obj) U z
  simp only [NatTrans.id_app, Category.id_comp] at h
  change (sectionMap ≫ I.toPresheafFiber U z Q.obj) ≫
    I.skyscraperPresheafHomEquiv.symm (𝟙 Q.obj) = _
  rw [Category.assoc, h]
  exact section_projection z
private lemma source_value (z : I.fiber.obj U) :
    sourceDetector.hom ((sourceGermMap z).hom unitCoefficient) =
      (ULift.up (color z) : coefficients) := by
  have h := congrArg (fun g : coefficients ⟶ coefficients => g.hom unitCoefficient)
    (source_germ_coordinate z)
  change sourceDetector.hom ((sourceGermMap z).hom unitCoefficient) =
    (scalar (color z)).hom unitCoefficient at h
  exact h.trans (scalar_value (color z))

private def targetGermMap (z : I.fiber.obj U) : coefficients ⟶ Φ.sheafFiber.obj pullbackQ :=
  sectionMap ≫ ((smallEtaleInverseImageAdjunction.{0, 1} f).unit.app Q).hom.app (op U) ≫
    Φ.toPresheafFiber V (β.inv.app U z) pullbackQ.obj
private lemma inverse_germ (z : I.fiber.obj U) :
    sourceGermMap z ≫ τ.inv.app Q = targetGermMap z := by
  change (sectionMap ≫ I.toPresheafFiber U z Q.obj) ≫ τ.inv.app Q = _
  rw [Category.assoc,
    smallEtaleInverseImageCommonGeometricStalkIso_inv_original_germ.{0, 1} f x Q U z]
  rfl
private lemma forward_germ (z : I.fiber.obj U) :
    targetGermMap z ≫ τ.hom.app Q = sourceGermMap z := by
  calc
    targetGermMap z ≫ τ.hom.app Q =
        (sourceGermMap z ≫ τ.inv.app Q) ≫ τ.hom.app Q :=
      congrArg (fun g : coefficients ⟶ Φ.sheafFiber.obj pullbackQ => g ≫ τ.hom.app Q)
        (inverse_germ z).symm
    _ = sourceGermMap z := by
      rw [Category.assoc, τ.inv_hom_id_app, Category.comp_id]
private lemma target_value (z : I.fiber.obj U) :
    sourceDetector.hom ((τ.hom.app Q).hom ((targetGermMap z).hom unitCoefficient)) =
      (ULift.up (color z) : coefficients) := by
  have h := congrArg (fun g : coefficients ⟶ I.sheafFiber.obj Q => g.hom unitCoefficient)
    (forward_germ z)
  change (τ.hom.app Q).hom ((targetGermMap z).hom unitCoefficient) =
    (sourceGermMap z).hom unitCoefficient at h
  exact (congrArg sourceDetector.hom h).trans (source_value z)

private def rightSectionMap : coefficients ⟶
    ((smallEtaleDirectImage.{0, 1} f).obj (Φ.skyscraperSheafFunctor.obj coefficients)).obj.obj
      (op U) := by
  classical
  change coefficients ⟶ ∏ᶜ (fun _ : Φ.fiber.obj V => coefficients)
  exact Pi.lift (fun z => scalar (color (β.hom.app U z)))
private lemma right_inverse_coordinate (z : I.fiber.obj U) :
    rightSectionMap ≫ ((ρ.inv.app coefficients).hom.app (op U)) ≫
      Pi.π (fun _ : I.fiber.obj U => coefficients) z = scalar (color z) := by
  classical
  rw [Category.assoc,
    smallEtaleInverseImageCommonGeometricStalkRightIso_inv_app_π.{0, 1} f x coefficients U z]
  have hz : β.hom.app U (β.inv.app U z) = z := by
    simpa only [types_comp_apply, types_id_apply] using types_congr_hom (β.inv_hom_id_app U) z
  change (Pi.lift (fun z => scalar (color (β.hom.app U z)))) ≫ Pi.π _ (β.inv.app U z) = _
  rw [Pi.lift_comp_π (f := fun _ : Φ.fiber.obj V => coefficients)
    (fun w => scalar (color (β.hom.app U w))) (β.inv.app U z), hz]

/-- Identity and conjugation are distinct geometric coordinates in this actual étale object. -/
example : conjugateCoordinate ≠ identityCoordinate := coordinates_distinct

/-- The source section gives a nonzero germ of value three before any inverse-image comparison. -/
example : sourceDetector.hom ((sourceGermMap identityCoordinate).hom unitCoefficient) =
    (ULift.up 3 : coefficients) ∧ (sourceGermMap identityCoordinate).hom unitCoefficient ≠ 0 := by
  have hv := source_value identityCoordinate
  simp only [color, if_pos rfl] at hv
  refine ⟨hv, ?_⟩
  intro h
  rw [h, map_zero] at hv
  have hh := congrArg ULift.down hv
  exact (by decide : (0 : ℤ) ≠ 3) hh

/-- The same nonconstant section distinguishes the conjugate germ by minus three. -/
example : sourceDetector.hom ((sourceGermMap conjugateCoordinate).hom unitCoefficient) =
    (ULift.up (-3) : coefficients) := by
  simpa only [color, if_neg coordinates_distinct] using source_value conjugateCoordinate

/-- The skyscraper unit followed by its actual fiber projection is the source germ map. -/
example : sectionMap ≫ (I.skyscraperSheafAdjunction.unit.app Q).hom.app (op U) ≫
    Pi.π (fun _ : I.fiber.obj U => I.sheafFiber.obj Q) identityCoordinate =
      sourceGermMap identityCoordinate := by
  rw [Category.assoc, I.skyscraperSheafAdjunction_unit_app_π]
  rfl

/-- The inverse stalk comparison uses the independently constructed unit/base-change germ. -/
example : sourceGermMap identityCoordinate ≫ τ.inv.app Q = targetGermMap identityCoordinate :=
  inverse_germ identityCoordinate

/-- The target germ is nonzero and its actual forward comparison has integer coordinate three. -/
example : sourceDetector.hom ((τ.hom.app Q).hom
      ((targetGermMap identityCoordinate).hom unitCoefficient)) = (ULift.up 3 : coefficients) ∧
    (targetGermMap identityCoordinate).hom unitCoefficient ≠ 0 := by
  have hv := target_value identityCoordinate
  simp only [color, if_pos rfl] at hv
  refine ⟨hv, ?_⟩
  intro h
  rw [h, map_zero, map_zero] at hv
  have hh := congrArg ULift.down hv
  exact (by decide : (0 : ℤ) ≠ 3) hh

/-- The inverse right-adjoint section comparison reads the independent identity coordinate. -/
example : rightSectionMap ≫ ((ρ.inv.app coefficients).hom.app (op U)) ≫
    Pi.π (fun _ : I.fiber.obj U => coefficients) identityCoordinate = scalar 3 := by
  simpa only [color, if_pos rfl] using right_inverse_coordinate identityCoordinate

/-- The inverse section comparison also retains the distinct conjugation coordinate. -/
example : rightSectionMap ≫ ((ρ.inv.app coefficients).hom.app (op U)) ≫
    Pi.π (fun _ : I.fiber.obj U => coefficients) conjugateCoordinate = scalar (-3) := by
  simpa only [color, if_neg coordinates_distinct] using right_inverse_coordinate conjugateCoordinate

end SmallEtaleInverseImageGermIntegerTests

end
