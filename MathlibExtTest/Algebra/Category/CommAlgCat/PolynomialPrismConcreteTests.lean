/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialCotangentPrism
public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialZeroGeneratedPrism
public import MathlibExt.Algebra.Category.CommAlgCat.CanonicalPolynomialSplitting
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentHigherForms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Two polynomial sections and their relative prism

Over ZMod6, the identity presentation of k[X,Y] and the involution X ↦ -X give distinct
sections of the same polynomial counit. An independent variable detector reads their
X-images as 0 and 1. The constructed edge therefore has a nonzero alternating boundary,
using its actual zero and one face laws. Independent Kähler coordinates detect the
corresponding differential wedges as 0 and 1, with coefficient 2 nonzero and killed by 3
in a lifted coefficient module. The zero-generated inclusion retains its actual summand.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology CommAlgCat
open scoped Simplicial TensorProduct

namespace PolynomialPrismConcreteTests

private abbrev k := ZMod 6
private abbrev A : CommAlgCat.{0} k := (CommAlgCat.free.{0, 0} k).obj (Fin 2)
private abbrev x : A := MvPolynomial.X (0 : Fin 2)
private abbrev y : A := MvPolynomial.X (1 : Fin 2)
private def negX : A →ₐ[k] A :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then -MvPolynomial.X i else MvPolynomial.X i)

private theorem negX_x : negX x = -x := by simp [negX, x]
private theorem negX_y : negX y = y := by simp [negX, y]
private theorem negX_twice : negX.comp negX = AlgHom.id k A := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 0 <;> simp [negX, hi]

private abbrev identityPresentation : A ≅ (CommAlgCat.free.{0, 0} k).obj (Fin 2) := Iso.refl A
private abbrev negativePresentation : A ≅ (CommAlgCat.free.{0, 0} k).obj (Fin 2) :=
  CommAlgCat.isoMk (AlgEquiv.ofAlgHom negX negX negX_twice negX_twice)
private def evaluation : A →ₐ[k] k :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 1 else 0)

private theorem x_ne_neg_x : x ≠ -x := by
  intro h
  have h' := congrArg evaluation h
  have h'' : (1 : k) = -1 := by simpa [evaluation, x] using h'
  norm_num at h''
private theorem y_ne_neg_x : y ≠ -x := by
  intro h
  have h' := congrArg evaluation h
  have h'' : (0 : k) = -1 := by simpa [evaluation, x, y] using h'
  norm_num at h''

private abbrev P := polynomialResolution.{0, 0} k A
private abbrev Q : Over ((SimplicialObject.const (CommAlgCat.{0} k)).obj A) := Over.mk P.hom
private abbrev source := PolynomialConstantSourcePrism.source k A A (𝟙 A)
private abbrev section₀ :=
  polynomialResolutionSectionOfPresentation k (Fin 2) A identityPresentation
private abbrev section₁ :=
  polynomialResolutionSectionOfPresentation k (Fin 2) A negativePresentation
private def f : source ⟶ Q := Over.homMk section₀
  ((polynomialResolutionSectionOfPresentation_augmentation k (Fin 2) A identityPresentation).trans
    ((SimplicialObject.const (CommAlgCat.{0} k)).map_id A).symm)
private def g : source ⟶ Q := Over.homMk section₁
  ((polynomialResolutionSectionOfPresentation_augmentation k (Fin 2) A negativePresentation).trans
    ((SimplicialObject.const (CommAlgCat.{0} k)).map_id A).symm)
private abbrev Q₀ := Q.left.obj (op ⦋0⦌)
private abbrev Q₁ := Q.left.obj (op ⦋1⦌)
private abbrev ε₀ := Q.hom.app (op ⦋0⦌)
private abbrev ε₁ := Q.hom.app (op ⦋1⦌)
private abbrev point (a : A) : Q₀ := MvPolynomial.X a

private theorem section_at_zero (e : A ≅ (CommAlgCat.free.{0, 0} k).obj (Fin 2)) :
    (polynomialResolutionSectionOfPresentation k (Fin 2) A e).app (op ⦋0⦌) =
      polynomialCounitSectionOfIso k A (Fin 2) e.symm := by
  rw [polynomialResolutionSectionOfPresentation,
    SimplicialObject.Augmented.RightExtraDegeneracy.section_app_zero]
  rfl

private theorem f_variable (i : Fin 2) :
    (f.left.app (op ⦋0⦌)).hom (MvPolynomial.X i) = point (MvPolynomial.X i) := by
  change (section₀.app (op ⦋0⦌)).hom (MvPolynomial.X i) = _
  rw [section_at_zero]
  simp only [polynomialCounitSectionOfIso, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  change MvPolynomial.rename (R := k) (fun j : Fin 2 => MvPolynomial.X j)
    (MvPolynomial.X i) = MvPolynomial.X (MvPolynomial.X i)
  exact MvPolynomial.rename_X _ _

private theorem g_x : (g.left.app (op ⦋0⦌)).hom x = -point (-x) := by
  change (section₁.app (op ⦋0⦌)).hom x = _
  rw [section_at_zero]
  change MvPolynomial.rename (R := k) negX
    (MvPolynomial.rename (R := k) (fun j : Fin 2 => MvPolynomial.X j) (negX x)) =
      -MvPolynomial.X (-x)
  rw [negX_x, map_neg, MvPolynomial.rename_X, map_neg, MvPolynomial.rename_X, negX_x]

private theorem g_y : (g.left.app (op ⦋0⦌)).hom y = point y := by
  change (section₁.app (op ⦋0⦌)).hom y = _
  rw [section_at_zero]
  change MvPolynomial.rename (R := k) negX
    (MvPolynomial.rename (R := k) (fun j : Fin 2 => MvPolynomial.X j) (negX y)) =
      MvPolynomial.X y
  rw [negX_y, MvPolynomial.rename_X, MvPolynomial.rename_X, negX_y]

private abbrev forgetModule : CommAlgCat.{0} k ⥤ ModuleCat.{0} k :=
  forget₂ (CommAlgCat.{0} k) (AlgCat.{0} k) ⋙ forget₂ (AlgCat.{0} k) (ModuleCat.{0} k)
private abbrev additiveQ := additiveAugmentedResolution k A Q
private def moduleExtra : SimplicialObject.Augmented.RightExtraDegeneracy additiveQ :=
  (polynomialResolutionRightExtraOfPresentation k (Fin 2) A identityPresentation).map forgetModule
private theorem additive_condition : additiveResolutionCondition k A Q := by
  let _ : QuasiIso (AlternatingFaceMapComplex.ε.app additiveQ) := moduleExtra.quasiIso_augmentation
  let _ : QuasiIso (inclusionOfMooreComplexMap additiveQ.left) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := additiveQ.left)).quasiIso_hom
  change QuasiIso
    (inclusionOfMooreComplexMap additiveQ.left ≫ AlternatingFaceMapComplex.ε.app additiveQ)
  infer_instance

private def detector : Q₀ →ₐ[k] k :=
  MvPolynomial.aeval (fun a : A => if a = -x then -1 else 0)
private theorem detector_f : detector ((f.left.app (op ⦋0⦌)).hom x) = 0 := by
  rw [f_variable]
  simp [detector, point, x_ne_neg_x]
private theorem detector_g : detector ((g.left.app (op ⦋0⦌)).hom x) = 1 := by
  rw [g_x, map_neg]
  simp [detector, point]

private abbrev edge : A ⟶ Q₁ :=
  PolynomialConstantSourcePrism.edge (Fin 2) identityPresentation f g additive_condition
private theorem edge_boundary_value :
    detector ((Q.left.δ (0 : Fin 2)).hom (edge.hom x) -
      (Q.left.δ (1 : Fin 2)).hom (edge.hom x)) = 1 := by
  have h₀ := congrArg (fun h : A ⟶ Q₀ => h.hom x)
    (PolynomialConstantSourcePrism.edge_zero_face
      (Fin 2) identityPresentation f g additive_condition)
  change (Q.left.δ (0 : Fin 2)).hom (edge.hom x) = (g.left.app (op ⦋0⦌)).hom x at h₀
  have h₁ := congrArg (fun h : A ⟶ Q₀ => h.hom x)
    (PolynomialConstantSourcePrism.edge_one_face
      (Fin 2) identityPresentation f g additive_condition)
  change (Q.left.δ (1 : Fin 2)).hom (edge.hom x) = (f.left.app (op ⦋0⦌)).hom x at h₁
  rw [map_sub, h₀, h₁, detector_g, detector_f, sub_zero]

example : negX x = -x ∧ negX y = y := ⟨negX_x, negX_y⟩
example : f.left ≫ Q.hom = (SimplicialObject.const (CommAlgCat.{0} k)).map (𝟙 A) := f.w
example : g.left ≫ Q.hom = (SimplicialObject.const (CommAlgCat.{0} k)).map (𝟙 A) := g.w
example : detector ((f.left.app (op ⦋0⦌)).hom x) = 0 ∧
    detector ((g.left.app (op ⦋0⦌)).hom x) = 1 := ⟨detector_f, detector_g⟩
example : detector ((Q.left.δ (0 : Fin 2)).hom (edge.hom x) -
    (Q.left.δ (1 : Fin 2)).hom (edge.hom x)) = 1 := edge_boundary_value
example : (Q.left.δ (0 : Fin 2)).hom (edge.hom x) -
    (Q.left.δ (1 : Fin 2)).hom (edge.hom x) ≠ 0 := by
  intro h
  have h' := congrArg detector h
  rw [edge_boundary_value, map_zero] at h'
  exact one_ne_zero h'
example : ε₁.hom (edge.hom x) = x := by
  exact congrArg (fun h : A ⟶ A => h.hom x)
    (PolynomialConstantSourcePrism.edge_augmentation
      (Fin 2) identityPresentation f g additive_condition)

private abbrev additiveComplex := (alternatingFaceMapComplex (ModuleCat.{0} k)).obj additiveQ.left
private theorem additive_d (z : Q₁) :
    (additiveComplex.d 1 0).hom z =
      (Q.left.δ (0 : Fin 2)).hom z - (Q.left.δ (1 : Fin 2)).hom z := by
  have h : additiveComplex.d 1 0 = additiveQ.left.δ (0 : Fin 2) -
      additiveQ.left.δ (1 : Fin 2) := by
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      sub_eq_add_neg]
  exact ModuleCat.congr_hom h z
example : detector ((additiveComplex.d 1 0).hom (edge.hom x)) = 1 := by
  rw [additive_d]
  exact edge_boundary_value

private abbrev sourcePoint := (Over.lift source.left source.hom).obj (op ⦋0⦌)
private abbrev targetPoint := (Over.lift Q.left Q.hom).obj (op ⦋0⦌)
private instance : Algebra Q₀ A := cotangentAlgebra k A targetPoint
private instance : IsScalarTower k Q₀ A := cotangentScalarTower k A targetPoint
private abbrev nativeBasis := (KaehlerDifferential.mvPolynomialBasis k A).baseChange A
private theorem basis_tensor (a : A) :
    nativeBasis a = cotangentTensor k A targetPoint 1 (point a) := by
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  rfl

private abbrev differentialMap (z : source ⟶ Q) :=
  ((cotangentSimplicialMap k A z).app (op ⦋0⦌)).hom
private def differential (i : Fin 2) : cotangent k A sourcePoint :=
  cotangentTensor k A sourcePoint 1 (MvPolynomial.X i)
private theorem differentialMap_tensor (z : source ⟶ Q) (i : Fin 2) :
    differentialMap z (differential i) =
      cotangentTensor k A targetPoint 1 ((z.left.app (op ⦋0⦌)).hom (MvPolynomial.X i)) :=
  cotangentMap_tensor k A ((Over.liftDiagramMap A z).app (op ⦋0⦌)) 1 (MvPolynomial.X i)

-- These coordinates are the native partial derivations at the two independent variable labels.
private def coordinates : cotangent k A targetPoint →ₗ[A] (Fin 2 → A) :=
  LinearMap.pi (fun i : Fin 2 => if i = 0 then -(nativeBasis.coord (-x)) else nativeBasis.coord y)
private abbrev coefficientA : ModuleCat.{0} A := ModuleCat.of A A
private def partialDerivation (i : Fin 2) : CotangentDerivations k A targetPoint coefficientA :=
  cotangentHomEquivDerivation k A targetPoint coefficientA ((LinearMap.proj i).comp coordinates)
private def derivationValue (i : Fin 2) (p : Q₀) : A :=
  cotangentDerivationValue k A targetPoint coefficientA (partialDerivation i) p
private theorem derivationValue_tensor (i : Fin 2) (p : Q₀) :
    derivationValue i p = coordinates (cotangentTensor k A targetPoint 1 p) i := rfl
private def determinant : (cotangent k A targetPoint) [⋀^Fin 2]→ₗ[A] A :=
  (Matrix.detRowAlternating : (Fin 2 → A) [⋀^Fin 2]→ₗ[A] A).compLinearMap coordinates
private def exteriorDetector : (⋀[A]^2 (cotangent k A targetPoint)) →ₗ[A] A :=
  exteriorPower.alternatingMapLinearEquiv determinant
private def wedge (z : source ⟶ Q) : ⋀[A]^2 (cotangent k A targetPoint) :=
  exteriorPower.ιMulti A 2 (fun i => differentialMap z (differential i))

private theorem differential_g_x : differentialMap g (differential 0) = -nativeBasis (-x) := by
  rw [differentialMap_tensor, g_x]
  change (1 : A) ⊗ₜ[Q₀] KaehlerDifferential.D k Q₀ (-point (-x)) = -nativeBasis (-x)
  rw [map_neg, TensorProduct.tmul_neg, basis_tensor]
private theorem differential_g_y : differentialMap g (differential 1) = nativeBasis y := by
  rw [differentialMap_tensor, g_y, basis_tensor]

private theorem wedge_f_value : exteriorDetector (wedge f) = 0 := by
  have h₀ : coordinates (differentialMap f (differential 0)) 0 = 0 := by
    simp [coordinates, differentialMap_tensor, f_variable, ← basis_tensor,
      Module.Basis.coord_apply, Module.Basis.repr_self, x_ne_neg_x, Ne.symm x_ne_neg_x]
  have h₁ : coordinates (differentialMap f (differential 1)) 0 = 0 := by
    simp [coordinates, differentialMap_tensor, f_variable, ← basis_tensor,
      Module.Basis.coord_apply, Module.Basis.repr_self, y_ne_neg_x, Ne.symm y_ne_neg_x]
  rw [wedge, exteriorDetector, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (fun i j : Fin 2 => coordinates (differentialMap f (differential i)) j) = 0
  rw [Matrix.det_fin_two, h₀, h₁]
  simp

private theorem wedge_g_value : exteriorDetector (wedge g) = 1 := by
  rw [wedge, exteriorDetector, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (fun i j : Fin 2 => coordinates (differentialMap g (differential i)) j) = 1
  rw [Matrix.det_fin_two, differential_g_x, differential_g_y]
  simp [coordinates, Module.Basis.coord_apply, Module.Basis.repr_self,
    y_ne_neg_x, Ne.symm y_ne_neg_x]

private instance : Module A (ULift.{1} k) := Module.compHom _ evaluation.toRingHom
private abbrev M : ModuleCat.{1} A := ModuleCat.of A (ULift.{1} k)
private def two : M := ULift.up 2
private def contract : M ⊗[A] (⋀[A]^2 (cotangent k A targetPoint)) →ₗ[A] M :=
  (TensorProduct.rid A M).toLinearMap.comp (TensorProduct.map LinearMap.id exteriorDetector)
private theorem contract_g : contract (two ⊗ₜ[A] wedge g) = ULift.up 2 := by
  rw [contract, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.rid_tmul,
    wedge_g_value, one_smul]
  rfl

example : exteriorDetector (wedge f) = 0 := wedge_f_value
example : exteriorDetector (wedge g) = 1 := wedge_g_value
example : derivationValue 0 (point (-x)) = -1 ∧ derivationValue 1 (point y) = 1 := by
  constructor <;> simp [derivationValue_tensor, coordinates, ← basis_tensor,
    Module.Basis.coord_apply, Module.Basis.repr_self]
example : (contract (two ⊗ₜ[A] wedge g)).down = 2 := by rw [contract_g]
example : contract (two ⊗ₜ[A] wedge g) ≠ 0 := by
  rw [contract_g]
  intro h
  have h' : (2 : k) = 0 := congrArg ULift.down h
  norm_num at h'
example : contract ((3 : A) • (two ⊗ₜ[A] wedge g)) = 0 := by
  rw [map_smul, contract_g]
  apply ULift.ext
  change evaluation (3 : A) * (2 : k) = 0
  rw [map_ofNat]
  norm_num

private abbrev sourceDiagram := cotangentSimplicial k A source
private abbrev normalization := normalizedMooreComplex (ModuleCat.{0} A)
private abbrev sourceNormalized := normalization.obj sourceDiagram
private abbrev tensorM := (ModuleCat.tensorBifunctorAt.{0, 1, 0} A).obj M
private abbrev tensorComplex := tensorM.mapHomologicalComplex (ComplexShape.down ℕ)
private abbrev coefficientSource := tensorComplex.obj sourceNormalized
private abbrev coefficientMap (z : source ⟶ Q) :=
  tensorComplex.map (normalization.map (cotangentSimplicialMap k A z))
private def coefficientPoint : coefficientSource.X 0 :=
  two ⊗ₜ[A] (DoldKan.PInftyToNormalizedMooreComplex sourceDiagram).f 0 (differential 0)
private def coefficientClass : coefficientSource.homology 0 :=
  (coefficientSource.sc 0).homologyπ ((coefficientSource.sc 0).cyclesMk coefficientPoint (by
    change (coefficientSource.d 0 ((ComplexShape.down ℕ).next 0)).hom coefficientPoint = 0
    rw [ChainComplex.next_nat_zero, coefficientSource.shape 0 0 (by decide)]
    rfl))
private abbrev coefficientHomotopy := PolynomialConstantSourcePrism.coefficientHomotopy
  (Fin 2) identityPresentation f g additive_condition M
example : (HomologicalComplex.homologyMap (coefficientMap f) 0).hom coefficientClass =
    (HomologicalComplex.homologyMap (coefficientMap g) 0).hom coefficientClass :=
  ModuleCat.congr_hom (coefficientHomotopy.homologyMap_eq 0) coefficientClass

private theorem point_augmentation (a : A) : ε₀.hom (point a) = a :=
  polynomialResolution_augmentation_zero_generator k A a
private abbrev rightExtra :=
  polynomialResolutionRightExtraOfPresentation k (Fin 2) A identityPresentation
private abbrev slicePrism := (rightExtra.overPoint (𝟙 A)).prism
example : ε₁.hom ((slicePrism.h (0 : Fin 1)).left.hom (point x)) = x := by
  have h := congrArg (fun a : Q₀ ⟶ A => a.hom (point x))
    (SimplicialObject.Augmented.RightExtraDegeneracy.overPoint_prism_augmentation
      rightExtra (𝟙 A) (0 : Fin 1))
  exact h.trans (point_augmentation x)

private abbrev splitting := canonicalPolynomialSplitting k A
private def variable₀ : CanonicalPolynomialGeneratorPoints.Variables k A 0 :=
  ⟨x, by rw [SSet.nonDegenerate_zero]; exact Set.mem_univ _⟩
private abbrev zeroInclusion := PolynomialZeroGeneratedPrism.inclusion splitting
private theorem included_variable :
    (zeroInclusion.left.app (op ⦋0⦌)).hom (MvPolynomial.X variable₀) = point x := by
  rw [PolynomialZeroGeneratedPrism.inclusion_zero]
  exact canonicalPolynomialSplitting_ι_X k A 0 variable₀
example : (zeroInclusion.left.app (op ⦋0⦌)).hom (MvPolynomial.X variable₀) = point x :=
  included_variable
example : evaluation (ε₀.hom
    ((zeroInclusion.left.app (op ⦋0⦌)).hom (MvPolynomial.X variable₀))) = 1 := by
  rw [included_variable, point_augmentation]
  simp [evaluation, x]

end PolynomialPrismConcreteTests

end
