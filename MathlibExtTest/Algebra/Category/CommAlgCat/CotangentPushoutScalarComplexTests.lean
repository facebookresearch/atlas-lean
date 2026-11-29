/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.CotangentPushout.Coefficients
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentPushout.AdditiveNormalization
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentProjective
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Literal scalar pushout and coefficient complexes

This model retains B = ZMod6 ⊗[ℤ] ℤ and the scalar-changed polynomial algebra as literal
tensors. The independent polynomial presentation gives Kähler determinant coordinates1/−1,
while the augmentation-preserving X-square map gives2≠0, killed by coefficient3.
The Type1 coefficient diagram and the actual scalar-extended normalized complex are checked
on these constructed points. No tensor–homology interchange or comparison-selected class
is used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CommAlgCat
open CommAlgCat.CotangentPushout AlgebraicTopology
open scoped Simplicial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] tensorGroundAlgebra tensorRightAlgebra
attribute [local instance] overGroundAlgebra overRightAlgebra

namespace CotangentPushoutScalarComplexTests

private abbrev K := ZMod 6
private abbrev A : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ
private abbrev R := MvPolynomial (Fin 2) ℤ
private abbrev PAlg : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ R
private def aug : PAlg ⟶ A := CommAlgCat.ofHom (MvPolynomial.aeval (fun _ => 1))
private abbrev constAlg := SimplicialObject.const (CommAlgCat.{0} ℤ)
private abbrev P := Over.mk (constAlg.map aug)
private abbrev B := target.{0, 0, 0} ℤ K A
private abbrev tensorPolynomial :=
  (resolution.{0, 0, 0} ℤ K A P).left.obj (op ⦋0⦌)
private abbrev Q := Over.mk ((resolution.{0, 0, 0} ℤ K A P).hom.app (op ⦋0⦌))
private abbrev coefficientRingIso : B ≃ₐ[K] K := Algebra.TensorProduct.rid ℤ K K
private instance : Module B (ULift.{1} K) := Module.compHom _ coefficientRingIso.toRingHom
private abbrev M : ModuleCat.{1} B := ModuleCat.of B (ULift.{1} K)
private def m : M := ULift.up 1
private def X (i : Fin 2) : PAlg := MvPolynomial.X i
private def x (i : Fin 2) : tensorPolynomial := algebraUnit ℤ K PAlg (X i)

private def squareAlg : PAlg ⟶ PAlg := CommAlgCat.ofHom
  (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (X i) ^ 2 else X i))
private theorem square_aug : squareAlg ≫ aug = aug := by
  apply CommAlgCat.hom_ext
  ext i
  by_cases hi : i = 0
  · simp [squareAlg, aug, X, hi]
  · simp [squareAlg, aug, X, hi]
private def square : P ⟶ P := Over.homMk (constAlg.map squareAlg) (by
  exact (constAlg.map_comp squareAlg aug).symm.trans (congrArg constAlg.map square_aug))

-- This polynomial tensor presentation is independent of every tested cotangent comparison.
private abbrev polynomialIso : (CommAlgCat.free.{0, 0} K).obj (Fin 2) ≅ tensorPolynomial :=
  CommAlgCat.isoMk (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) ℤ K).symm
private abbrev presentation := polynomialPresentationOver K B Q (Fin 2) polynomialIso
private abbrev presentationIso : presentation ≅ Q := Over.isoMk polynomialIso rfl
private abbrev sourceBasis := polynomialCotangentBasis K B Q (Fin 2) polynomialIso
private abbrev nativeCotangentIso := (cotangentFunctor K B).mapIso presentationIso
private abbrev basis := sourceBasis.map nativeCotangentIso.toLinearEquiv

private theorem polynomial_generator (i : Fin 2) :
    polynomialIso.hom.hom (MvPolynomial.X i) = x i := by
  change (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) ℤ K).symm (MvPolynomial.X i) =
    (1 : K) ⊗ₜ[ℤ] (MvPolynomial.X i)
  exact MvPolynomial.algebraTensorAlgEquiv_symm_X ℤ K i

private theorem basis_generator (i : Fin 2) : basis i = cotangentTensor K B Q 1 (x i) := by
  letI : Algebra (MvPolynomial (Fin 2) K) B :=
    (polynomialIso.hom ≫ Q.hom).hom.toRingHom.toAlgebra
  have hs : sourceBasis i = cotangentTensor K B presentation 1 (MvPolynomial.X i) := by
    change ((KaehlerDifferential.mvPolynomialBasis K (Fin 2)).baseChange B) i = _
    rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
    rfl
  change nativeCotangentIso.hom.hom (sourceBasis i) = _
  have hm := cotangentMap_tensor K B presentationIso.hom 1 (MvPolynomial.X i)
  exact (congrArg nativeCotangentIso.hom.hom hs).trans
    (hm.trans (congrArg (cotangentTensor K B Q 1) (polynomial_generator i)))

private def rows : cotangent K B Q →ₗ[B] (Fin 2 → B) := LinearMap.pi (fun i => basis.coord i)
private def determinant : (cotangent K B Q) [⋀^Fin 2]→ₗ[B] B :=
  (Matrix.detRowAlternating : (Fin 2 → B) [⋀^Fin 2]→ₗ[B] B).compLinearMap rows
private def exteriorDet : (⋀[B]^2 (cotangent K B Q)) →ₗ[B] B :=
  exteriorPower.alternatingMapLinearEquiv determinant
private def wedgeCoordinate : cotangentHigherLevel K B 2 Q →ₗ[B] B :=
  exteriorDet.comp (cotangentHigherExteriorIso K B 2 Q).hom.hom
private def firstCoordinate : cotangentHigherLevel K B 1 Q →ₗ[B] B :=
  (basis.coord 0).comp ((exteriorPower.oneEquiv B (cotangent K B Q)).toLinearMap.comp
    (cotangentHigherExteriorIso K B 1 Q).hom.hom)

private theorem augmentation_generator (i : Fin 2) : Q.hom.hom (x i) = 1 := by
  have h := resolution_augmentation_tmul.{0, 0, 0} ℤ K A P (op ⦋0⦌) (1 : K) (X i)
  have ha : aug.hom (X i) = (1 : ℤ) := MvPolynomial.aeval_X _ _
  change Q.hom.hom (x i) = (1 : K) ⊗ₜ[ℤ] aug.hom (X i) at h
  exact h.trans ((congrArg (fun z : ℤ => (1 : K) ⊗ₜ[ℤ] z) ha).trans (by rfl))

private theorem wedge_value : wedgeCoordinate (cotangentHigherTensor K B 1 Q 1 x) = 1 := by
  rw [wedgeCoordinate, LinearMap.comp_apply, cotangentHigherExteriorIso_tensor, one_smul,
    exteriorDet, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (fun i j : Fin 2 => basis.coord j (cotangentTensor K B Q 1 (x i))) = 1
  simp only [← basis_generator, Module.Basis.coord_apply, Module.Basis.repr_self]
  rw [Matrix.det_fin_two]
  norm_num

private theorem reversed_wedge_value :
    wedgeCoordinate (cotangentHigherTensor K B 1 Q 1 (fun i => x i.rev)) = -1 := by
  rw [wedgeCoordinate, LinearMap.comp_apply, cotangentHigherExteriorIso_tensor, one_smul,
    exteriorDet, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det
    (fun i j : Fin 2 => basis.coord j (cotangentTensor K B Q 1 (x i.rev))) = -1
  simp only [← basis_generator, Module.Basis.coord_apply, Module.Basis.repr_self]
  rw [Matrix.det_fin_two]
  norm_num

private theorem first_generator : firstCoordinate
    (cotangentHigherTensor K B 0 Q 1 (fun _ => x 0)) = 1 := by
  rw [firstCoordinate, LinearMap.comp_apply, LinearMap.comp_apply,
    cotangentHigherExteriorIso_tensor, one_smul, exteriorPower.oneEquiv_ιMulti]
  simp only [← basis_generator, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

private theorem coordinate_mul (p q : Q.left) :
    basis.coord 0 (cotangentTensor K B Q 1 (p * q)) =
      Q.hom.hom p * basis.coord 0 (cotangentTensor K B Q 1 q) +
        Q.hom.hom q * basis.coord 0 (cotangentTensor K B Q 1 p) := by
  letI : Module Q.left B := Module.compHom B Q.hom.hom.toRingHom
  letI : Module K B := Module.compHom B (algebraMap K B)
  let d : Derivation K Q.left B :=
    cotangentHomEquivDerivation K B Q (ModuleCat.of B B) (basis.coord 0)
  exact d.leibniz p q

private theorem square_coordinate : firstCoordinate
    (cotangentHigherTensor K B 0 Q 1 (fun _ => (x 0) ^ 2)) = 2 := by
  rw [firstCoordinate, LinearMap.comp_apply, LinearMap.comp_apply,
    cotangentHigherExteriorIso_tensor, one_smul, exteriorPower.oneEquiv_ιMulti]
  rw [pow_two, coordinate_mul, augmentation_generator]
  simp only [← basis_generator, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]
  norm_num

private def contract (n : ℕ) (f : cotangentHigherLevel K B n Q →ₗ[B] B) :
    M ⊗[B] cotangentHigherLevel K B n Q →ₗ[B] M :=
  (TensorProduct.rid B M).toLinearMap.comp (TensorProduct.map LinearMap.id f)
private theorem contract_tmul (n : ℕ) (f : cotangentHigherLevel K B n Q →ₗ[B] B)
    (y : cotangentHigherLevel K B n Q) :
    (contract n f (m ⊗ₜ[B] y)).down = coefficientRingIso (f y) := by
  rw [contract, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.rid_tmul]
  change coefficientRingIso (f y) * (1 : K) = _
  exact mul_one _

private abbrev sourceLevel (n : ℕ) :=
  (higherSimplicial.{0, 0, 0} ℤ A n P).obj (op ⦋0⦌)
private abbrev targetLevel (n : ℕ) :=
  (higherSimplicial.{0, 0, 0} K B n (resolution.{0, 0, 0} ℤ K A P)).obj (op ⦋0⦌)
private def sourceForm (p : PAlg) : sourceLevel 1 :=
  cotangentHigherTensor ℤ A 0 (Over.mk aug) 1 (fun _ => p)
private def sourceInput (p : PAlg) :
    (sourceCoefficientSimplicial.{0, 0, 0, 1} ℤ K A M 1 P).obj (op ⦋0⦌) := by
  letI : Module A M := Module.compHom M (algebraMap A B)
  exact m ⊗ₜ[A] sourceForm p
private def targetForm (p : tensorPolynomial) : targetLevel 1 :=
  cotangentHigherTensor K B 0 Q 1 (fun _ => p)
private abbrev diagramIso := coefficientDiagramIso.{0, 0, 0, 1} ℤ K A M 1 P

private theorem diagram_tensor (p : PAlg) :
    (diagramIso.hom.app (op ⦋0⦌)).hom (sourceInput p) =
      m ⊗ₜ[B] targetForm (algebraUnit ℤ K PAlg p) := by
  letI : Module A M := Module.compHom M (algebraMap A B)
  let F := coefficientFunctor.{0, 0, 0, 1} ℤ K A M
  let e := (higherSimplicialIso.{0, 0, 0} ℤ K A 1 P).hom.app (op ⦋0⦌)
  have hc := ModuleCat.TensorRestriction.cancellationNatIso_inv_tmul A B M
    (sourceLevel 1) m (sourceForm p)
  have he := higherSimplicialIso_tensor.{0, 0, 0} ℤ K A 0 P (op ⦋0⦌) (1 : B) (1 : A)
    (fun _ : Fin 1 => p)
  have he' : e.hom ((1 : B) ⊗ₜ[A] sourceForm p) = targetForm (algebraUnit ℤ K PAlg p) := by
    simpa only [map_one, mul_one] using he
  have hm := ModuleCat.tensorHomAt_tmul B (𝟙 M) e m
    ((1 : B) ⊗ₜ[A] sourceForm p)
  have ht : (F.map e).hom (m ⊗ₜ[B] ((1 : B) ⊗ₜ[A] sourceForm p)) =
      m ⊗ₜ[B] targetForm (algebraUnit ℤ K PAlg p) := by
    exact hm.trans (congrArg (fun y => m ⊗ₜ[B] y) he')
  have hp := coefficientDiagramIso_hom_app.{0, 0, 0, 1} ℤ K A M 1 P (op ⦋0⦌)
  have hx := ConcreteCategory.congr_hom hp (sourceInput p)
  change (diagramIso.hom.app (op ⦋0⦌)).hom (sourceInput p) =
    (F.map e).hom (((coefficientCancellation.{0, 0, 0, 1} ℤ K A M).inv.app
      (sourceLevel 1)).hom (sourceInput p)) at hx
  exact hx.trans ((congrArg (F.map e).hom hc).trans ht)

private theorem square_X : squareAlg.hom (X 0) = (X 0) ^ 2 := by
  change (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (X i) ^ 2 else X i))
    (MvPolynomial.X 0) = _
  rw [MvPolynomial.aeval_X, if_pos rfl]

private abbrev sourceMap := whiskerRight (higherSimplicialMap.{0, 0, 0} ℤ A 1 square)
  (restrictionCoefficientFunctor.{0, 0, 0, 1} ℤ K A M)
private abbrev targetMap := whiskerRight
  (higherSimplicialMap.{0, 0, 0} K B 1 (resolutionMap.{0, 0, 0} ℤ K A square))
  (coefficientFunctor.{0, 0, 0, 1} ℤ K A M)
private theorem source_map_X : (sourceMap.app (op ⦋0⦌)).hom (sourceInput (X 0)) =
    sourceInput ((X 0) ^ 2) := by
  letI : Module A M := Module.compHom M (algebraMap A B)
  let f : Over.mk aug ⟶ Over.mk aug := Over.homMk squareAlg square_aug
  have hm := ModuleCat.TensorRestriction.functorAt_map_tmul A B M
    (cotangentHigherMap ℤ A 1 f) m (sourceForm (X 0))
  have hv := cotangentHigherMap_tensor ℤ A 0 f 1 (fun _ : Fin 1 => X 0)
  have hx : (cotangentHigherMap ℤ A 1 f).hom (sourceForm (X 0)) =
      sourceForm ((X 0) ^ 2) := by
    exact hv.trans (congrArg sourceForm square_X)
  exact hm.trans (congrArg (fun y => m ⊗ₜ[A] y) hx)

private theorem diagram_square_value :
    (contract 1 firstCoordinate
      ((diagramIso.hom.app (op ⦋0⦌)).hom (sourceInput ((X 0) ^ 2)))).down = (2 : K) := by
  rw [diagram_tensor]
  have hp : algebraUnit ℤ K PAlg ((X 0) ^ 2) = (x 0) ^ 2 := map_pow _ _ _
  rw [hp]
  rw [contract_tmul]
  change coefficientRingIso
    (firstCoordinate (cotangentHigherTensor K B 0 Q 1 (fun _ => (x 0) ^ 2))) = _
  rw [square_coordinate]
  norm_num

private theorem diagram_left_value :
    (contract 1 firstCoordinate ((diagramIso.hom.app (op ⦋0⦌)).hom
      ((sourceMap.app (op ⦋0⦌)).hom (sourceInput (X 0))))).down = (2 : K) := by
  rw [source_map_X]
  exact diagram_square_value

private theorem diagram_right_value :
    (contract 1 firstCoordinate ((targetMap.app (op ⦋0⦌)).hom
      ((diagramIso.hom.app (op ⦋0⦌)).hom (sourceInput (X 0))))).down = (2 : K) := by
  have h := congrArg (fun η => η.app (op ⦋0⦌))
    (coefficientDiagramIso_naturality.{0, 0, 0, 1} ℤ K A M 1 square)
  have hv := ConcreteCategory.congr_hom h (sourceInput (X 0))
  change (diagramIso.hom.app (op ⦋0⦌)).hom
    ((sourceMap.app (op ⦋0⦌)).hom (sourceInput (X 0))) =
    (targetMap.app (op ⦋0⦌)).hom
      ((diagramIso.hom.app (op ⦋0⦌)).hom (sourceInput (X 0))) at hv
  exact (congrArg (fun z => (contract 1 firstCoordinate z).down) hv).symm.trans diagram_left_value

private abbrev sourceDiagram := higherSimplicial.{0, 0, 0} ℤ A 1 P
private abbrev targetDiagram := higherSimplicial.{0, 0, 0} K B 1 (resolution.{0, 0, 0} ℤ K A P)
private abbrev F := moduleFunctor.{0, 0, 0} ℤ K A
private abbrev alternating := alternatingIso.{0, 0, 0} ℤ K A 1 P
private def alternatingInput : ((mappedAlternatingFunctor.{0, 0, 0} ℤ K A 1).obj P).X 0 :=
  (1 : B) ⊗ₜ[A] sourceForm ((X 0) ^ 2)
private theorem alternating_value :
    firstCoordinate ((alternating.hom.f 0).hom alternatingInput) = 2 := by
  rw [alternatingIso_hom_f]
  have h := higherSimplicialIso_tensor.{0, 0, 0} ℤ K A 0 P (op ⦋0⦌) (1 : B) (1 : A)
    (fun _ : Fin 1 => (X 0) ^ 2)
  have hp : algebraUnit ℤ K PAlg ((X 0) ^ 2) = (x 0) ^ 2 := map_pow _ _ _
  have ht : (alternating.hom.f 0).hom alternatingInput = targetForm ((x 0) ^ 2) := by
    simpa only [map_one, mul_one, hp] using h
  exact (congrArg firstCoordinate ht).trans square_coordinate

private abbrev pS := DoldKan.PInftyToNormalizedMooreComplex sourceDiagram
private abbrev iS := inclusionOfMooreComplexMap sourceDiagram
private abbrev pT := DoldKan.PInftyToNormalizedMooreComplex targetDiagram
private abbrev iT := inclusionOfMooreComplexMap targetDiagram
private abbrev normalized := normalizedPushoutIso.{0, 0, 0} ℤ K A 1 P
private def normalizedInput : ((mappedNormalizedFunctor.{0, 0, 0} ℤ K A 1).obj P).X 0 :=
  (F.map (pS.f 0)).hom alternatingInput

private theorem normalization_transport : F.map (pS.f 0) ≫ normalized.hom.f 0 ≫ iT.f 0 =
    alternating.hom.f 0 := by
  have hs := congrArg (fun f :
    (alternatingFaceMapComplex (ModuleCat.{0} A)).obj sourceDiagram ⟶
      (alternatingFaceMapComplex (ModuleCat.{0} A)).obj sourceDiagram => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap sourceDiagram)
  have ht := congrArg (fun f :
    (alternatingFaceMapComplex (ModuleCat.{0} B)).obj targetDiagram ⟶
      (alternatingFaceMapComplex (ModuleCat.{0} B)).obj targetDiagram => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap targetDiagram)
  change pS.f 0 ≫ iS.f 0 = _ at hs
  change pT.f 0 ≫ iT.f 0 = _ at ht
  rw [DoldKan.PInfty_f_0] at hs ht
  have hc := congrArg (fun f :
    ((mappedNormalizedFunctor.{0, 0, 0} ℤ K A 1).obj P) ⟶
      ((targetNormalizedFunctor.{0, 0, 0} ℤ K A 1).obj P) => f.f 0)
    ((normalizedPushoutIso_hom_eq_old.{0, 0, 0} ℤ K A 1 P).trans
      (normalizedHomotopyEquiv_hom.{0, 0, 0} ℤ K A 1 P))
  change normalized.hom.f 0 = F.map (iS.f 0) ≫ alternating.hom.f 0 ≫ pT.f 0 at hc
  calc
    F.map (pS.f 0) ≫ normalized.hom.f 0 ≫ iT.f 0 =
        (F.map (pS.f 0) ≫ F.map (iS.f 0)) ≫ alternating.hom.f 0 ≫
          (pT.f 0 ≫ iT.f 0) := by rw [hc]; simp only [Category.assoc]
    _ = alternating.hom.f 0 := by
      rw [← F.map_comp, hs, F.map_id, ht, Category.id_comp, Category.comp_id]

private theorem normalized_value : firstCoordinate
    ((iT.f 0).hom ((normalized.hom.f 0).hom normalizedInput)) = 2 := by
  have h := ConcreteCategory.congr_hom normalization_transport alternatingInput
  change (iT.f 0).hom ((normalized.hom.f 0).hom normalizedInput) =
    (alternating.hom.f 0).hom alternatingInput at h
  exact (congrArg firstCoordinate h).trans alternating_value

-- Native tensor presentation preserves the augmented polynomial variables.
example : coefficientRingIso ((1 : K) ⊗ₜ[ℤ] (3 : ℤ)) = (3 : K) := by
  rw [Algebra.TensorProduct.rid_tmul]
  norm_num
example : ((resolutionMap.{0, 0, 0} ℤ K A square).left.app (op ⦋0⦌)).hom (x 0) =
    (x 0) ^ 2 := by
  have h := resolutionMap_tmul.{0, 0, 0} ℤ K A square (op ⦋0⦌) (1 : K) (X 0)
  have hp : algebraUnit ℤ K PAlg ((X 0) ^ 2) = (x 0) ^ 2 := map_pow _ _ _
  exact h.trans ((congrArg (algebraUnit ℤ K PAlg) square_X).trans hp)

-- Independent Kähler coordinates distinguish ordered wedges and the X-square derivative.
example : (contract 2 wedgeCoordinate
    (m ⊗ₜ[B] cotangentHigherTensor K B 1 Q 1 x)).down = (1 : K) := by
  rw [contract_tmul, wedge_value, map_one]
example : (contract 2 wedgeCoordinate
    (m ⊗ₜ[B] cotangentHigherTensor K B 1 Q 1 (fun i => x i.rev))).down = (-1 : K) := by
  rw [contract_tmul, reversed_wedge_value, map_neg, map_one]
example : (contract 1 firstCoordinate ((diagramIso.hom.app (op ⦋0⦌)).hom
    (sourceInput ((X 0) ^ 2)))).down = (2 : K) := diagram_square_value
example : (diagramIso.hom.app (op ⦋0⦌)).hom (sourceInput ((X 0) ^ 2)) ≠ 0 := by
  intro h
  have hv := congrArg (fun z => (contract 1 firstCoordinate z).down) h
  rw [diagram_square_value, map_zero] at hv
  exact (by decide : (2 : K) ≠ 0) hv
example : (3 : B) • (contract 1 firstCoordinate ((diagramIso.hom.app (op ⦋0⦌)).hom
    (sourceInput ((X 0) ^ 2)))) = 0 := by
  apply ULift.ext
  change coefficientRingIso (3 : B) *
    (contract 1 firstCoordinate ((diagramIso.hom.app (op ⦋0⦌)).hom
      (sourceInput ((X 0) ^ 2)))).down = 0
  rw [diagram_square_value]
  norm_num

-- The two actual coefficient-diagram routes and the normalized scalar-extended chain give2.
example : (contract 1 firstCoordinate ((diagramIso.hom.app (op ⦋0⦌)).hom
    ((sourceMap.app (op ⦋0⦌)).hom (sourceInput (X 0))))).down = (2 : K) ∧
    (contract 1 firstCoordinate ((targetMap.app (op ⦋0⦌)).hom
      ((diagramIso.hom.app (op ⦋0⦌)).hom (sourceInput (X 0))))).down = (2 : K) :=
  ⟨diagram_left_value, diagram_right_value⟩
example : firstCoordinate ((alternating.hom.f 0).hom alternatingInput) = (2 : B) :=
  alternating_value
example : firstCoordinate ((iT.f 0).hom ((normalized.hom.f 0).hom normalizedInput)) =
    (2 : B) := normalized_value

example : normalizedInput ≠ 0 := by
  intro h
  have hv := congrArg (fun y => coefficientRingIso
    (firstCoordinate ((iT.f 0).hom ((normalized.hom.f 0).hom y)))) h
  rw [normalized_value, map_zero, map_zero, map_zero] at hv
  norm_num at hv

-- The actual augmented X-square map also commutes with normalization on that nonzero point.
example : (normalized.hom.f 0).hom
    ((((mappedNormalizedFunctor.{0, 0, 0} ℤ K A 1).map square).f 0).hom normalizedInput) =
      (((targetNormalizedFunctor.{0, 0, 0} ℤ K A 1).map square).f 0).hom
        ((normalized.hom.f 0).hom normalizedInput) := by
  have h := congrArg (fun f => f.f 0)
    (normalizedPushoutIso_naturality.{0, 0, 0} ℤ K A 1 square)
  exact ConcreteCategory.congr_hom h normalizedInput

end CotangentPushoutScalarComplexTests
