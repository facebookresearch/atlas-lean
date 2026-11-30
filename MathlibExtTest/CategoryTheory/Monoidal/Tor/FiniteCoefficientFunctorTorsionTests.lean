/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteCoefficientFunctor
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerConstruction
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite-length-valued Tor and genuine coefficient maps

Over the opposite integers, the first coefficient is ZMod 6-op and the second is the
native multiplication-by-four quotient. A literal tensor of three and the regular unit
is a cycle in degree one. Its native Tor class has detector value three and is nonzero.
Finite data are constructed from this two-term projective resolution and finite tensor
terms; both coefficients are nonflat.

The finite-length-valued first-coefficient functor kills the class under scalar two and
preserves it under scalar three. The second-coefficient natural transformation is evaluated
against a different ULift0 copy of the quotient, with actual nonzero maps detected as two
and three modulo four. Native ULift to carrier height two also exercises the general
linear full-subcategory lift on a nonzero point.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteCoefficientFunctorTorsionTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private instance : Algebra R A := (Int.castRingHom (ZMod 6)).op.toAlgebra
private instance : Module R A := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev X : C := ModuleCat.of R A
local instance : Module R X := X.isModule
private abbrev U : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev mulFour : U ⟶ U := ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 4
private abbrev N : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 4
private theorem fourRegular : IsLeftRegular (4 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h
private abbrev P : ProjectiveResolution N :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 4 fourRegular
private abbrev F : C ⥤ C := (tensoringLeft C).obj X
private abbrev K : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev T : C := ((Tor C 1).obj X).obj N
private abbrev oneU : U := ULift.up (op (1 : ℤ))
private abbrev oneX : X := op (1 : ZMod 6)
private abbrev three : X := op (3 : ZMod 6)
private abbrev twoR : R := op (2 : ℤ)
private abbrev threeR : R := op (3 : ℤ)
private abbrev fourR : R := op (4 : ℤ)
private abbrev tau : K.X 1 := three ⊗ₜ[R] oneU

private def regularIso : U ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def termIso : F.obj U ≅ X :=
  F.mapIso regularIso ≪≫ (TensorProduct.rid R A).toModuleIso
private abbrev unitIso : K.X 1 ≅ X := termIso
private lemma tau_value : unitIso.hom.hom tau = three := by
  change TensorProduct.rid R A
    (TensorProduct.map LinearMap.id
      (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (three ⊗ₜ[R] oneU)) = three
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  exact one_smul R three
private lemma twoThree : twoR • three = 0 := by decide
private lemma threeThree : threeR • three = three := by decide
private lemma fourThree : fourR • three = 0 := by decide
private lemma three_ne_zero : three ≠ 0 := by decide

private lemma mulFour_eq : mulFour = fourR • (𝟙 U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * op (4 : ℤ) = op (4 : ℤ) * x.down
  exact mul_comm _ _
private lemma resolving_d : P.complex.d 1 0 = fourR • (𝟙 U) :=
  (ModuleCat.RegularElement.projectiveResolution_d_one_zero.{0, 0} ℤ 4 fourRegular).trans
    mulFour_eq
private lemma tensor_d : K.d 1 0 = fourR • (𝟙 (K.X 1)) := by
  have hd := congrArg (fun f : U ⟶ U => F.map f) resolving_d
  have hs := F.map_smul fourR (𝟙 U)
  have hi := F.map_id U
  exact hd.trans (hs.trans (congrArg (fun f : F.obj U ⟶ F.obj U => fourR • f) hi))
private lemma tau_cycle : (K.d 1 0).hom tau = 0 := by
  have ht : fourR • tau = 0 := by
    change fourR • (three ⊗ₜ[R] oneU) = 0
    rw [TensorProduct.smul_tmul', fourThree, TensorProduct.zero_tmul]
  have hd := congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom tau) tensor_d
  have he : (fourR • (𝟙 (K.X 1))).hom tau = fourR • tau := by
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply]
  exact hd.trans (he.trans ht)

private def representative : U ⟶ K.X 1 :=
  ModuleCat.RegularElement.regularHomFrom ℤ (K.X 1) tau
private lemma representative_one : representative.hom oneU = tau := by
  change (1 : R) • tau = tau
  exact one_smul R tau
private lemma representative_closed : representative ≫ K.d 1 0 = 0 := by
  apply (ModuleCat.RegularElement.regularHomEquiv ℤ (K.X 0)).injective
  change (K.d 1 0).hom (representative.hom oneU) = 0
  exact (congrArg (K.d 1 0).hom representative_one).trans tau_cycle
private def cycleLift : U ⟶ K.cycles 1 :=
  K.liftCycles representative 0 (ChainComplex.next_nat_succ 0) representative_closed
private theorem support (j : ℕ) (hj : 2 ≤ j) : IsZero (P.complex.X j) :=
  ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 0}
    ℤ 4 fourRegular j (by omega)
private lemma higher_d_zero : K.d 2 1 = 0 :=
  (F.map_isZero (support 2 (by decide))).eq_of_src _ _
private def cyclesIso : K.cycles 1 ≅ K.homology 1 :=
  K.isoHomologyπ 2 1 (ChainComplex.prev ℕ 1) higher_d_zero
private def comparison : T ≅ K.homology 1 := P.isoLeftDerivedObj F 1
private def classMap : U ⟶ T := cycleLift ≫ cyclesIso.hom ≫ comparison.inv
private def detector : T ⟶ X :=
  comparison.hom ≫ cyclesIso.inv ≫ K.iCycles 1 ≫ unitIso.hom
private abbrev xi : T := classMap.hom oneU
private lemma classMap_detector : classMap ≫ detector = representative ≫ unitIso.hom := by
  dsimp only [classMap, detector]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  simpa only [cycleLift, Category.assoc] using
    congrArg (fun f : U ⟶ K.X 1 => f ≫ unitIso.hom)
      (K.liftCycles_i representative 0 (ChainComplex.next_nat_succ 0) representative_closed)
private lemma detector_xi : detector.hom xi = three := by
  have h := congrArg (fun f : U ⟶ X => f.hom oneU) classMap_detector
  exact h.trans ((congrArg unitIso.hom.hom representative_one).trans tau_value)
private instance detector_mono : Mono detector := by
  dsimp only [detector]
  infer_instance
private lemma detector_injective : Function.Injective detector.hom :=
  (ModuleCat.mono_iff_injective detector).mp inferInstance
private lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  exact three_ne_zero
    (detector_xi.symm.trans ((congrArg detector.hom h).trans detector.hom.map_zero))
private lemma scalar_two : twoR • xi = 0 := by
  apply detector_injective
  exact (detector.hom.map_smul twoR xi).trans
    ((congrArg (fun x : X => twoR • x) detector_xi).trans
      (twoThree.trans detector.hom.map_zero.symm))
private lemma scalar_three : threeR • xi = xi := by
  apply detector_injective
  exact (detector.hom.map_smul threeR xi).trans
    ((congrArg (fun x : X => threeR • x) detector_xi).trans
      (threeThree.trans detector_xi.symm))

private theorem coefficientFinite : IsFiniteLength R X := by
  let : Finite X := Finite.of_injective (fun x : X => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R X, isArtinian_of_finite (R := R) (M := X)⟩
private theorem tensorFinite (j : ℕ) (hj : j < 2) :
    IsFiniteLength R (F.obj (P.complex.X j)) := by
  have he : j = 0 ∨ j = 1 := by omega
  rcases he with rfl | rfl
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficientFinite
  · exact termIso.symm.toLinearEquiv.isFiniteLength coefficientFinite
private abbrev data : FiniteTorData R X N :=
  FiniteTorData.ofResolution R X P 2 support tensorFinite
private abbrev coefficientObject : FiniteTorCoefficient R N := ⟨X, ⟨data⟩⟩
private abbrev finiteFunctor := FiniteTorCoefficient.torFunctor R N 1
private abbrev forgottenFunctor := finiteFunctor ⋙ (ModuleCat.finiteLengthProperty R).ι
private def firstMap (r : R) : T ⟶ T :=
  forgottenFunctor.map (r • (𝟙 coefficientObject))
private lemma firstMap_eq_smul (r : R) : firstMap r = r • (𝟙 T) :=
  (forgottenFunctor.map_smul r (𝟙 coefficientObject)).trans
    (congrArg (fun f : T ⟶ T => r • f) (forgottenFunctor.map_id coefficientObject))

private abbrev Ncopy : C := ModuleCat.of R (ULift.{0} N)
private def copyIso : N ≅ Ncopy :=
  (ULift.moduleEquiv : ULift.{0} N ≃ₗ[R] N).symm.toModuleIso
private abbrev copyData := FiniteTorData.mapIso R data (Iso.refl X) copyIso
private abbrev bothObject : FiniteTorCoefficient.Pair R N Ncopy :=
  ⟨X, ⟨⟨data⟩, ⟨copyData⟩⟩⟩
private abbrev leftFunctor := ObjectProperty.ιOfLE (inf_le_left :
  finiteTorCoefficientProperty R N ⊓ finiteTorCoefficientProperty R Ncopy ≤
    finiteTorCoefficientProperty R N) ⋙ FiniteTorCoefficient.torFunctor R N 1
private abbrev rightFunctor := ObjectProperty.ιOfLE (inf_le_right :
  finiteTorCoefficientProperty R N ⊓ finiteTorCoefficientProperty R Ncopy ≤
    finiteTorCoefficientProperty R Ncopy) ⋙ FiniteTorCoefficient.torFunctor R Ncopy 1
private abbrev Tcopy : C := ((Tor C 1).obj X).obj Ncopy
private def copyTorIso : T ≅ Tcopy := ((Tor C 1).obj X).mapIso copyIso
private def componentLinear : (leftFunctor ⟶ rightFunctor) →ₗ[R] (T ⟶ Tcopy) :=
  ((ModuleCat.finiteLengthProperty R).ι.mapLinearMap R
    (X := leftFunctor.obj bothObject) (Y := rightFunctor.obj bothObject)).comp
      (NatTrans.appLinearMap (R := R) bothObject)
private def secondLinear : (N ⟶ Ncopy) →ₗ[R] (T ⟶ Tcopy) :=
  componentLinear.comp (FiniteTorCoefficient.coefficientMapLinear R 1 (N := N) (N' := Ncopy))
private def secondMap (r : R) : T ⟶ Tcopy := secondLinear (r • copyIso.hom)
private abbrev copyXi : Tcopy := copyTorIso.hom.hom xi
private lemma secondMap_eq_smul (r : R) : secondMap r = r • copyTorIso.hom := by
  have hid : secondLinear copyIso.hom = copyTorIso.hom := rfl
  exact (secondLinear.map_smul r copyIso.hom).trans
    (congrArg (fun f : T ⟶ Tcopy => r • f) hid)

private abbrev A4 := (ZMod 4)ᵐᵒᵖ
private instance : Algebra R A4 := (Int.castRingHom (ZMod 4)).op.toAlgebra
private instance : Module R A4 := Algebra.toModule
private abbrev Z4 : C := ModuleCat.of R A4
private def regularToFour : U ⟶ Z4 :=
  ModuleCat.RegularElement.regularHomFrom ℤ Z4 (op (1 : ZMod 4))
private lemma regularToFour_closed : mulFour ≫ regularToFour = 0 := by
  apply (ModuleCat.RegularElement.regularHomEquiv ℤ Z4).injective
  change regularToFour.hom (mulFour.hom oneU) = 0
  change (op (4 : ℤ) : R) • (op (1 : ZMod 4) : Z4) = 0
  decide
private def quotientDetector : N ⟶ Z4 :=
  cokernel.desc mulFour regularToFour regularToFour_closed
private abbrev quotientUnit : N := (cokernel.π mulFour).hom oneU
private lemma quotientUnit_value : quotientDetector.hom quotientUnit = op (1 : ZMod 4) := by
  have h := congrArg (fun f : U ⟶ Z4 => f.hom oneU)
    (cokernel.π_desc mulFour regularToFour regularToFour_closed)
  exact h.trans (by change (1 : R) • (op (1 : ZMod 4) : Z4) = _; exact one_smul _ _)
private lemma quotientUnit_ne_zero : quotientUnit ≠ 0 := by
  intro h
  exact (by decide : (op (1 : ZMod 4) : Z4) ≠ 0)
    (quotientUnit_value.symm.trans
      ((congrArg quotientDetector.hom h).trans quotientDetector.hom.map_zero))
private lemma four_quotientUnit : fourR • quotientUnit = 0 := by
  have hc := congrArg (fun f : U ⟶ N => f.hom oneU) (cokernel.condition mulFour)
  have hm : mulFour.hom oneU = fourR • oneU := by
    rw [mulFour_eq, ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply]
  have hd : (cokernel.π mulFour).hom (fourR • oneU) = 0 :=
    (congrArg (cokernel.π mulFour).hom hm).symm.trans hc
  exact ((cokernel.π mulFour).hom.map_smul fourR oneU).symm.trans hd
private def copiedQuotientDetector : Ncopy ⟶ Z4 := copyIso.inv ≫ quotientDetector
private lemma copiedUnit_value :
    copiedQuotientDetector.hom (copyIso.hom.hom quotientUnit) = op (1 : ZMod 4) := by
  have h := congrArg (fun f : N ⟶ Z4 => f.hom quotientUnit)
    (copyIso.hom_inv_id_assoc quotientDetector)
  exact h.trans quotientUnit_value
private def copiedCoefficient (r : R) : N ⟶ Ncopy := r • copyIso.hom
private lemma copiedCoefficient_value (r : R) :
    copiedQuotientDetector.hom ((copiedCoefficient r).hom quotientUnit) =
      r • (op (1 : ZMod 4) : Z4) := by
  rw [copiedCoefficient, ModuleCat.hom_smul, LinearMap.smul_apply,
    copiedQuotientDetector.hom.map_smul, copiedUnit_value]

private abbrev uliftTwo : C ⥤ ModuleCat.{2} R := ModuleCat.uliftFunctor.{2, 0} R
private abbrev liftedFiniteFunctor :
    ModuleCat.FiniteLength.{0, 0} R ⥤ ModuleCat.FiniteLength.{0, 2} R :=
  (ModuleCat.finiteLengthProperty.{0, 2} R).lift
    ((ModuleCat.finiteLengthProperty.{0, 0} R).ι ⋙ uliftTwo)
    (fun M => (ULift.moduleEquiv : uliftTwo.obj M.obj ≃ₗ[R] M.obj).symm.isFiniteLength M.property)
private abbrev finiteX : ModuleCat.FiniteLength.{0, 0} R := ⟨X, coefficientFinite⟩

example : ¬ Module.Flat R X := by
  intro h
  let : Module.Flat R X := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneX = 0 := by decide
  have he : (op (6 : ℤ) : R) • oneX = (op (6 : ℤ) : R) • (0 : X) :=
    hz.trans ((smul_zero (op (6 : ℤ)) : (op (6 : ℤ) : R) • (0 : X) = 0).symm)
  exact (by decide : oneX ≠ 0) (Module.Flat.isSMulRegular_of_isRegular (M := X) hr he)
example : ¬ Module.Flat R N := by
  intro h
  let : Module.Flat R N := h
  have hr : IsRegular fourR := IsRegular.of_ne_zero (by decide)
  have he : fourR • quotientUnit = fourR • (0 : N) :=
    four_quotientUnit.trans ((smul_zero fourR : fourR • (0 : N) = 0).symm)
  exact quotientUnit_ne_zero (Module.Flat.isSMulRegular_of_isRegular (M := N) hr he)
example : data.cutoff = 2 := rfl
example : finiteFunctor.Additive := infer_instance
example : finiteFunctor.Linear R := infer_instance
example : IsFiniteLength R (finiteFunctor.obj coefficientObject).obj :=
  (finiteFunctor.obj coefficientObject).property
example : detector.hom xi = three := detector_xi
example : xi ≠ 0 := xi_ne_zero
example : (firstMap twoR).hom xi = 0 := by
  rw [firstMap_eq_smul, ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply]
  exact scalar_two
example : (firstMap threeR).hom xi = xi := by
  rw [firstMap_eq_smul, ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply]
  exact scalar_three
example : (secondMap twoR).hom xi = 0 := by
  rw [secondMap_eq_smul, ModuleCat.hom_smul, LinearMap.smul_apply,
    ← copyTorIso.hom.hom.map_smul, scalar_two, copyTorIso.hom.hom.map_zero]
example : (secondMap threeR).hom xi = copyXi := by
  rw [secondMap_eq_smul, ModuleCat.hom_smul, LinearMap.smul_apply,
    ← copyTorIso.hom.hom.map_smul, scalar_three]
example : copyXi ≠ 0 := by
  intro h
  exact xi_ne_zero (copyTorIso.toLinearEquiv.injective (h.trans copyTorIso.hom.hom.map_zero.symm))
example : copiedCoefficient twoR ≠ 0 := by
  intro h
  have hv : copiedQuotientDetector.hom ((copiedCoefficient twoR).hom quotientUnit) =
      op (2 : ZMod 4) := (copiedCoefficient_value twoR).trans (by decide)
  have hz := congrArg (fun f : N ⟶ Ncopy => copiedQuotientDetector.hom (f.hom quotientUnit)) h
  exact (by decide : (op (2 : ZMod 4) : Z4) ≠ 0)
    (hv.symm.trans (hz.trans copiedQuotientDetector.hom.map_zero))
example : copiedCoefficient threeR ≠ copyIso.hom := by
  intro h
  have hv : copiedQuotientDetector.hom ((copiedCoefficient threeR).hom quotientUnit) =
      op (3 : ZMod 4) := (copiedCoefficient_value threeR).trans (by decide)
  have hz := congrArg (fun f : N ⟶ Ncopy => copiedQuotientDetector.hom (f.hom quotientUnit)) h
  exact (by decide : (op (3 : ZMod 4) : Z4) ≠ op (1 : ZMod 4))
    (hv.symm.trans (hz.trans copiedUnit_value))
example : liftedFiniteFunctor.Additive := infer_instance
example : liftedFiniteFunctor.Linear R := infer_instance
example : (liftedFiniteFunctor.map (twoR • (𝟙 finiteX))).hom.hom
    (ULift.up three) = 0 := by
  change ULift.up (twoR • three) = (0 : ULift.{2} X)
  exact congrArg (ULift.up : X → ULift.{2} X) twoThree
example : (liftedFiniteFunctor.map (threeR • (𝟙 finiteX))).hom.hom
    (ULift.up three) = ULift.up three := by
  change ULift.up (threeR • three) = (ULift.up three : ULift.{2} X)
  exact congrArg (ULift.up : X → ULift.{2} X) threeThree

end FiniteCoefficientFunctorTorsionTests
