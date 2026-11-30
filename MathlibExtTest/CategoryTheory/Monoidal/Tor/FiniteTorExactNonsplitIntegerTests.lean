/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteExactEuler
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteExactConnecting
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerConstruction
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerIso
import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import MathlibExt.Algebra.Category.ModuleCat.NativeTorFlatUniverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite Tor data in the nonsplit multiplication-by-three integer sequence

The principal right-quotient presentation `ℤ → ℤ → ℤ/3ℤ` is short exact and nonsplit.
With `(ZMod 6)ᵐᵒᵖ` coefficients, the literal tensor `2 ⊗ 1` represents a nonzero native
Tor₁ class. Multiplication by two detects the value four, and multiplication by three
kills the class. Native connecting monicity and coefficient naturality give the same
nonzero and zero results on the boundaries, in both Tor variables.

Finite data for the three coefficients come from their actual projective presentations
and native symmetry. They exercise all three two-out-of-three constructors and the
signed Euler identity, with cutoffs that need not be minimal.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteTorExactNonsplitIntegerTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private instance : Algebra R A := (Int.castRingHom (ZMod 6)).op.toAlgebra
private instance : Module R A := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev X : C := ModuleCat.of R A
local instance : Module R X := X.isModule
private abbrev U : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev mulThree : U ⟶ U := ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 3
private abbrev N : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 3
private theorem threeRegular : IsLeftRegular (3 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h
private abbrev P : ProjectiveResolution N :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 3 threeRegular
private abbrev F : C ⥤ C := (tensoringLeft C).obj X
private abbrev K : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev T : C := ((Tor C 1).obj X).obj N
private abbrev oneU : U := ULift.up (op (1 : ℤ))
private abbrev oneX : X := op (1 : ZMod 6)
private abbrev value : X := op (2 : ZMod 6)
private abbrev four : X := op (4 : ZMod 6)
private abbrev twoR : R := op (2 : ℤ)
private abbrev threeR : R := op (3 : ℤ)
private abbrev multR : R := op (3 : ℤ)
private abbrev tau : K.X 1 := value ⊗ₜ[R] oneU

private def regularIso : U ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def termIso : F.obj U ≅ X :=
  F.mapIso regularIso ≪≫ (TensorProduct.rid R A).toModuleIso
private abbrev unitIso : K.X 1 ≅ X := termIso
private lemma tau_value : unitIso.hom.hom tau = value := by
  change TensorProduct.rid R A
    (TensorProduct.map LinearMap.id
      (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (value ⊗ₜ[R] oneU)) = value
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  exact one_smul R value
private lemma valueTwo : twoR • value = four := by decide
private lemma valueThree : threeR • value = 0 := by decide
private lemma annihilate_value : multR • value = 0 := valueThree
private lemma value_ne_zero : value ≠ 0 := by decide
private lemma four_ne_zero : four ≠ 0 := by decide

private lemma mulThree_eq : mulThree = multR • (𝟙 U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * op (3 : ℤ) = op (3 : ℤ) * x.down
  exact mul_comm _ _
private lemma resolving_d : P.complex.d 1 0 = multR • (𝟙 U) :=
  (ModuleCat.RegularElement.projectiveResolution_d_one_zero.{0, 0} ℤ 3 threeRegular).trans
    mulThree_eq
private lemma tensor_d : K.d 1 0 = multR • (𝟙 (K.X 1)) := by
  have hd := congrArg (fun f : U ⟶ U => F.map f) resolving_d
  have hs := F.map_smul multR (𝟙 U)
  have hi := F.map_id U
  exact hd.trans (hs.trans (congrArg (fun f : F.obj U ⟶ F.obj U => multR • f) hi))
private lemma tau_cycle : (K.d 1 0).hom tau = 0 := by
  have ht : multR • tau = 0 := by
    change multR • (value ⊗ₜ[R] oneU) = 0
    rw [TensorProduct.smul_tmul', annihilate_value, TensorProduct.zero_tmul]
  have hd := congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom tau) tensor_d
  have he : (multR • (𝟙 (K.X 1))).hom tau = multR • tau := by
    rw [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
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
    ℤ 3 threeRegular j (by omega)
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
private lemma detector_xi : detector.hom xi = value := by
  have h := congrArg (fun f : U ⟶ X => f.hom oneU) classMap_detector
  exact h.trans ((congrArg unitIso.hom.hom representative_one).trans tau_value)
private instance detector_mono : Mono detector := by
  dsimp only [detector]
  infer_instance
private lemma detector_injective : Function.Injective detector.hom :=
  (ModuleCat.mono_iff_injective detector).mp inferInstance
private lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  exact value_ne_zero
    (detector_xi.symm.trans ((congrArg detector.hom h).trans detector.hom.map_zero))

private abbrev S : ShortComplex C := ModuleCat.RegularElement.sequence.{0, 0} ℤ 3
private theorem shortExact : S.ShortExact :=
  ModuleCat.RegularElement.sequence_shortExact.{0, 0} ℤ 3 threeRegular

private theorem nonsplit : ¬ Nonempty S.Splitting := by
  rintro ⟨s⟩
  let r : U ⟶ U := s.r
  have hr : mulThree ≫ r = 𝟙 U := s.f_r
  have h := congrArg (fun f : U ⟶ U => f.hom oneU) hr
  change r.hom (mulThree.hom oneU) = oneU at h
  rw [mulThree_eq, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, r.hom.map_smul] at h
  have hi := congrArg (fun x : U => x.down.unop) h
  change (r.hom oneU).down.unop * 3 = 1 at hi
  omega

private lemma finiteLength_X : IsFiniteLength R X := by
  change IsFiniteLength R A
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R A, isArtinian_of_finite (R := R) (M := A)⟩

private theorem tensor_terms_finite (j : ℕ) (hj : j < 2) :
    IsFiniteLength R (F.obj (P.complex.X j)) := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · change IsFiniteLength R (F.obj U)
    exact termIso.toLinearEquiv.symm.isFiniteLength finiteLength_X
  · change IsFiniteLength R (F.obj U)
    exact termIso.toLinearEquiv.symm.isFiniteLength finiteLength_X

private def quotientDataSecond : FiniteTorData R X N :=
  FiniteTorData.ofResolution R X P 2 support tensor_terms_finite

private theorem regular_support (j : ℕ) (hj : 1 ≤ j) :
    IsZero ((ProjectiveResolution.self U).complex.X j) := by
  change IsZero (((ChainComplex.single₀ C).obj U).X j)
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 U j (by omega)

private theorem regular_tensor_finite (j : ℕ) :
    IsFiniteLength R (F.obj ((ProjectiveResolution.self U).complex.X j)) := by
  cases j with
  | zero =>
    change IsFiniteLength R (F.obj U)
    exact termIso.toLinearEquiv.symm.isFiniteLength finiteLength_X
  | succ j =>
    have hz := F.map_isZero (regular_support (j + 1) (Nat.succ_le_succ (Nat.zero_le j)))
    letI : Subsingleton (F.obj ((ProjectiveResolution.self U).complex.X (j + 1))) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    exact IsFiniteLength.of_subsingleton

private def regularDataSecond (c : ℕ) (hc : 1 ≤ c) : FiniteTorData R X U :=
  FiniteTorData.ofResolution R X (ProjectiveResolution.self U) c
    (fun j hj => regular_support j (hc.trans hj))
    (fun j _hj => regular_tensor_finite j)

private def leftData : FiniteTorData R S.X₁ X :=
  FiniteTorData.symmetry R (regularDataSecond 1 (by decide))
private def middleData : FiniteTorData R S.X₂ X :=
  FiniteTorData.symmetry R (regularDataSecond 3 (by decide))
private def rightData : FiniteTorData R S.X₃ X :=
  FiniteTorData.symmetry R quotientDataSecond

private def fromEndpoints : FiniteTorData R S.X₂ X :=
  FiniteTorData.ofExactMiddle R X shortExact leftData rightData
private def fromMiddleRight : FiniteTorData R S.X₁ X :=
  FiniteTorData.ofExactLeft R X shortExact middleData rightData
private def fromLeftMiddle : FiniteTorData R S.X₃ X :=
  FiniteTorData.ofExactRight R X shortExact leftData middleData

example : S.ShortExact := shortExact
example : ¬ Nonempty S.Splitting := nonsplit
example : fromEndpoints.cutoff = 2 := by
  simp [fromEndpoints, leftData, rightData, regularDataSecond, quotientDataSecond]
example : fromMiddleRight.cutoff = 3 := by
  simp [fromMiddleRight, middleData, rightData, regularDataSecond, quotientDataSecond]
example : fromLeftMiddle.cutoff = 3 := by
  simp [fromLeftMiddle, leftData, middleData, regularDataSecond]

example : Module.length R (((Tor C 1).obj S.X₃).obj X) ≠ ⊤ :=
  FiniteTorData.length_ne_top_all R fromLeftMiddle 1
example : IsZero (((Tor C 3).obj S.X₁).obj X) :=
  fromMiddleRight.vanishes 3 (by
    simp [fromMiddleRight, middleData, rightData, regularDataSecond, quotientDataSecond])

example : torEulerCharacteristic R fromEndpoints =
    torEulerCharacteristic R leftData + torEulerCharacteristic R rightData :=
  FiniteTorData.euler_ofExactMiddle R X shortExact leftData rightData
example : torEulerCharacteristic R fromMiddleRight =
    torEulerCharacteristic R middleData - torEulerCharacteristic R rightData :=
  FiniteTorData.euler_ofExactLeft R X shortExact middleData rightData
example : torEulerCharacteristic R fromLeftMiddle =
    torEulerCharacteristic R middleData - torEulerCharacteristic R leftData :=
  FiniteTorData.euler_ofExactRight R X shortExact leftData middleData
example : torEulerCharacteristic R leftData - torEulerCharacteristic R middleData +
    torEulerCharacteristic R rightData = 0 :=
  FiniteTorData.euler_exact R X shortExact leftData middleData rightData

private theorem quotient_euler_zero : torEulerCharacteristic R rightData = 0 := by
  have he := FiniteTorData.euler_exact R X shortExact leftData middleData rightData
  have hi := torEulerCharacteristic_eq_of_data R leftData middleData
  change torEulerCharacteristic R leftData - torEulerCharacteristic R middleData +
    torEulerCharacteristic R rightData = 0 at he
  rw [hi] at he
  simpa only [sub_self, zero_add] using he

example : torEulerCharacteristic R fromLeftMiddle = 0 :=
  (torEulerCharacteristic_eq_of_data R fromLeftMiddle rightData).trans quotient_euler_zero

private def coefficientMap (r : R) : X ⟶ X := r • (𝟙 X)
private def coefficientTorMap (r : R) : T ⟶ T :=
  ((Tor C 1).map (coefficientMap r)).app N

private lemma coefficientTorMap_eq (r : R) : coefficientTorMap r = r • (𝟙 T) := by
  dsimp only [coefficientTorMap, coefficientMap]
  simp only [(Tor C 1).map_smul, (Tor C 1).map_id, NatTrans.app_smul, NatTrans.id_app]

private lemma coefficientTorMap_apply (r : R) (x : T) :
    (coefficientTorMap r).hom x = r • x := by
  rw [coefficientTorMap_eq, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply]

private lemma detector_coefficient (r : R) :
    detector.hom ((coefficientTorMap r).hom xi) = r • value := by
  rw [coefficientTorMap_apply, detector.hom.map_smul, detector_xi]

private abbrev xiTwo : T := (coefficientTorMap twoR).hom xi
private abbrev xiThree : T := (coefficientTorMap threeR).hom xi

private lemma detector_xiTwo : detector.hom xiTwo = four :=
  (detector_coefficient twoR).trans valueTwo
private lemma detector_xiThree : detector.hom xiThree = 0 :=
  (detector_coefficient threeR).trans valueThree
private lemma xiTwo_ne_zero : xiTwo ≠ 0 := by
  intro h
  exact four_ne_zero
    (detector_xiTwo.symm.trans ((congrArg detector.hom h).trans detector.hom.map_zero))
private lemma xiThree_zero : xiThree = 0 :=
  detector_injective (detector_xiThree.trans detector.hom.map_zero.symm)

private abbrev B₀ : C := ((Tor C 0).obj X).obj U
private def boundary : T ⟶ B₀ :=
  ModuleCat.UniverseTensor.nativeTorConnecting.{0, 0} R X S shortExact 0
private lemma middleTor_zero : IsZero (((Tor C 1).obj X).obj S.X₂) :=
  isZero_Tor_succ_of_projective C X U 0
private instance boundary_mono : Mono boundary :=
  ModuleCat.UniverseTensor.nativeTorConnecting_mono_of_isZero.{0, 0}
    R X S shortExact 0 middleTor_zero
private abbrev eta : B₀ := boundary.hom xi

private theorem eta_ne_zero : eta ≠ 0 := by
  intro h
  exact xi_ne_zero
    ((ModuleCat.UniverseTensor.nativeTorConnecting_apply_eq_zero_iff.{0, 0}
      R X S shortExact 0 middleTor_zero xi).mp h)

private def lowerCoefficientMap (r : R) : B₀ ⟶ B₀ :=
  ((Tor C 0).map (coefficientMap r)).app U

private lemma boundary_coefficient (r : R) :
    boundary.hom ((coefficientTorMap r).hom xi) = (lowerCoefficientMap r).hom eta :=
  ModuleCat.UniverseTensor.nativeTorConnecting_naturality_coefficient_apply.{0, 0}
    R (coefficientMap r) S shortExact 0 xi

example : detector.hom xi = op (2 : ZMod 6) := detector_xi
example : xi ≠ 0 := xi_ne_zero
example : detector.hom xiTwo = op (4 : ZMod 6) := detector_xiTwo
example : xiTwo ≠ 0 := xiTwo_ne_zero
example : xiThree = 0 := xiThree_zero
example : eta ≠ 0 := eta_ne_zero
example : (coefficientTorMap twoR) ≫ boundary = boundary ≫ lowerCoefficientMap twoR :=
  ModuleCat.UniverseTensor.nativeTorConnecting_naturality_coefficient.{0, 0}
    R (coefficientMap twoR) S shortExact 0
example : (coefficientTorMap threeR) ≫ boundary = boundary ≫ lowerCoefficientMap threeR :=
  ModuleCat.UniverseTensor.nativeTorConnecting_naturality_coefficient.{0, 0}
    R (coefficientMap threeR) S shortExact 0

example : (lowerCoefficientMap twoR).hom eta ≠ 0 := by
  exact (ModuleCat.UniverseTensor.nativeTorConnecting_coefficient_image_ne_zero_iff.{0, 0}
    R (coefficientMap twoR) S shortExact 0 middleTor_zero xi).mpr xiTwo_ne_zero
example : (lowerCoefficientMap threeR).hom eta = 0 := by
  rw [← boundary_coefficient, show (coefficientTorMap threeR).hom xi = 0 from xiThree_zero,
    boundary.hom.map_zero]

private abbrev T' : C := ((Tor C 1).obj N).obj X
private def symmetry : T ≅ T' :=
  ModuleCat.UniverseTensor.nativeTorSymmetry.{0, 0} R X N 1
private abbrev xi' : T' := symmetry.hom.hom xi
private def detector' : T' ⟶ X := symmetry.inv ≫ detector
private lemma symmetry_detector : symmetry.hom ≫ detector' = detector := by
  dsimp only [detector']
  simp only [Iso.hom_inv_id_assoc]
private lemma detector'_xi : detector'.hom xi' = value :=
  (congrArg (fun f : T ⟶ X => f.hom xi) symmetry_detector).trans detector_xi
private lemma xi'_ne_zero : xi' ≠ 0 := by
  intro h
  exact value_ne_zero
    (detector'_xi.symm.trans ((congrArg detector'.hom h).trans detector'.hom.map_zero))

private def coefficientTorMap' (r : R) : T' ⟶ T' :=
  ((Tor C 1).obj N).map (coefficientMap r)
private lemma symmetry_coefficient (r : R) :
    coefficientTorMap r ≫ symmetry.hom = symmetry.hom ≫ coefficientTorMap' r := by
  exact congrArg (fun a : (Tor C 1).obj X ⟶ (Tor C 1).flip.obj X => a.app N)
    ((ModuleCat.UniverseTensor.nativeTorSymmetryNatIso.{0, 0} R 1).hom.naturality
      (coefficientMap r))
private lemma coefficient_class' (r : R) :
    (coefficientTorMap' r).hom xi' = symmetry.hom.hom ((coefficientTorMap r).hom xi) :=
  (congrArg (fun f : T ⟶ T' => f.hom xi) (symmetry_coefficient r)).symm
private lemma detector'_coefficient (r : R) :
    detector'.hom ((coefficientTorMap' r).hom xi') = r • value := by
  rw [coefficient_class']
  exact (congrArg (fun f : T ⟶ X => f.hom ((coefficientTorMap r).hom xi))
    symmetry_detector).trans (detector_coefficient r)

private abbrev xiTwo' : T' := (coefficientTorMap' twoR).hom xi'
private abbrev xiThree' : T' := (coefficientTorMap' threeR).hom xi'
private lemma detector'_xiTwo : detector'.hom xiTwo' = four :=
  (detector'_coefficient twoR).trans valueTwo
private lemma xiTwo'_ne_zero : xiTwo' ≠ 0 := by
  intro h
  exact four_ne_zero
    (detector'_xiTwo.symm.trans ((congrArg detector'.hom h).trans detector'.hom.map_zero))
private lemma xiThree'_zero : xiThree' = 0 := by
  rw [show xiThree' = symmetry.hom.hom xiThree from coefficient_class' threeR,
    xiThree_zero, symmetry.hom.hom.map_zero]

private abbrev B₀' : C := ((Tor C 0).obj U).obj X
private def boundary' : T' ⟶ B₀' :=
  ModuleCat.UniverseTensor.nativeTorConnectingFirst.{0, 0} R X S shortExact 0
private lemma middleTor'_zero : IsZero (((Tor C 1).obj S.X₂).obj X) :=
  IsZero.of_iso middleTor_zero
    (ModuleCat.UniverseTensor.nativeTorSymmetry.{0, 0} R U X 1)
private instance boundary'_mono : Mono boundary' :=
  ModuleCat.UniverseTensor.nativeTorConnectingFirst_mono_of_isZero.{0, 0}
    R X S shortExact 0 middleTor'_zero
private abbrev eta' : B₀' := boundary'.hom xi'
private lemma eta'_ne_zero : eta' ≠ 0 := by
  intro h
  exact xi'_ne_zero
    ((ModuleCat.UniverseTensor.nativeTorConnectingFirst_apply_eq_zero_iff.{0, 0}
      R X S shortExact 0 middleTor'_zero xi').mp h)
private def lowerCoefficientMap' (r : R) : B₀' ⟶ B₀' :=
  ((Tor C 0).obj U).map (coefficientMap r)
private lemma boundary_coefficient' (r : R) :
    boundary'.hom ((coefficientTorMap' r).hom xi') = (lowerCoefficientMap' r).hom eta' :=
  ModuleCat.UniverseTensor.nativeTorConnectingFirst_naturality_coefficient_apply.{0, 0}
    R (coefficientMap r) S shortExact 0 xi'

example : detector'.hom xi' = op (2 : ZMod 6) := detector'_xi
example : xi' ≠ 0 := xi'_ne_zero
example : detector'.hom xiTwo' = op (4 : ZMod 6) := detector'_xiTwo
example : xiTwo' ≠ 0 := xiTwo'_ne_zero
example : xiThree' = 0 := xiThree'_zero
example : eta' ≠ 0 := eta'_ne_zero
example : coefficientTorMap' twoR ≫ boundary' = boundary' ≫ lowerCoefficientMap' twoR :=
  ModuleCat.UniverseTensor.nativeTorConnectingFirst_naturality_coefficient.{0, 0}
    R (coefficientMap twoR) S shortExact 0
example : coefficientTorMap' threeR ≫ boundary' = boundary' ≫ lowerCoefficientMap' threeR :=
  ModuleCat.UniverseTensor.nativeTorConnectingFirst_naturality_coefficient.{0, 0}
    R (coefficientMap threeR) S shortExact 0
example : (lowerCoefficientMap' twoR).hom eta' ≠ 0 :=
  (ModuleCat.UniverseTensor.nativeTorConnectingFirst_coefficient_image_ne_zero_iff.{0, 0}
    R (coefficientMap twoR) S shortExact 0 middleTor'_zero xi').mpr xiTwo'_ne_zero
example : (lowerCoefficientMap' threeR).hom eta' = 0 := by
  rw [← boundary_coefficient',
    show (coefficientTorMap' threeR).hom xi' = 0 from xiThree'_zero,
    boundary'.hom.map_zero]

example : (ModuleCat.UniverseTensor.nativeTorLongExactWindow.{0, 0}
    R X S shortExact 0).Exact :=
  ModuleCat.UniverseTensor.nativeTorLongExactWindow_exact.{0, 0} R X S shortExact 0
example : (ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{0, 0}
    R X S shortExact 0).Exact :=
  ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{0, 0} R X S shortExact 0
example : Epi (((Tor C 0).obj X).map S.g) :=
  ModuleCat.UniverseTensor.nativeTor_epi_zero.{0, 0} R X S shortExact
example : Epi (((Tor C 0).map S.g).app X) :=
  ModuleCat.UniverseTensor.nativeTor_epi_zero_first.{0, 0} R X S shortExact

example : ¬ Module.Flat R X := by
  intro h
  letI : Module.Flat R X := h
  letI : Subsingleton T := ModuleCat.isZero_iff_subsingleton.mp
    (ModuleCat.UniverseTensor.nativeTor_isZero_succ_of_flat_left.{0, 0} R X N 0)
  exact xi_ne_zero (Subsingleton.elim xi 0)
example : ¬ Module.Flat R N := by
  intro h
  letI : Module.Flat R N := h
  letI : Subsingleton T := ModuleCat.isZero_iff_subsingleton.mp
    (ModuleCat.UniverseTensor.nativeTor_isZero_succ_of_flat_right.{0, 0} R X N 0)
  exact xi_ne_zero (Subsingleton.elim xi 0)

end FiniteTorExactNonsplitIntegerTests
