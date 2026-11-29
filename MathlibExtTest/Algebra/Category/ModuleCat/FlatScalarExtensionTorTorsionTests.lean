/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.NativeTorLinearity
import MathlibExt.Algebra.Category.ModuleCat.FlatScalarExtensionTorNaturality
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Algebra.Ring.Prod
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flat scalar extension with a nonflat torsion coefficient

The diagonal map R → R × R for R = ℤᵐᵒᵖ is a free scalar extension. The coefficient is
ULift²(ZMod 6)ᵐᵒᵖ, acted on through the first projection. Its restricted R-module is nonflat.
The regular resolution of the quotient by two constructs a genuine first Tor class detected
by three modulo six. Coefficient maps two and three are nonzero; two kills the class and three
preserves it.

The flat scalar-extension comparison proves that the corresponding first Tor object over
R × R is nontrivial. Its forward and inverse coefficient-natural squares consume those
actual coefficient maps. No source point is chosen through the comparison's inverse, and no
numerical coordinate for a separately constructed left-hand Tor class is asserted.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped ModuleCat.UniverseTensor TensorProduct ChangeOfRings ZeroObject

namespace MathlibExtTest.FlatScalarTorTorsion

private abbrev R := ℤᵐᵒᵖ
private abbrev S := R × R
private abbrev C := ModuleCat.{2} R
private abbrev D := ModuleCat.{2} S
private abbrev f : R →+* S := (RingHom.id R).prod (RingHom.id R)
private instance : Algebra R S := f.toAlgebra
private instance : Module R S := Algebra.toModule
private instance : Module.Free R S :=
  Module.Free.of_basis ((Module.Basis.singleton Unit R).prod (Module.Basis.singleton Unit R))
private instance : Module.Flat R S := inferInstance
private abbrev N : D :=
  let σ : S →+* (ZMod 6)ᵐᵒᵖ :=
    (Int.castRingHom (ZMod 6)).op.comp (RingHom.fst R R)
  letI : Module S (ULift.{2} (ZMod 6)ᵐᵒᵖ) := Module.compHom _ σ
  ModuleCat.of S (ULift.{2} (ZMod 6)ᵐᵒᵖ)
local instance : Module S N := N.isModule
private instance : Module R N := ModuleCat.TensorRestriction.restrictModule R S N
private instance : IsScalarTower R S N := ModuleCat.TensorRestriction.restrictTower R S N
private instance : SMulCommClass R S N := ModuleCat.TensorRestriction.restrictCommute R S N
private abbrev H : D ⥤ C := ModuleCat.restrictScalars f
private abbrev X : C := H.obj N

local instance : Module R X := X.isModule
private abbrev U : C := ModuleCat.RegularElement.rightRegular.{0, 2} ℤ
private abbrev Y : C := ModuleCat.RegularElement.quotient.{0, 2} ℤ 2

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def P : ProjectiveResolution Y :=
  ModuleCat.RegularElement.projectiveResolution.{0, 2} ℤ 2 twoRegular

private abbrev F : C ⥤ C := (tensoringLeft C).obj X
private abbrev K : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev T : C := ((Tor C 1).obj X).obj Y
private def oneU : U := ULift.up (1 : R)
private def three : X := ULift.up (op (3 : ZMod 6))
private def unitIso : K.X 1 ≅ X := ρ_ X
private def tau : K.X 1 := unitIso.inv.hom three

private lemma twoThree : (op (2 : ℤ) : R) • three = 0 := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  decide

private lemma threeThree : (op (3 : ℤ) : R) • three = three := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  decide

private lemma three_ne_zero : three ≠ 0 := by
  intro h
  have hz := congrArg (fun x : X => x.down.unop) h
  exact (by decide : (3 : ZMod 6) ≠ 0) hz

private lemma resolving_d : P.complex.d 1 0 = (op (2 : ℤ) : R) • (𝟙 U) := by
  change ModuleCat.RegularElement.leftMultiplication.{0, 2} ℤ 2 =
    (op (2 : ℤ) : R) • (𝟙 U)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * op (2 : ℤ) = op (2 : ℤ) * x.down
  exact mul_comm _ _

private lemma tensor_d : K.d 1 0 = (op (2 : ℤ) : R) • (𝟙 (K.X 1)) := by
  have hd := congrArg (fun f : U ⟶ U => F.map f) resolving_d
  have hs := CategoryTheory.Functor.map_smul F (op (2 : ℤ)) (𝟙 U)
  have hi := CategoryTheory.Functor.map_id F U
  exact hd.trans (hs.trans (congrArg (fun f : F.obj U ⟶ F.obj U =>
    (op (2 : ℤ) : R) • f) hi))

private lemma tau_cycle : (K.d 1 0).hom tau = 0 := by
  let u : X →ₗ[R] K.X 1 := unitIso.inv.hom
  have h : (K.d 1 0).hom tau = (op (2 : ℤ) : R) • u three :=
    congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom tau) tensor_d
  exact h.trans ((u.map_smul (op (2 : ℤ)) three).symm.trans
    ((congrArg u twoThree).trans u.map_zero))

private def representative : U ⟶ K.X 1 := ModuleCat.ofHom
  ((LinearMap.toSpanSingleton R (K.X 1) tau).comp
    (ULift.moduleEquiv : U ≃ₗ[R] R).toLinearMap)

private lemma representative_one : representative.hom oneU = tau := by
  change (1 : R) • tau = tau
  exact one_smul R tau

private lemma representative_closed : representative ≫ K.d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (K.d 1 0).hom (x.down • tau) = 0
  rw [map_smul, tau_cycle, smul_zero]

private def cycleLift : U ⟶ K.cycles 1 :=
  K.liftCycles representative 0 (ChainComplex.next_nat_succ 0) representative_closed

private lemma higher_d_zero : K.d 2 1 = 0 := by
  have h : IsZero (K.X 2) :=
    F.map_isZero (ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 2}
      ℤ 2 twoRegular 2 (by decide))
  exact h.eq_of_src _ _

private def cyclesIso : K.cycles 1 ≅ K.homology 1 :=
  K.isoHomologyπ 2 1 (ChainComplex.prev ℕ 1) higher_d_zero

private def comparison : T ≅ K.homology 1 := P.isoLeftDerivedObj F 1
private def classMap : U ⟶ T := cycleLift ≫ cyclesIso.hom ≫ comparison.inv
private def detector : T ⟶ X :=
  comparison.hom ≫ cyclesIso.inv ≫ K.iCycles 1 ≫ unitIso.hom
private def xi : T := classMap.hom oneU

private lemma classMap_detector : classMap ≫ detector = representative ≫ unitIso.hom := by
  dsimp only [classMap, detector]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  simpa only [cycleLift, Category.assoc] using
    congrArg (fun f : U ⟶ K.X 1 => f ≫ unitIso.hom)
      (K.liftCycles_i representative 0 (ChainComplex.next_nat_succ 0) representative_closed)

private lemma detector_xi : detector.hom xi = three := by
  have h := congrArg (fun f : U ⟶ X => f.hom oneU) classMap_detector
  have hu := congrArg (fun f : X ⟶ X => f.hom three) unitIso.inv_hom_id
  exact h.trans ((congrArg unitIso.hom.hom representative_one).trans hu)

private instance detector_mono : Mono detector := by
  dsimp only [detector]
  infer_instance

private lemma detector_injective : Function.Injective detector.hom :=
  (ModuleCat.mono_iff_injective detector).mp inferInstance

private lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  have hx : detector.hom xi = 0 := (congrArg detector.hom h).trans detector.hom.map_zero
  exact three_ne_zero (detector_xi.symm.trans hx)

private def coefficient (r : R) : X ⟶ X := r • (𝟙 X)
private def torCoefficient (r : R) : T ⟶ T :=
  ModuleCat.UniverseTensor.nativeTorFirstMapLinear R Y 1 (coefficient r)

private lemma torCoefficient_eq_smul (r : R) : torCoefficient r = r • (𝟙 T) := by
  change ((Tor C 1).map (r • (𝟙 X))).app Y = r • (𝟙 T)
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id,
    NatTrans.app_smul, NatTrans.id_app]

private lemma detector_coefficient (r : R) :
    detector.hom ((torCoefficient r).hom xi) = r • three := by
  have hm : (torCoefficient r).hom xi = r • xi :=
    congrArg (fun f : T ⟶ T => f.hom xi) (torCoefficient_eq_smul r)
  exact (congrArg detector.hom hm).trans
    ((detector.hom.map_smul r xi).trans (congrArg (fun x : X => r • x) detector_xi))

example : xi ≠ 0 := xi_ne_zero
example : detector.hom xi = ULift.up (op (3 : ZMod 6)) := detector_xi

example : (torCoefficient (op (2 : ℤ))).hom xi = 0 := by
  apply detector_injective
  exact (detector_coefficient (op (2 : ℤ))).trans
    (twoThree.trans detector.hom.map_zero.symm)

example : (torCoefficient (op (3 : ℤ))).hom xi = xi := by
  apply detector_injective
  exact (detector_coefficient (op (3 : ℤ))).trans (threeThree.trans detector_xi.symm)

example : (coefficient (op (2 : ℤ))).hom (ULift.up (op (1 : ZMod 6))) ≠ 0 := by
  intro h
  have hz := congrArg (fun x : X => x.down.unop) h
  exact (by decide : (2 : ZMod 6) ≠ 0) hz

example : (coefficient (op (3 : ℤ))).hom (ULift.up (op (1 : ZMod 6))) ≠ 0 := by
  intro h
  have hz := congrArg (fun x : X => x.down.unop) h
  exact (by decide : (3 : ZMod 6) ≠ 0) hz

example : ¬Module.Flat R X := by
  intro hflat
  letI : Module R X := X.isModule
  letI : Module.Flat R X := hflat
  let a : X := ULift.up (op (1 : ZMod 6))
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by
    intro h
    have hz := congrArg MulOpposite.unop h
    exact (by decide : (6 : ℤ) ≠ 0) hz)
  have hzero : (op (6 : ℤ) : R) • a = 0 := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    decide
  have hz := (Module.Flat.isSMulRegular_of_isRegular (M := X) hr)
    (hzero.trans (smul_zero (op (6 : ℤ))).symm)
  have hv := congrArg (fun x : X => x.down.unop) hz
  exact (by decide : (1 : ZMod 6) ≠ 0) hv

example : (Tor C 1).Additive := inferInstance
example : (Tor C 1).Linear R := inferInstance
example : ((Tor C 1).obj X).Additive := inferInstance
example : ((Tor C 1).obj X).Linear R := inferInstance
example : (F.leftDerived 1).Linear R := inferInstance
example : (projectiveResolutions C).Linear R := inferInstance

private abbrev extension : C ⥤ D := ModuleCat.extendScalars f
private abbrev TS : D := ((Tor D 1).obj N).obj (extension.obj Y)
private abbrev cancellation : H.obj TS ≅ T :=
  ModuleCat.UniverseTensor.flatScalarExtensionTorCancellationIso.{0,0,2} R S N Y 1

private def sourceCoefficient (r : R) : N ⟶ N := f r • (𝟙 N)
private def sourceTorCoefficient (r : R) : TS ⟶ TS :=
  ((Tor D 1).map (sourceCoefficient r)).app (extension.obj Y)

private lemma restrictedCoefficient (r : R) : H.map (sourceCoefficient r) = coefficient r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private instance : Nontrivial T := ⟨⟨xi, 0, xi_ne_zero⟩⟩

example : Module.Flat R S := inferInstance

example : Nontrivial TS := cancellation.toLinearEquiv.toEquiv.nontrivial

open ModuleCat.UniverseTensor in
example : H.map (sourceTorCoefficient (op (2 : ℤ))) ≫ cancellation.hom =
    cancellation.hom ≫ torCoefficient (op (2 : ℤ)) := by
  simpa only [H, sourceTorCoefficient, cancellation, restrictedCoefficient, torCoefficient] using!
    (flatScalarExtensionTorCancellationIso_hom_naturality_coefficient.{0,0,2}
      R S (sourceCoefficient (op (2 : ℤ))) Y 1)

open ModuleCat.UniverseTensor in
example : torCoefficient (op (3 : ℤ)) ≫ cancellation.inv =
    cancellation.inv ≫ H.map (sourceTorCoefficient (op (3 : ℤ))) := by
  simpa only [H, sourceTorCoefficient, cancellation, restrictedCoefficient, torCoefficient] using!
    (flatScalarExtensionTorCancellationIso_inv_naturality_coefficient.{0,0,2}
      R S (sourceCoefficient (op (3 : ℤ))) Y 1)

example : sourceCoefficient (op (2 : ℤ)) ≠ 0 := by
  intro h
  have hv := congrArg (fun g : N ⟶ N => g.hom (ULift.up (op (1 : ZMod 6)))) h
  have hz := congrArg (fun x : N => x.down.unop) hv
  exact (by decide : (2 : ZMod 6) ≠ 0) hz

example : sourceCoefficient (op (3 : ℤ)) ≠ 0 := by
  intro h
  have hv := congrArg (fun g : N ⟶ N => g.hom (ULift.up (op (1 : ZMod 6)))) h
  have hz := congrArg (fun x : N => x.down.unop) hv
  exact (by decide : (3 : ZMod 6) ≠ 0) hz

private abbrev oneN : N := ULift.up (op (1 : ZMod 6))
private abbrev rawCancellation :=
  ModuleCat.UniverseTensor.scalarTensorCancellationIso.{0,0,2} R S f N U
private abbrev rawInput : H.obj (MonoidalCategory.tensorObj N (extension.obj U)) :=
  oneN ⊗ₜ[S] (f (op (2 : ℤ)) ⊗ₜ[R,f] oneU)

private lemma rawCancellation_value : rawCancellation.hom.hom rawInput =
    (f (op (2 : ℤ)) • oneN) ⊗ₜ[R] oneU := by
  simpa only [rawCancellation, rawInput,
    ModuleCat.UniverseTensor.scalarTensorCancellationIso] using!
      (ModuleCat.TensorRestriction.cancellationLinearEquiv_tmul
        R S N U oneN (f (op (2 : ℤ))) oneU)

example : (unitIso.hom.hom (rawCancellation.hom.hom rawInput)).down.unop = (2 : ZMod 6) := by
  rw [rawCancellation_value]
  have h := ModuleCat.UniverseTensor.rightUnitor_tmul X (f (op (2 : ℤ)) • oneN) oneU
  have hv := congrArg (fun x : X => x.down.unop) h
  simpa only [unitIso, oneU, ULift.down_up, one_smul] using! hv

example : rawCancellation.inv.hom (oneN ⊗ₜ[R] oneU) =
    oneN ⊗ₜ[S] ((1 : S) ⊗ₜ[R,f] oneU) := by
  simpa only [rawCancellation, ModuleCat.UniverseTensor.scalarTensorCancellationIso] using!
    (ModuleCat.TensorRestriction.cancellationLinearEquiv_symm_tmul R S N U oneN oneU)

end MathlibExtTest.FlatScalarTorTorsion
