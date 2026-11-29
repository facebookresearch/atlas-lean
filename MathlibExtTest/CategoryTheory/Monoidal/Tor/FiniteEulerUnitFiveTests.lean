/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerIso
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerConstruction
import MathlibExt.CategoryTheory.Monoidal.TorLinearity
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
public meta import Lean.Elab.Tactic.Omega

/-!
# Unit-five coefficient action on a resolution-built Tor class

The coefficient is ZMod 6ᵐᵒᵖ over ℤᵐᵒᵖ, and the second module is the lifted regular module.
A literal unit tensor in its trivial projective resolution gives a native cycle and then a
Tor₀ class. Its detector value is one, and the actual coefficient map five changes it to five.
The map is a nonidentity involutive module isomorphism, since 5²=1 modulo six.

Finite Tor data are earned from the bounded resolution and its finite coefficient tensor.
The Euler characteristic is positive and is unchanged under the coefficient isomorphism and
canonical Tor symmetry. No Tor point is selected by inverting a desired detector value.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteEulerUnitFiveTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev cast : R →+* A := (Int.castRingHom (ZMod 6)).op
private instance : Algebra R A := cast.toAlgebra
private instance : Module R A := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev M : C := ModuleCat.of R A
local instance : Module R M := M.isModule
private abbrev regular : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev P : ProjectiveResolution regular := ProjectiveResolution.self regular
private abbrev F : C ⥤ C := (tensoringLeft C).obj M
private abbrev L : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev oneM : M := op (1 : ZMod 6)
private abbrev oneRegular : regular := ULift.up (op (1 : ℤ))
private abbrev unitTensor : L.X 0 := oneM ⊗ₜ[R] oneRegular
private abbrev five : M ⟶ M := (op (5 : ℤ) : R) • (𝟙 M)

private lemma five_value : five.hom oneM = op (5 : ZMod 6) := rfl
private lemma five_comp : five ≫ five = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change cast (op (5 : ℤ)) * (cast (op (5 : ℤ)) * x) = x
  have h : cast (op (5 : ℤ)) * cast (op (5 : ℤ)) = 1 := by decide
  rw [← mul_assoc, h, one_mul]
private def fiveIso : M ≅ M :=
  { hom := five
    inv := five
    hom_inv_id := five_comp
    inv_hom_id := five_comp }

private def regularIso : regular ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def termIso : F.obj regular ≅ M :=
  F.mapIso regularIso ≪≫ (TensorProduct.rid R A).toModuleIso
private lemma tensor_unit_value : termIso.hom.hom unitTensor = oneM := by
  change TensorProduct.rid R A
    (TensorProduct.map LinearMap.id
      (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (oneM ⊗ₜ[R] oneRegular)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  exact one_smul R oneM

private theorem support (j : ℕ) (hj : 1 ≤ j) : IsZero (P.complex.X j) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 regular j (by omega)
private lemma incoming_zero : (L.sc 0).f = 0 := by
  change L.d ((ComplexShape.down ℕ).prev 0) 0 = 0
  rw [(ComplexShape.down ℕ).prev_eq' (by rfl)]
  have hz : IsZero (L.X 1) := F.map_isZero (support 1 (by decide))
  exact hz.eq_of_src _ _
private lemma outgoing_zero : (L.sc 0).g = 0 :=
  L.shape 0 ((ComplexShape.down ℕ).next 0) (by simp [ComplexShape.down_Rel])

private abbrev cycleMap : L.X 0 ⟶ (L.sc 0).cycles :=
  (L.sc 0).liftCycles (𝟙 (L.X 0)) ((Category.id_comp _).trans outgoing_zero)
private abbrev resolutionClass : L.homology 0 :=
  (L.sc 0).homologyπ.hom (cycleMap.hom unitTensor)
private def resolutionIso : L.homology 0 ≅ F.obj regular :=
  (ShortComplex.LeftHomologyData.ofZeros (L.sc 0) incoming_zero outgoing_zero).homologyIso

private lemma resolutionClass_value : resolutionIso.hom.hom resolutionClass = unitTensor := by
  let h := ShortComplex.LeftHomologyData.ofZeros (L.sc 0) incoming_zero outgoing_zero
  have hπ : (L.sc 0).homologyπ ≫ resolutionIso.hom = (L.sc 0).iCycles :=
    h.homologyπ_comp_homologyIso_hom.trans h.cyclesIso_hom_comp_i
  have hc : cycleMap ≫ (L.sc 0).homologyπ ≫ resolutionIso.hom = 𝟙 (L.X 0) :=
    (congrArg (fun f => cycleMap ≫ f) hπ).trans
      ((L.sc 0).liftCycles_i (𝟙 (L.X 0)) ((Category.id_comp _).trans outgoing_zero))
  exact congrArg (fun f : L.X 0 ⟶ L.X 0 => f.hom unitTensor) hc

private abbrev T : C := ((Tor C 0).obj M).obj regular
private abbrev comparison : T ≅ L.homology 0 := P.isoLeftDerivedObj F 0
private abbrev torClass : T := comparison.inv.hom resolutionClass
private abbrev detector : T ⟶ M := comparison.hom ≫ resolutionIso.hom ≫ termIso.hom

private lemma torClass_value : detector.hom torClass = oneM := by
  have h : comparison.inv ≫ detector = resolutionIso.hom ≫ termIso.hom :=
    comparison.inv_hom_id_assoc _
  have hv := congrArg (fun f : L.homology 0 ⟶ M => f.hom resolutionClass) h
  exact hv.trans ((congrArg termIso.hom.hom resolutionClass_value).trans tensor_unit_value)

private abbrev torFive : T ⟶ T := ((Tor C 0).map five).app regular
private lemma torFive_value : detector.hom (torFive.hom torClass) = op (5 : ZMod 6) := by
  have hm := (CategoryTheory.torFirstMapLinear C R regular 0).map_smul
    (op (5 : ℤ) : R) (𝟙 M)
  have hId : ((Tor C 0).map (𝟙 M)).app regular = 𝟙 T :=
    congrArg (fun e : (Tor C 0).obj M ⟶ (Tor C 0).obj M => e.app regular)
      ((Tor C 0).map_id M)
  have ht : torFive = (op (5 : ℤ) : R) • (𝟙 T) :=
    hm.trans (congrArg (fun e : T ⟶ T => (op (5 : ℤ) : R) • e) hId)
  rw [ht, ModuleCat.hom_smul, LinearMap.smul_apply]
  change detector.hom ((op (5 : ℤ) : R) • torClass) = _
  rw [detector.hom.map_smul, torClass_value]
  exact five_value

private theorem coefficient_finiteLength : IsFiniteLength R M := by
  let : Finite M :=
    Finite.of_injective (fun x : M => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R M, isArtinian_of_finite (R := R) (M := M)⟩
private theorem termFinite (j : ℕ) (hj : j < 1) : IsFiniteLength R (F.obj (P.complex.X j)) := by
  have h : j = 0 := by omega
  subst j
  exact termIso.symm.toLinearEquiv.isFiniteLength coefficient_finiteLength
private abbrev data := FiniteTorData.ofResolution R M P 1 support termFinite
private abbrev copied : C := ModuleCat.of R (ULift.{0} A)
private def copyIso : M ≅ copied :=
  (ULift.moduleEquiv : ULift.{0} A ≃ₗ[R] A).symm.toModuleIso
private def movedIso : M ≅ copied := fiveIso ≪≫ copyIso
private abbrev changed := FiniteTorData.mapIso R data movedIso (Iso.refl regular)
private abbrev reversed := FiniteTorData.symmetry R data

private lemma euler_value : torEulerCharacteristic R data = (Module.length R M).toNat := by
  have h := FiniteTorData.euler_eq_tensorHomology R M P 1 support termFinite
  have hl : Module.length R (L.homology 0) = Module.length R M :=
    (resolutionIso ≪≫ termIso).toLinearEquiv.length_eq
  exact h.trans (by simp [Finset.sum_range_succ, hl])

example : five.hom oneM = op (5 : ZMod 6) := five_value
example : five ≠ 𝟙 M := by
  intro h
  have hv := congrArg (fun f : M ⟶ M => f.hom oneM) h
  exact (by decide : op (5 : ZMod 6) ≠ oneM) (five_value.symm.trans hv)
example : detector.hom torClass = oneM := torClass_value
example : detector.hom (torFive.hom torClass) = op (5 : ZMod 6) := torFive_value
example : torFive ≠ 𝟙 T := by
  intro h
  have hv := congrArg (fun f : T ⟶ T => detector.hom (f.hom torClass)) h
  exact (by decide : op (5 : ZMod 6) ≠ oneM)
    (torFive_value.symm.trans (hv.trans torClass_value))
example : movedIso.hom.hom oneM = ULift.up (op (5 : ZMod 6)) := by
  change ULift.up (five.hom oneM) = _
  exact congrArg ULift.up five_value
example : torEulerCharacteristic R data = torEulerCharacteristic R changed :=
  FiniteTorData.euler_mapIso R data movedIso (Iso.refl regular)
example : torEulerCharacteristic R data = torEulerCharacteristic R reversed :=
  FiniteTorData.euler_symmetry R data
example : torEulerCharacteristic R changed = (Module.length R M).toNat :=
  (FiniteTorData.euler_mapIso R data movedIso (Iso.refl regular)).symm.trans euler_value
example : 0 < torEulerCharacteristic R reversed := by
  have : Nontrivial M := nontrivial_of_ne oneM 0 (by decide : oneM ≠ 0)
  have hp : 0 < (Module.length R M).toNat :=
    ENat.toNat_pos (Module.length_pos.ne') (Module.length_ne_top_iff.mpr coefficient_finiteLength)
  rw [← FiniteTorData.euler_symmetry R data, euler_value]
  exact_mod_cast hp
example : ¬ Module.Flat R M := by
  intro h
  let : Module.Flat R M := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneM = 0 := by decide
  have hm : oneM = 0 := Module.Flat.isSMulRegular_of_isRegular (M := M) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneM ≠ 0) hm

end FiniteEulerUnitFiveTests
