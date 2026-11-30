/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerSplit
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerConstruction
import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerTerms
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Elab.Tactic.NormCast

/-!
# Split torsion coefficients with different finite Tor cutoffs

The endpoint coefficients are ZMod 6-op and ZMod 10-op over the opposite integer ring.
Their valid data use cutoffs one and three. The actual inclusion/projection splitting
constructs middle data at cutoff three, with positive additive Euler characteristic.

Literal first- and second-coordinate unit tensors in the regular module's native resolution
give cycles, homology classes and Tor classes detected as (1,0) and (0,1). The source points
are the actual splitting-map images before any homology comparison. The first coefficient
is nonflat; no finite-Tor outcome or detector preimage is supplied as a hypothesis.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct

namespace FiniteEulerIndependentCutoffsTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev B := (ZMod 10)ᵐᵒᵖ
private instance : Algebra R A := (Int.castRingHom (ZMod 6)).op.toAlgebra
private instance : Module R A := Algebra.toModule
private instance : Algebra R B := (Int.castRingHom (ZMod 10)).op.toAlgebra
private instance : Module R B := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev small : C := ModuleCat.of R A
private abbrev other : C := ModuleCat.of R B
private abbrev big : C := ModuleCat.of R (A × B)
private abbrev regular : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev oneSmall : small := op (1 : ZMod 6)
private abbrev oneOther : other := op (1 : ZMod 10)
private abbrev oneRegular : regular := ULift.up (op (1 : ℤ))

private def sequence : ShortComplex C :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl R A B))
    (ModuleCat.ofHom (LinearMap.snd R A B)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)
private def splitting : sequence.Splitting :=
  { r := ModuleCat.ofHom (LinearMap.fst R A B)
    s := ModuleCat.ofHom (LinearMap.inr R A B)
    f_r := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    s_g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (x.1 + 0, 0 + x.2) = x
      simp }

private theorem small_finiteLength : IsFiniteLength R small := by
  let : Finite small := Finite.of_injective (fun x : small => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R small, isArtinian_of_finite (R := R) (M := small)⟩
private theorem other_finiteLength : IsFiniteLength R other := by
  let : Finite other := Finite.of_injective (fun x : other => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R other, isArtinian_of_finite (R := R) (M := other)⟩

private abbrev P : ProjectiveResolution regular := ProjectiveResolution.self regular
private theorem support (j : ℕ) (hj : 1 ≤ j) : IsZero (P.complex.X j) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 regular j (by omega)
private def regularIso : regular ≅ ModuleCat.of R R :=
  (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso
private def tensorRegularIso (X : C) :
    ((tensoringLeft C).obj X).obj regular ≅ X :=
  ((tensoringLeft C).obj X).mapIso regularIso ≪≫ (TensorProduct.rid R X).toModuleIso
private theorem tensorFinite (X : C) (hX : IsFiniteLength R X) (j : ℕ) (hj : j < 1) :
    IsFiniteLength R (((tensoringLeft C).obj X).obj (P.complex.X j)) := by
  have he : j = 0 := by omega
  subst j
  exact (tensorRegularIso X).symm.toLinearEquiv.isFiniteLength hX
private def dataFor (X : C) (hX : IsFiniteLength R X) : FiniteTorData R X regular :=
  FiniteTorData.ofResolution R X P 1 support (tensorFinite X hX)
private lemma dataFor_euler (X : C) (hX : IsFiniteLength R X) :
    torEulerCharacteristic R (dataFor X hX) = (Module.length R X).toNat := by
  have h := FiniteTorData.euler_eq_tensorTerms R X P 1 support (tensorFinite X hX)
  have hl : Module.length R (((tensoringLeft C).obj X).obj (P.complex.X 0)) =
      Module.length R X := (tensorRegularIso X).toLinearEquiv.length_eq
  have ht := congrArg (fun x : ENat => (x.toNat : ℤ)) hl
  exact h.trans (by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      one_mul, zero_add] using! ht)

private abbrev smallData := dataFor small small_finiteLength
private abbrev otherDataOne := dataFor other other_finiteLength
private def otherData : FiniteTorData R other regular where
  cutoff := 3
  length_ne_top j _hj := FiniteTorData.length_ne_top_all R otherDataOne j
  vanishes j hj := otherDataOne.vanishes j ((by decide : otherDataOne.cutoff ≤ 3).trans hj)
private abbrev middleData := FiniteTorData.ofSplit R splitting regular smallData otherData

private lemma middle_euler : torEulerCharacteristic R middleData =
    torEulerCharacteristic R smallData + torEulerCharacteristic R otherData :=
  FiniteTorData.euler_ofSplit R splitting regular smallData otherData
private lemma middle_euler_positive : 0 < torEulerCharacteristic R middleData := by
  have hother : torEulerCharacteristic R otherData = (Module.length R other).toNat :=
    (torEulerCharacteristic_eq_of_data R otherData otherDataOne).trans
      (dataFor_euler other other_finiteLength)
  rw [middle_euler, dataFor_euler small small_finiteLength, hother]
  have : Nontrivial small := nontrivial_of_ne oneSmall 0 (by decide)
  have hn : 0 < (Module.length R small).toNat :=
    ENat.toNat_pos (Module.length_pos.ne') (Module.length_ne_top_iff.mpr small_finiteLength)
  have hp : 0 < ((Module.length R small).toNat : ℤ) := by exact_mod_cast hn
  have hq : 0 ≤ ((Module.length R other).toNat : ℤ) := Int.natCast_nonneg _
  omega

private abbrev F : C ⥤ C := (tensoringLeft C).obj big
private abbrev L : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private lemma incoming_zero : (L.sc 0).f = 0 := by
  change L.d ((ComplexShape.down ℕ).prev 0) 0 = 0
  rw [(ComplexShape.down ℕ).prev_eq' (by rfl)]
  have hz : IsZero (L.X 1) := F.map_isZero (support 1 (by decide))
  exact hz.eq_of_src _ _
private lemma outgoing_zero : (L.sc 0).g = 0 :=
  L.shape 0 ((ComplexShape.down ℕ).next 0) (by simp [ComplexShape.down_Rel])
private abbrev cycleMap : L.X 0 ⟶ (L.sc 0).cycles :=
  (L.sc 0).liftCycles (𝟙 (L.X 0)) ((Category.id_comp _).trans outgoing_zero)
private abbrev sourceTensor (x : big) : L.X 0 := x ⊗ₜ[R] oneRegular
private abbrev resolutionClass (x : big) : L.homology 0 :=
  (L.sc 0).homologyπ.hom (cycleMap.hom (sourceTensor x))
private def resolutionIso : L.homology 0 ≅ F.obj regular :=
  (ShortComplex.LeftHomologyData.ofZeros (L.sc 0) incoming_zero outgoing_zero).homologyIso
private lemma resolutionClass_value (x : big) :
    resolutionIso.hom.hom (resolutionClass x) = sourceTensor x := by
  let h := ShortComplex.LeftHomologyData.ofZeros (L.sc 0) incoming_zero outgoing_zero
  have hπ : (L.sc 0).homologyπ ≫ resolutionIso.hom = (L.sc 0).iCycles :=
    h.homologyπ_comp_homologyIso_hom.trans h.cyclesIso_hom_comp_i
  have hc : cycleMap ≫ (L.sc 0).homologyπ ≫ resolutionIso.hom = 𝟙 (L.X 0) :=
    (congrArg (fun f => cycleMap ≫ f) hπ).trans
      ((L.sc 0).liftCycles_i (𝟙 (L.X 0)) ((Category.id_comp _).trans outgoing_zero))
  exact congrArg (fun f : L.X 0 ⟶ L.X 0 => f.hom (sourceTensor x)) hc

private abbrev T : C := ((Tor C 0).obj big).obj regular
private abbrev comparison : T ≅ L.homology 0 := P.isoLeftDerivedObj F 0
private abbrev classOf (x : big) : T := comparison.inv.hom (resolutionClass x)
private abbrev detector : T ⟶ big :=
  comparison.hom ≫ resolutionIso.hom ≫ (tensorRegularIso big).hom
private lemma classOf_value (x : big) : detector.hom (classOf x) = x := by
  have h : comparison.inv ≫ detector = resolutionIso.hom ≫ (tensorRegularIso big).hom :=
    comparison.inv_hom_id_assoc _
  have hv := congrArg (fun f : L.homology 0 ⟶ big => f.hom (resolutionClass x)) h
  have ht : (tensorRegularIso big).hom.hom (sourceTensor x) = x := by
    change TensorProduct.rid R (A × B)
      (TensorProduct.map LinearMap.id
        (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap (x ⊗ₜ[R] oneRegular)) = x
    rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
    exact one_smul R x
  exact hv.trans ((congrArg (tensorRegularIso big).hom.hom (resolutionClass_value x)).trans ht)
private abbrev firstClass : T := classOf (sequence.f.hom oneSmall)
private abbrev lastClass : T := classOf (splitting.s.hom oneOther)

example : ¬ Module.Flat R small := by
  intro h
  let : Module.Flat R small := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneSmall = 0 := by decide
  have hm : oneSmall = 0 := Module.Flat.isSMulRegular_of_isRegular (M := small) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneSmall ≠ 0) hm
example : ¬ Function.Surjective sequence.f := by
  intro h
  obtain ⟨x, hx⟩ := h (0, oneOther)
  exact (by decide : oneOther ≠ 0) (congrArg Prod.snd hx).symm
example : smallData.cutoff = 1 := rfl
example : otherData.cutoff = 3 := rfl
example : middleData.cutoff = 3 := rfl
example : torEulerCharacteristic R middleData =
    torEulerCharacteristic R smallData + torEulerCharacteristic R otherData := middle_euler
example : 0 < torEulerCharacteristic R middleData := middle_euler_positive
example : detector.hom firstClass = (oneSmall, 0) := classOf_value _
example : detector.hom lastClass = (0, oneOther) := classOf_value _
example : firstClass ≠ 0 := by
  intro h
  have hv := congrArg detector.hom h
  exact (by decide : (oneSmall, (0 : other)) ≠ 0)
    ((classOf_value (sequence.f.hom oneSmall)).symm.trans (hv.trans detector.hom.map_zero))
example : lastClass ≠ 0 := by
  intro h
  have hv := congrArg detector.hom h
  exact (by decide : ((0 : small), oneOther) ≠ 0)
    ((classOf_value (splitting.s.hom oneOther)).symm.trans (hv.trans detector.hom.map_zero))

end FiniteEulerIndependentCutoffsTests
