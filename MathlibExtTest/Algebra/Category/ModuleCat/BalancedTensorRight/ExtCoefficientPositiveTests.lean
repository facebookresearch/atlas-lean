/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.BalancedTensorRight.ExtCoefficientMaps
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Instances.AddCircle.Real
meta import Mathlib.Tactic.NormNum

/-!
# Positive Ext coefficient precomposition over the integers

The integer module has a genuine injective resolution ℤ→ℝ→ℝ/ℤ. The native third-root
homomorphism ℤ/3→ℝ/ℤ forms a degree-one cochain before the derived coefficient map is used.
Its two projections from (ℤ/3)² distinguish the coefficient summands. No Ext result is an
input, and no inverse of the tested coefficient map chooses these cochains.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex MulOpposite
open ZeroObject
open ModuleCat.BalancedTensorRight

namespace MathlibExtTest.PositiveExtCoefficientPrecomposition

private abbrev C := ModuleCat.{0} ℤᵐᵒᵖ
private abbrev K := ModuleCat.{0} ℤ
private def integerOpposite : ℤᵐᵒᵖ ≃+* ℤ := (RingEquiv.toOpposite ℤ).symm
private def E : K ≌ C := ModuleCat.restrictScalarsEquivalenceOfRingEquiv integerOpposite
private abbrev U := E.functor
private instance : U.IsEquivalence := E.isEquivalence_functor
private instance : U.Additive := by
  change (ModuleCat.restrictScalars integerOpposite.toRingHom).Additive
  infer_instance
private abbrev Z : C := U.obj (ModuleCat.of ℤ ℤ)
private abbrev Q : C := U.obj (ModuleCat.of ℤ ℝ)
private abbrev T : C := U.obj (ModuleCat.of ℤ UnitAddCircle)
private abbrev B := ZMod 3
private abbrev B₂ := B × B

private instance : Module ℤᵐᵒᵖ B := Module.compHom B integerOpposite.toRingHom
private instance : SMulCommClass ℤ ℤᵐᵒᵖ B where
  smul_comm r s b := by
    change r • (s.unop • b) = s.unop • (r • b)
    exact smul_comm r s.unop b
private instance : SMulCommClass ℤ ℤᵐᵒᵖ B₂ := inferInstance
private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private instance : Module.Injective ℤ ℝ := (Module.Baer.of_divisible ℝ).injective
private instance : Module.Injective ℤ UnitAddCircle :=
  (Module.Baer.of_divisible UnitAddCircle).injective
private instance : Injective (ModuleCat.of ℤ ℝ) :=
  Module.injective_object_of_injective_module ℤ ℝ
private instance : Injective (ModuleCat.of ℤ UnitAddCircle) :=
  Module.injective_object_of_injective_module ℤ UnitAddCircle
private instance : Injective Q := (E.map_injective_iff (ModuleCat.of ℤ ℝ)).mpr inferInstance
private instance : Injective T :=
  (E.map_injective_iff (ModuleCat.of ℤ UnitAddCircle)).mpr inferInstance

private def realQuotient : ℝ →+ UnitAddCircle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
private def sourceInclusion : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℝ :=
  ModuleCat.ofHom (Int.castAddHom ℝ).toIntLinearMap
private def sourceQuotient : ModuleCat.of ℤ ℝ ⟶ ModuleCat.of ℤ UnitAddCircle :=
  ModuleCat.ofHom realQuotient.toIntLinearMap
private def integerRealSequence : ShortComplex K :=
  ShortComplex.mk sourceInclusion sourceQuotient (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    change ((n : ℝ) : UnitAddCircle) = 0
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨n, by simp only [zsmul_eq_mul, mul_one]⟩)

private theorem integerReal_shortExact : integerRealSequence.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change ((x : ℝ) : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = (x : ℝ)
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx
      refine ⟨n, ?_⟩
      simpa only [zsmul_eq_mul, mul_one] using hn
    · rintro ⟨n, rfl⟩
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
        ⟨n, by simp only [zsmul_eq_mul, mul_one]⟩
  · intro n m h
    change ((n : ℤ) : ℝ) = ((m : ℤ) : ℝ) at h
    exact Int.cast_injective h
  · intro x
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨r, hr⟩

private abbrev sequence := integerRealSequence.map U
private theorem sequence_shortExact : sequence.ShortExact := integerReal_shortExact.map_of_exact U

private def objects : ℕ → C
  | 0 => Q
  | 1 => T
  | _ + 2 => 0
private def differential : ∀ n, objects n ⟶ objects (n + 1)
  | 0 => sequence.g
  | 1 => 0
  | _ + 2 => 0
private def cocomplex : CochainComplex C ℕ :=
  CochainComplex.of objects differential (by
    intro n
    cases n with
    | zero => exact comp_zero
    | succ n => cases n <;> exact zero_comp)

private theorem cocomplex_d_zero_one : cocomplex.d 0 1 = sequence.g := by
  simp only [cocomplex, CochainComplex.of_d, differential]

private theorem positive_exact (n : ℕ) : cocomplex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' cocomplex n (n + 1) (n + 2) (by simp) (by simp)]
  cases n with
  | zero =>
    change (ShortComplex.mk sequence.g (0 : T ⟶ (0 : C)) _).Exact
    exact (ShortComplex.exact_iff_epi _ rfl).mpr sequence_shortExact.epi_g
  | succ n =>
    apply ShortComplex.exact_of_isZero_X₂
    change IsZero (0 : C)
    exact isZero_zero C

private def augmentation : (CochainComplex.single₀ C).obj Z ⟶ cocomplex :=
  (CochainComplex.fromSingle₀Equiv cocomplex Z).symm
    ⟨sequence.f, by change sequence.f ≫ sequence.g = 0; exact sequence.zero⟩

private theorem augmentation_f_zero : augmentation.f 0 = sequence.f := by
  unfold augmentation
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero sequence.f
    (by change sequence.f ≫ sequence.g = 0; exact sequence.zero)

private theorem augmentation_quasiIso : QuasiIso augmentation := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr
        ⟨sequence_shortExact.exact, sequence_shortExact.mono_f⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simpa only [Category.id_comp, Category.comp_id] using augmentation_f_zero.symm)
        (by simpa only [Category.id_comp, Category.comp_id] using cocomplex_d_zero_one.symm)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · exact positive_exact n
    · exact CochainComplex.exactAt_succ_single_obj _ _

private def resolution : InjectiveResolution Z where
  cocomplex := cocomplex
  ι := augmentation
  injective n := by
    rcases n with (_ | _ | n)
    · change Injective Q
      infer_instance
    · change Injective T
      infer_instance
    · change Injective (0 : C)
      infer_instance
  quasiIso := augmentation_quasiIso

private def thirdRoot : B →ₗ[ℤᵐᵒᵖ] T :=
  (U.map (ModuleCat.ofHom (X := ModuleCat.of ℤ B)
    (Y := ModuleCat.of ℤ UnitAddCircle)
    (ZMod.toAddCircle (N := 3)).toIntLinearMap)).hom

private theorem thirdRoot_one : thirdRoot (1 : B) ≠ 0 := by
  intro h
  have hz : (1 : B) = 0 := (ZMod.toAddCircle_eq_zero (N := 3)).mp h
  exact (by decide : (1 : B) ≠ 0) hz

private theorem killed_by_three (b : B) : (3 : ℤᵐᵒᵖ) • b = 0 := by
  change (3 : ℤ) • b = 0
  rw [zsmul_eq_mul]
  have h3 : (3 : B) = 0 := ZMod.natCast_self 3
  rw [Int.cast_ofNat, h3, zero_mul]

private theorem pair_killed_by_three (b : B₂) : (3 : ℤᵐᵒᵖ) • b = 0 :=
  Prod.ext (killed_by_three b.1) (killed_by_three b.2)

private theorem realHom_zero {V : Type} [AddCommGroup V] [Module ℤᵐᵒᵖ V]
    (hV : ∀ v : V, (3 : ℤᵐᵒᵖ) • v = 0) (f : V →ₗ[ℤᵐᵒᵖ] Q) : f = 0 := by
  apply LinearMap.ext
  intro v
  have h := f.map_smul (3 : ℤᵐᵒᵖ) v
  rw [hV v, f.map_zero] at h
  change (0 : ℝ) = (3 : ℤ) • (f v : ℝ) at h
  rw [zsmul_eq_mul, Int.cast_ofNat] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num : (3 : ℝ) ≠ 0)

section ComputedClasses

local instance moduleIntSMul (M : Type) [AddCommGroup M] [m : Module ℤ M] : SMul ℤ M :=
  m.toDistribMulAction.toDistribSMul.toSMul

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module ℤ V] [Module ℤ W] [Module ℤᵐᵒᵖ V] [Module ℤᵐᵒᵖ W]
  [SMulCommClass ℤ ℤᵐᵒᵖ V] [SMulCommClass ℤ ℤᵐᵒᵖ W]

private def homComplex (V : Type) [AddCommGroup V] [Module ℤ V] [Module ℤᵐᵒᵖ V]
    [SMulCommClass ℤ ℤᵐᵒᵖ V] : CochainComplex C ℕ :=
  ((homFunctor ℤ ℤ V).mapHomologicalComplex (ComplexShape.up ℕ)).obj resolution.cocomplex

private theorem hom_d_one_two : (homComplex V).d 1 2 = 0 := by
  change (homFunctor ℤ ℤ V).map (cocomplex.d 1 2) = 0
  have h : cocomplex.d 1 2 = 0 := by
    simp only [cocomplex, CochainComplex.of_d, differential]
  rw [h, Functor.map_zero]

private theorem hom_d_zero_one (hV : ∀ v : V, (3 : ℤᵐᵒᵖ) • v = 0) :
    (homComplex V).d 0 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = (0 : (homComplex V).X 0) :=
    realHom_zero hV (show V →ₗ[ℤᵐᵒᵖ] Q from a)
  exact (congrArg (fun z : (homComplex V).X 0 => ((homComplex V).d 0 1).hom z) ha).trans
    ((homComplex V).d 0 1).hom.map_zero

private def cochainUnit (g : V →ₗ[ℤᵐᵒᵖ] T) :
    ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ ⟶ (homComplex V).X 1 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤᵐᵒᵖ ((homComplex V).X 1)
    (show (homComplex V).X 1 from g))

private theorem cochainUnit_one (g : V →ₗ[ℤᵐᵒᵖ] T) :
    (cochainUnit g).hom (1 : ℤᵐᵒᵖ) = g :=
  LinearMap.toSpanSingleton_apply_one ℤᵐᵒᵖ ((homComplex V).X 1)
    (show (homComplex V).X 1 from g)

private theorem cochainUnit_closed (g : V →ₗ[ℤᵐᵒᵖ] T) :
    cochainUnit g ≫ (homComplex V).d 1 2 = 0 := by
  rw [hom_d_one_two (V := V), comp_zero]

private def rawCycle (g : V →ₗ[ℤᵐᵒᵖ] T) : (homComplex V).cycles 1 :=
  ((homComplex V).liftCycles (i := 1) (cochainUnit g) 2
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
    (cochainUnit_closed g)).hom (1 : ℤᵐᵒᵖ)

private theorem rawCycle_inclusion (g : V →ₗ[ℤᵐᵒᵖ] T) :
    ((homComplex V).iCycles 1).hom (rawCycle g) = g := by
  calc
    ((homComplex V).iCycles 1).hom (rawCycle g) =
        (((homComplex V).liftCycles (i := 1) (cochainUnit g) 2
          ((ComplexShape.up ℕ).next_eq'
            (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
          (cochainUnit_closed g) ≫ (homComplex V).iCycles 1).hom (1 : ℤᵐᵒᵖ)) := rfl
    _ = (cochainUnit g).hom (1 : ℤᵐᵒᵖ) :=
      ConcreteCategory.congr_hom
        ((homComplex V).liftCycles_i (i := 1) (cochainUnit g) 2
          ((ComplexShape.up ℕ).next_eq'
            (show (ComplexShape.up ℕ).Rel 1 2 from rfl)) (cochainUnit_closed g)) 1
    _ = g := cochainUnit_one g

private def rawClass (g : V →ₗ[ℤᵐᵒᵖ] T) : (homComplex V).homology 1 :=
  ((homComplex V).homologyπ 1).hom (rawCycle g)

private theorem rawClass_nonzero (hV : ∀ v : V, (3 : ℤᵐᵒᵖ) • v = 0)
    (g : V →ₗ[ℤᵐᵒᵖ] T) (hg : g ≠ 0) : rawClass g ≠ 0 := by
  intro hc
  let S := (homComplex V).sc 1
  have hp := ConcreteCategory.congr_hom S.homology_π_ι (rawCycle g)
  change S.homologyι.hom (rawClass g) = S.pOpcycles.hom
    (((homComplex V).iCycles 1).hom (rawCycle g)) at hp
  rw [rawCycle_inclusion (V := V), hc, S.homologyι.hom.map_zero] at hp
  have hq : S.pOpcycles.hom g = 0 := hp.symm
  obtain ⟨a, ha⟩ := (S.moduleCat_pOpcycles_eq_zero_iff g).mp hq
  have hf : S.f = 0 := by
    change (homComplex V).dTo 1 = 0
    rw [(homComplex V).dTo_eq (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      hom_d_zero_one (V := V) hV, comp_zero]
  rw [hf, ModuleCat.hom_zero, LinearMap.zero_apply] at ha
  exact hg ha.symm

private def positiveClass (g : V →ₗ[ℤᵐᵒᵖ] T) :
    (extFunctor ℤ ℤ V 1).obj Z :=
  (resolution.isoRightDerivedObj (homFunctor ℤ ℤ V) 1).inv.hom (rawClass g)

private theorem positiveClass_coordinate (g : V →ₗ[ℤᵐᵒᵖ] T) :
    (resolution.isoRightDerivedObj (homFunctor ℤ ℤ V) 1).hom.hom
      (positiveClass g) = rawClass g :=
  ConcreteCategory.congr_hom
    (resolution.isoRightDerivedObj (homFunctor ℤ ℤ V) 1).inv_hom_id (rawClass g)

private theorem positiveClass_nonzero (hV : ∀ v : V, (3 : ℤᵐᵒᵖ) • v = 0)
    (g : V →ₗ[ℤᵐᵒᵖ] T) (hg : g ≠ 0) : positiveClass g ≠ 0 := by
  intro h
  have hc := positiveClass_coordinate g
  rw [h, map_zero] at hc
  exact rawClass_nonzero hV g hg hc.symm

private theorem rawClass_zero : rawClass (0 : V →ₗ[ℤᵐᵒᵖ] T) = 0 := by
  have hc : rawCycle (0 : V →ₗ[ℤᵐᵒᵖ] T) = 0 := by
    apply (ModuleCat.mono_iff_injective ((homComplex V).iCycles 1)).mp inferInstance
    rw [rawCycle_inclusion (V := V), map_zero]
  change ((homComplex V).homologyπ 1).hom (rawCycle (0 : V →ₗ[ℤᵐᵒᵖ] T)) = 0
  rw [hc, map_zero]

private theorem positiveClass_zero : positiveClass (0 : V →ₗ[ℤᵐᵒᵖ] T) = 0 := by
  change (resolution.isoRightDerivedObj (homFunctor ℤ ℤ V) 1).inv.hom
    (rawClass (0 : V →ₗ[ℤᵐᵒᵖ] T)) = 0
  rw [rawClass_zero (V := V), map_zero]

private theorem left_scalar_compatible (f : V →ₗ[ℤᵐᵒᵖ] W) (r : ℤ) (v : V) :
    f (r • v) = r • f v := by
  simpa only [Int.cast_id] using map_intCast_smul f ℤ ℤ r v

private def coefficientCochainMap (f : V →ₗ[ℤᵐᵒᵖ] W) : homComplex W ⟶ homComplex V :=
  (NatTrans.mapHomologicalComplex
    (homCoefficientTransformation ℤ ℤ V W f (left_scalar_compatible f))
      (ComplexShape.up ℕ)).app resolution.cocomplex

private theorem coefficientCochainMap_value (f : V →ₗ[ℤᵐᵒᵖ] W)
    (g : W →ₗ[ℤᵐᵒᵖ] T) : ((coefficientCochainMap f).f 1).hom g = g.comp f := by
  apply LinearMap.ext
  intro v
  exact homCoefficientMap_apply ℤ ℤ V W f (left_scalar_compatible f) T g v

private theorem rawClass_precomposition (f : V →ₗ[ℤᵐᵒᵖ] W)
    (g : W →ₗ[ℤᵐᵒᵖ] T) :
    (HomologicalComplex.homologyMap (coefficientCochainMap f) 1).hom (rawClass g) =
      rawClass (g.comp f) := by
  have hc : (HomologicalComplex.cyclesMap (coefficientCochainMap f) 1).hom
      (rawCycle g) = rawCycle (g.comp f) := by
    apply (ModuleCat.mono_iff_injective ((homComplex V).iCycles 1)).mp inferInstance
    have hi := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (coefficientCochainMap f) 1) (rawCycle g)
    change ((homComplex V).iCycles 1).hom
        ((HomologicalComplex.cyclesMap (coefficientCochainMap f) 1).hom (rawCycle g)) =
      ((coefficientCochainMap f).f 1).hom
        (((homComplex W).iCycles 1).hom (rawCycle g)) at hi
    rw [rawCycle_inclusion (V := W), coefficientCochainMap_value (V := V) (W := W)] at hi
    exact hi.trans (rawCycle_inclusion (g.comp f)).symm
  have hp := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (coefficientCochainMap f) 1) (rawCycle g)
  change (HomologicalComplex.homologyMap (coefficientCochainMap f) 1).hom (rawClass g) =
    ((homComplex V).homologyπ 1).hom
      ((HomologicalComplex.cyclesMap (coefficientCochainMap f) 1).hom (rawCycle g)) at hp
  rw [hc] at hp
  exact hp

private theorem positive_precomposition (f : V →ₗ[ℤᵐᵒᵖ] W) (g : W →ₗ[ℤᵐᵒᵖ] T) :
    (extCoefficientMap ℤ ℤ V W f (left_scalar_compatible f) 1 Z).hom
      (positiveClass g) = positiveClass (g.comp f) := by
  let ew := resolution.isoRightDerivedObj (homFunctor ℤ ℤ W) 1
  let ev := resolution.isoRightDerivedObj (homFunctor ℤ ℤ V) 1
  have hm := extCoefficientTransformation_resolution ℤ ℤ V W f
    (left_scalar_compatible f) 1 resolution
  have hv := congrArg (fun a : (extFunctor ℤ ℤ W 1).obj Z ⟶
      (extFunctor ℤ ℤ V 1).obj Z => a.hom (positiveClass g)) hm
  change (extCoefficientMap ℤ ℤ V W f (left_scalar_compatible f) 1 Z).hom
      (positiveClass g) = ev.inv.hom
        ((HomologicalComplex.homologyMap (coefficientCochainMap f) 1).hom
          (ew.hom.hom (positiveClass g))) at hv
  rw [positiveClass_coordinate, rawClass_precomposition] at hv
  exact hv

end ComputedClasses

private def includeSecond : B →ₗ[ℤᵐᵒᵖ] B₂ := LinearMap.inr ℤᵐᵒᵖ B B
private def projectFirst : B₂ →ₗ[ℤᵐᵒᵖ] B := LinearMap.fst ℤᵐᵒᵖ B B
private def projectSecond : B₂ →ₗ[ℤᵐᵒᵖ] B := LinearMap.snd ℤᵐᵒᵖ B B
private def firstCochain : B₂ →ₗ[ℤᵐᵒᵖ] T := thirdRoot.comp projectFirst
private def secondCochain : B₂ →ₗ[ℤᵐᵒᵖ] T := thirdRoot.comp projectSecond

private theorem firstCochain_nonzero : firstCochain ≠ 0 := by
  intro h
  have hv := LinearMap.congr_fun h (1, 0)
  exact thirdRoot_one hv

private theorem secondCochain_nonzero : secondCochain ≠ 0 := by
  intro h
  have hv := LinearMap.congr_fun h (0, 1)
  exact thirdRoot_one hv

private theorem second_composition : secondCochain.comp includeSecond = thirdRoot := by
  apply LinearMap.ext
  intro b
  rfl

private theorem first_composition : firstCochain.comp includeSecond = 0 := by
  apply LinearMap.ext
  intro b
  exact thirdRoot.map_zero

example : positiveClass thirdRoot ≠ 0 ∧ positiveClass firstCochain ≠ 0 ∧
    positiveClass secondCochain ≠ 0 := by
  have h : thirdRoot ≠ 0 := by
    intro hz
    exact thirdRoot_one (LinearMap.congr_fun hz 1)
  exact ⟨positiveClass_nonzero killed_by_three thirdRoot h,
    positiveClass_nonzero pair_killed_by_three firstCochain firstCochain_nonzero,
    positiveClass_nonzero pair_killed_by_three secondCochain secondCochain_nonzero⟩

example : (extCoefficientMap ℤ ℤ B B₂ includeSecond (left_scalar_compatible includeSecond)
    1 Z).hom (positiveClass secondCochain) = positiveClass thirdRoot := by
  rw [positive_precomposition, second_composition]

example : (extCoefficientMap ℤ ℤ B B₂ includeSecond (left_scalar_compatible includeSecond)
    1 Z).hom (positiveClass firstCochain) = 0 := by
  rw [positive_precomposition, first_composition, positiveClass_zero]

example : positiveClass firstCochain ≠ positiveClass secondCochain := by
  intro h
  have hv := congrArg
    (extCoefficientMap ℤ ℤ B B₂ includeSecond (left_scalar_compatible includeSecond) 1 Z).hom h
  rw [positive_precomposition, positive_precomposition, first_composition,
    second_composition, positiveClass_zero] at hv
  have ht : thirdRoot ≠ 0 := by
    intro hz
    exact thirdRoot_one (LinearMap.congr_fun hz 1)
  exact positiveClass_nonzero killed_by_three thirdRoot ht hv.symm

example : (extCoefficientMap ℤ ℤ B₂ B projectSecond (left_scalar_compatible projectSecond)
    1 Z).hom (positiveClass thirdRoot) = positiveClass secondCochain :=
  positive_precomposition projectSecond thirdRoot

example : extCoefficientMap ℤ ℤ B₂ B projectSecond (left_scalar_compatible projectSecond)
    1 Z ≫ extCoefficientMap ℤ ℤ B B₂ includeSecond (left_scalar_compatible includeSecond)
      1 Z = 𝟙 ((extFunctor ℤ ℤ B 1).obj Z) := by
  have hc := extCoefficientTransformation_comp ℤ ℤ B B₂ includeSecond
    (left_scalar_compatible includeSecond) B projectSecond
    (left_scalar_compatible projectSecond) 1
  have h := congrArg (fun a : extFunctor ℤ ℤ B 1 ⟶ extFunctor ℤ ℤ B 1 => a.app Z) hc
  have hcomp : projectSecond.comp includeSecond = (LinearMap.id : B →ₗ[ℤᵐᵒᵖ] B) := by
    apply LinearMap.ext
    intro b
    rfl
  simpa only [extCoefficientMap, NatTrans.comp_app, hcomp,
    extCoefficientTransformation_id, NatTrans.id_app] using h

private def doubleInteger : Z ⟶ Z :=
  U.map (ModuleCat.ofHom (X := ModuleCat.of ℤ ℤ) (Y := ModuleCat.of ℤ ℤ)
    ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))

example : doubleInteger ≠ 𝟙 Z := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change (2 : ℤ) • (1 : ℤ) = (1 : ℤ) at hv
  norm_num at hv

example : ((extFunctor ℤ ℤ B₂ 1).map doubleInteger ≫
    extCoefficientMap ℤ ℤ B B₂ includeSecond (left_scalar_compatible includeSecond) 1 Z).hom
      (positiveClass secondCochain) =
    (extCoefficientMap ℤ ℤ B B₂ includeSecond (left_scalar_compatible includeSecond) 1 Z ≫
      (extFunctor ℤ ℤ B 1).map doubleInteger).hom (positiveClass secondCochain) :=
  ConcreteCategory.congr_hom
    (extCoefficientMap_naturality ℤ ℤ B B₂ includeSecond
      (left_scalar_compatible includeSecond) 1 doubleInteger) (positiveClass secondCochain)

end MathlibExtTest.PositiveExtCoefficientPrecomposition
