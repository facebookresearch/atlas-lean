/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RightDerivedRingEquivalenceAndForget
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero cyclic Hom-dimension client under a true product-ring swap

The regular element six in R=ℤ×ℤ gives the two-term projective
presentation of R/6R. We work in right-module coordinates, represented by
ModuleCat Rᵐᵒᵖ. The cyclic coefficient is nonflat; its Yoneda
presentation class has a modulo-six unit readout, before any source comparison.

The ring equivalence really swaps the two factors and preserves one.
regular-module transport, the existing source-equivalence comparison
and exact faithful integer-module forgetting retain the same nonzero degree1
and vanishing above1. No desired dimension, Ext class or output Iso is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.CyclicProductSwapDimension

/-- The product ring has two independent scalar factors. -/
abbrev R := ℤ × ℤ
/-- Right R-modules are represented by left modules over the opposite ring. -/
abbrev A := Rᵐᵒᵖ
/-- The right-module source category. -/
abbrev C := ModuleCat.{0} A
/-- The lifted regular right module. -/
abbrev Y : C := ModuleCat.RegularElement.rightRegular.{0, 0} R
/-- The regular scalar defining the cyclic quotient. -/
abbrev a : R := 6
/-- The principal right quotient R/6R. -/
abbrev Q : C := ModuleCat.RegularElement.quotient.{0, 0} R a
/-- The independent modulo-six coordinate reader target. -/
abbrev B := ZMod 6 × ZMod 6

/-- The base product ring and finite reader have zero-divisor controls. -/
theorem zeroDivisor_controls :
    ((1, 0) : R) * (0, 1) = 0 ∧ (2 : ZMod 6) * 3 = 0 := by decide

/-- Six is left-regular in the product ring. -/
theorem six_leftRegular : IsLeftRegular a := by
  intro x y h
  apply Prod.ext
  · exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) (congrArg Prod.fst h)
  · exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) (congrArg Prod.snd h)

/-- The two-term cyclic presentation resolution. -/
def resolution : ProjectiveResolution Q :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} R a six_leftRegular

/-- The coefficient coordinates, reduced modulo six. -/
def coordinates : Y →+ B where
  toFun x := ((x.down.unop.1 : ZMod 6), (x.down.unop.2 : ZMod 6))
  map_zero' := by simp
  map_add' x y := by
    ext
    · change ((x.down.unop.1 + y.down.unop.1 : ℤ) : ZMod 6) = _
      exact Int.cast_add _ _
    · change ((x.down.unop.2 + y.down.unop.2 : ℤ) : ZMod 6) = _
      exact Int.cast_add _ _

/-- The modulo-six reader kills the regular coefficient action. -/
theorem coordinates_action_zero :
    AddCommGrpCat.ofHom (ModuleCat.RegularElement.coefficientRightAction R a Y) ≫
      AddCommGrpCat.ofHom coordinates = 0 := by
  apply AddCommGrpCat.hom_ext
  ext x
  change (((x.down.unop.1 * 6 : ℤ) : ZMod 6),
    ((x.down.unop.2 * 6 : ℤ) : ZMod 6)) = (0, 0)
  simp only [Int.cast_mul, show (6 : ZMod 6) = 0 from ZMod.natCast_self 6, mul_zero]

/-- Read the Yoneda class through its cyclic-presentation
comparison and the coefficient-cokernel projection. -/
def extReader : AddCommGrpCat.of (Ext.{0} Q Y 1) ⟶ AddCommGrpCat.of B :=
  (ModuleCat.RegularElement.quotientExtOneIso R Y a six_leftRegular).hom ≫
    cokernel.desc (AddCommGrpCat.ofHom
      (ModuleCat.RegularElement.coefficientRightAction R a Y))
      (AddCommGrpCat.ofHom coordinates) coordinates_action_zero

/-- The class is made by pushing out the short exact presentation. -/
def originalExtClass (m : Y) : Ext.{0} Q Y 1 :=
  ModuleCat.RegularElement.quotientExtOneClass R Y a six_leftRegular m

/-- The reader retains the representative, not a caller-selected Iso. -/
theorem extReader_original (m : Y) :
    extReader.hom (originalExtClass m) = coordinates m := by
  change (cokernel.desc _ _ coordinates_action_zero).hom
    ((ModuleCat.RegularElement.quotientExtOneIso R Y a six_leftRegular).hom.hom
      (originalExtClass m)) = coordinates m
  simpa only [originalExtClass, ModuleCat.RegularElement.quotientExtOneIso_class] using
    ConcreteCategory.congr_hom (cokernel.π_desc _ _ coordinates_action_zero) m

/-- The unit vector and two idempotent-coordinate vectors. -/
def unitVector : Y := ULift.up (1 : A)
/-- The first-coordinate representative. -/
def firstVector : Y := ULift.up (MulOpposite.op ((1, 0) : R))
/-- The second-coordinate representative. -/
def secondVector : Y := ULift.up (MulOpposite.op ((0, 1) : R))

/-- The unit Yoneda class has an explicit unit readout. -/
theorem read_unit : extReader.hom (originalExtClass unitVector) = (1, 1) := by
  rw [extReader_original]
  simp only [coordinates, unitVector, Int.cast_one]

/-- The two coordinate classes are independently read before transport. -/
theorem read_first_second :
    extReader.hom (originalExtClass firstVector) = (1, 0) ∧
      extReader.hom (originalExtClass secondVector) = (0, 1) := by
  constructor <;> rw [extReader_original] <;>
    simp only [coordinates, firstVector, secondVector, Int.cast_one, Int.cast_zero]

/-- The unit extension is nonzero. -/
theorem original_unitExt_ne_zero : originalExtClass unitVector ≠ 0 := by
  intro h
  have hr := congrArg (fun x => extReader.hom x) h
  rw [read_unit, map_zero] at hr
  exact (by decide : (1 : ZMod 6) ≠ 0) (congrArg Prod.fst hr)

/-- The two coordinate extension classes remain distinct. -/
theorem original_first_ne_second :
    originalExtClass firstVector ≠ originalExtClass secondVector := by
  intro h
  have hr := congrArg (fun x => extReader.hom x) h
  rw [read_first_second.1, read_first_second.2] at hr
  exact (by decide : (1 : ZMod 6) ≠ 0) (congrArg Prod.fst hr)

/-- Original coefficient doubling has the modulo-six readout (2,0). -/
theorem read_twice_first :
    extReader.hom ((2 : ℕ) • originalExtClass firstVector) = (2, 0) := by
  rw [map_nsmul, read_first_second.1]
  ext <;> simp only [two_nsmul, Prod.fst_add, Prod.snd_add, one_add_one_eq_two, add_zero]

/-- The cyclic coefficient module is not the zero object. -/
theorem quotient_not_isZero : ¬ IsZero Q := by
  intro h
  letI : Projective Q := h.projective
  exact original_unitExt_ne_zero (Ext.eq_zero_of_projective (originalExtClass unitVector))

/-- The cyclic quotient is killed by six, on its quotient map. -/
theorem quotient_six_nsmul_zero (x : Q) : (6 : ℕ) • x = 0 := by
  let f := ModuleCat.RegularElement.leftMultiplication.{0, 0} R a
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (cokernel.π f)).mp inferInstance x
  have hy : f.hom y = (6 : ℕ) • y := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    change (6 : R) * y.down.unop = (6 : ℕ) • y.down.unop
    rw [nsmul_eq_mul]
  have hc := ConcreteCategory.congr_hom (cokernel.condition f) y
  change (cokernel.π f).hom (f.hom y) = 0 at hc
  simpa only [hy, map_nsmul] using hc

/-- Six is also regular in the opposite product ring. -/
theorem six_regular_op : IsRegular (6 : A) where
  left x y h := by
    apply MulOpposite.unop_injective
    apply Prod.ext
    · exact mul_right_cancel₀ (by decide : (6 : ℤ) ≠ 0)
        (congrArg (fun z : A => z.unop.1) h)
    · exact mul_right_cancel₀ (by decide : (6 : ℤ) ≠ 0)
        (congrArg (fun z : A => z.unop.2) h)
  right x y h := by
    apply MulOpposite.unop_injective
    apply Prod.ext
    · exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
        (congrArg (fun z : A => z.unop.1) h)
    · exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
        (congrArg (fun z : A => z.unop.2) h)

/-- The cyclic coefficient is nonflat, without a flatness premise. -/
theorem quotient_not_flat : ¬ Module.Flat A Q := by
  intro h
  letI := h
  have hi : IsSMulRegular Q (6 : A) :=
    Module.Flat.isSMulRegular_of_isRegular six_regular_op
  letI : Subsingleton Q := ⟨fun x y => hi (by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      quotient_six_nsmul_zero, quotient_six_nsmul_zero])⟩
  exact quotient_not_isZero (ModuleCat.isZero_of_subsingleton Q)

/-- Original Hom from the cyclic module; no exactness is assumed. -/
def homFunctor : C ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (Opposite.op Q)
/-- equivalence with integer modules keeps the Hom group. -/
def integerModules : AddCommGrpCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).asEquivalence.inverse
/-- The integer-module-valued Hom coefficient functor. -/
def coefficient : C ⥤ ModuleCat.{0} ℤ := homFunctor ⋙ integerModules
/-- Exact faithful target forgetting, with no coefficient-flatness condition. -/
def underlying : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _

/-- The two-term resolution kills every Ext degree above one. -/
theorem ext_higher_eq_zero (N : C) (n : ℕ) (hn : 1 < n) (x : Ext.{0} Q N n) : x = 0 := by
  obtain ⟨f, hf, hx⟩ := resolution.extMk_surjective x (n + 1) rfl
  have hf0 : f = 0 :=
    (ModuleCat.RegularElement.projectiveResolution_isZero_above R a six_leftRegular n hn).eq_of_src f 0
  simpa only [hf0, ProjectiveResolution.extMk_zero] using hx.symm

/-- The nonzero Ext unit proves genuine nonzero R¹Hom. -/
theorem original_rightDerived_one_not_isZero :
    ¬ IsZero ((homFunctor.rightDerived 1).obj Y) := by
  intro h
  have hz := ((CategoryTheory.Abelian.rightDerivedCoyonedaIsoExtFunctorObj Q 1).app Y).isZero_iff.mp h
  have he := congrArg (fun f => f.hom (originalExtClass unitVector)) (hz.eq_of_src (𝟙 _) 0)
  change originalExtClass unitVector = 0 at he
  exact original_unitExt_ne_zero he

/-- The two-term resolution supplies the full upper bound for Hom. -/
theorem homFunctor_vanishesAbove_one : FunctorFamily.VanishesAbove homFunctor.rightDerived 1 := by
  intro n hn N
  have hz : IsZero (AddCommGrpCat.of (Ext.{0} Q N n)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply AddCommGrpCat.hom_ext
    ext x
    exact ext_higher_eq_zero N n hn x
  exact ((CategoryTheory.Abelian.rightDerivedCoyonedaIsoExtFunctorObj Q n).app N).isZero_iff.mpr hz

/-- Dimension one is earned from the upper bound and unit class. -/
theorem homFunctor_hasDimension_one : FunctorFamily.HasDimension homFunctor.rightDerived 1 :=
  ⟨homFunctor_vanishesAbove_one, ⟨Y, original_rightDerived_one_not_isZero⟩⟩

/-- The genuine ring automorphism swaps factors and preserves one. -/
def swap : A ≃+* A := RingEquiv.op (RingEquiv.prodComm : R ≃+* R)
/-- This is a unital ring automorphism. -/
theorem swap_one : swap 1 = 1 := swap.map_one
/-- Its square is the identity on the scalars. -/
theorem swap_twice (x : A) : swap (swap x) = x := by
  apply MulOpposite.unop_injective
  rfl
/-- The scalar automorphism genuinely changes the first idempotent. -/
theorem swap_first : swap (MulOpposite.op ((1, 0) : R)) = MulOpposite.op ((0, 1) : R) := rfl
/-- The source-equivalence functor induced by the true ring swap. -/
def sourceChange : C ⥤ C := ModuleCat.restrictScalars swap.toRingHom
/-- The ModuleCat equivalence is earned from that ring isomorphism. -/
def sourceEquivalence : C ≌ C := sourceChange.asEquivalence
/-- The source-changed Hom functor followed by exact target forgetting. -/
def received : C ⥤ AddCommGrpCat.{0} := (sourceChange ⋙ coefficient) ⋙ underlying

/-- The source scalar change exchanges the two scalar coordinates. -/
theorem sourceChange_smul (r : A) (x : Y) :
    ((r • (x : sourceChange.obj Y)).down).unop =
      (x.down.unop.1 * r.unop.2, x.down.unop.2 * r.unop.1) := rfl

/-- Canonical regular-module transport uses the TRUE factor swap on vectors. -/
def regularSwapIso : sourceChange.obj Y ≅ Y where
  hom := ModuleCat.ofHom
    { toFun x := ULift.up (swap x.down)
      map_add' x y := ULift.ext (swap.map_add x.down y.down)
      map_smul' r x := by
        apply ULift.ext
        change swap (swap r * x.down) = r * swap x.down
        rw [swap.map_mul, swap_twice] }
  inv := ModuleCat.ofHom
    { toFun x := ULift.up (swap x.down)
      map_add' x y := ULift.ext (swap.map_add x.down y.down)
      map_smul' r x := ULift.ext (swap.map_mul r x.down) }
  hom_inv_id := by ext x; apply ULift.ext; exact swap_twice x.down
  inv_hom_id := by ext x; apply ULift.ext; exact swap_twice x.down

/-- The frozen327 exact target theorem retains the earned dimension. -/
theorem coefficient_hasDimension_one : FunctorFamily.HasDimension coefficient.rightDerived 1 :=
  (Functor.rightDerived_hasDimension_postcomposition_iff homFunctor integerModules 1).mpr
    homFunctor_hasDimension_one

/-- The frozen305 ring-equivalence/forgetting API transports that SAME earned dimension. -/
theorem received_hasDimension_one : FunctorFamily.HasDimension received.rightDerived 1 :=
  (Functor.rightDerived_hasDimension_ringEquiv_forget₂_iff swap coefficient 1).mpr
    coefficient_hasDimension_one

/-- The received R¹Hom value is nonzero at the regular module,
using comparisons only after the unit class is proved nonzero. -/
theorem received_rightDerived_one_not_isZero : ¬ IsZero ((received.rightDerived 1).obj Y) := by
  intro h
  have h1 := (Functor.rightDerived_isZero_obj_postcomposition_iff
    (sourceChange ⋙ coefficient) underlying 1 Y).mp h
  have h2 := (Functor.rightDerived_isZero_obj_precomposition_equivalence_iff
    sourceChange coefficient 1 Y).mp h1
  have h3 := ((coefficient.rightDerived 1).mapIso regularSwapIso).isZero_iff.mp h2
  exact original_rightDerived_one_not_isZero
    ((Functor.rightDerived_isZero_obj_postcomposition_iff homFunctor integerModules 1 Y).mp h3)

end MathlibExtTest.CyclicProductSwapDimension
