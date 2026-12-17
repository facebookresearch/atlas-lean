/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.RingTheory.Flat.Localization
public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationUnitAndBoundaryTests
public meta import Mathlib.Tactic.NormNum

/-!
# Mixed six-torsion under two semilinear localization units

The nonflat integer module ℤ/6 has two different behaviors at the unit for
localization at three. The classes of 1 and 3 remain nonzero, detected by an
actual residue map to ℤ/2, while the nonzero class of 2 maps to zero.

A second localization at two kills the same module. The native composition
isomorphism for extension of scalars identifies the direct unit with the two
successive units. Ordinary degree-zero cohomology is nonzero after the first
localization and zero after the second.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.MixedSixTwoStageLocalization

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary

/-- The native first extension/restriction adjunction preserves finite colimits. -/
instance : PreservesFiniteColimits L := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  infer_instance

/-- The original integer six-torsion module. -/
abbrev mixed : C := ModuleCat.of ℤ (ZMod 6)

/-- Reduction from six-torsion to two-torsion. -/
abbrev residueSix : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

/-- The residue map extends to the coefficient ring with three inverted. -/
def residueA : A →+* ZMod 2 := IsLocalization.lift (M := S) (S := A)
    (g := algebraMap ℤ (ZMod 2)) (by
  intro s
  rcases s.property with ⟨n, hn⟩
  change IsUnit ((s.val : ℤ) : ZMod 2)
  rw [← hn, Int.cast_pow]
  exact (by norm_num : IsUnit (3 : ZMod 2)).pow n)

local instance : Algebra A (ZMod 2) := residueA.toAlgebra

/-- The two-torsion residue is an actual module over the first localization ring. -/
abbrev twoModule : ModuleCat.{0} A := ModuleCat.of A (ZMod 2)

/-- The integer-linear residue map, using fullness of the native integer forgetful functor. -/
def residueMap : mixed ⟶ R.obj twoModule :=
  (forget₂ C AddCommGrpCat.{0}).preimage (AddCommGrpCat.ofHom residueSix.toAddMonoidHom)

/-- Forgetting the module structure recovers the original residue function. -/
theorem residueMap_apply (x : ZMod 6) : residueMap x = residueSix x :=
  congrArg (fun f : (forget₂ C AddCommGrpCat.{0}).obj mixed ⟶
      (forget₂ C AddCommGrpCat.{0}).obj (R.obj twoModule) => f x)
    ((forget₂ C AddCommGrpCat.{0}).map_preimage
      (AddCommGrpCat.ofHom residueSix.toAddMonoidHom))

/-- The residue reader is earned from the native extension/restriction adjunction. -/
def firstReader : L.obj mixed ⟶ twoModule :=
  (adj.homEquiv mixed twoModule).symm residueMap

/-- The original first localization unit. -/
abbrev firstUnit : mixed ⟶ R.obj (L.obj mixed) := adj.unit.app mixed

/-- The reader computes the first unit on every original coefficient. -/
theorem firstReader_unit (x : ZMod 6) : firstReader (firstUnit x) = residueSix x := by
  have h : adj.homEquiv mixed twoModule firstReader = residueMap :=
    (adj.homEquiv mixed twoModule).apply_symm_apply residueMap
  calc
    _ = (adj.homEquiv mixed twoModule firstReader) x := rfl
    _ = residueMap x := congrArg (fun f : mixed ⟶ R.obj twoModule => f x) h
    _ = residueSix x := residueMap_apply x

/-- The first unit retains the class of 1. -/
theorem firstUnit_one_ne_zero : firstUnit (1 : ZMod 6) ≠ 0 := by
  intro h
  have hr := firstReader_unit (1 : ZMod 6)
  rw [h, map_zero, map_one] at hr
  exact (by decide : (1 : ZMod 2) ≠ 0) hr.symm

/-- The first unit retains the class of 3, witnessed by residue 1 modulo two. -/
theorem firstUnit_three_ne_zero : firstUnit (3 : ZMod 6) ≠ 0 := by
  intro h
  have hr := firstReader_unit (3 : ZMod 6)
  rw [h, map_zero] at hr
  norm_num [residueSix] at hr

/-- The nonzero original class of 2 is killed by the first localization unit. -/
theorem firstUnit_two_zero : firstUnit (2 : ZMod 6) = 0 := by
  have hz := congrArg firstUnit (show (3 : ℕ) • (2 : ZMod 6) = 0 by
    norm_num [nsmul_eq_mul])
  rw [map_nsmul, map_zero] at hz
  let s : L.obj mixed ⟶ L.obj mixed := (3 : ℕ) • 𝟙 _
  letI : IsIso s := scalar_three_isIso (L.obj mixed)
  have hi := (ModuleCat.mono_iff_injective s).mp inferInstance
  apply hi
  change (3 : ℕ) • (firstUnit (2 : ZMod 6)) = (3 : ℕ) • (0 : L.obj mixed)
  simpa only [nsmul_zero] using hz

/-- The first unit is not monic on the original six-torsion module. -/
theorem firstUnit_not_mono : ¬ Mono firstUnit := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective firstUnit).mp inferInstance
  exact (by decide : (2 : ZMod 6) ≠ 0)
    (hi (by simpa only [map_zero] using firstUnit_two_zero))

/-- The original six-torsion module is nonflat over the integers. -/
theorem mixed_not_flat : ¬ Module.Flat ℤ (ZMod 6) := by
  intro h
  letI := h
  have hr : IsSMulRegular (ZMod 6) (6 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (.of_ne_zero (by decide : (6 : ℤ) ≠ 0))
  exact (by decide : (1 : ZMod 6) ≠ 0) (hr (by norm_num))

/-- The submonoid generated by two in the first coefficient ring. -/
abbrev S₂ := Submonoid.powers (2 : A)

/-- The second coefficient ring, with both two and three inverted. -/
abbrev B := Localization S₂

/-- Extension to the second coefficient ring. -/
abbrev H : ModuleCat.{0} A ⥤ ModuleCat.{0} B :=
  ModuleCat.extendScalars (algebraMap A B)

/-- The native second extension/restriction adjunction. -/
abbrev adj₂ := ModuleCat.extendRestrictScalarsAdj (algebraMap A B)

/-- The second extension is additive on pure tensors. -/
instance : H.Additive where
  map_add f g := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    simp [ModuleCat.ExtendScalars.map_tmul, TensorProduct.tmul_add]

private theorem second_map_exact (K : ShortComplex (ModuleCat.{0} A)) (hK : K.Exact) :
    (K.map H).Exact := by
  letI : Module.Flat A B := IsLocalization.flat B S₂
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hK ⊢
  change Function.Exact (K.f.hom.lTensor B) (K.g.hom.lTensor B)
  exact Module.Flat.lTensor_exact B hK

/-- The second localization is exact by coefficient-ring flatness. -/
instance : PreservesFiniteLimits H := by
  exact (((Functor.exact_tfae H).out 2 4).mp (by exact second_map_exact)).1

/-- The same coefficient-flatness argument preserves finite colimits. -/
instance : PreservesFiniteColimits H := by
  exact (((Functor.exact_tfae H).out 2 4).mp (by exact second_map_exact)).2

/-- Six is a unit in the second coefficient ring. -/
theorem six_isUnit : IsUnit (6 : B) := by
  have h₂ : IsUnit (2 : B) := by
    simpa only [map_ofNat] using
      IsLocalization.map_units B (⟨2, ⟨1, by norm_num⟩⟩ : S₂)
  have h₃ : IsUnit (3 : B) := by
    simpa only [map_ofNat] using three_isUnit.map (algebraMap A B)
  convert h₂.mul h₃ using 1 <;> norm_num

/-- Scalar six is invertible on every module over the second ring. -/
theorem six_scalar_isIso (N : ModuleCat.{0} B) : IsIso ((6 : ℕ) • (𝟙 N)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (fun x : N => (6 : ℕ) • x)
  simpa only [Nat.cast_smul_eq_nsmul] using
    (six_isUnit.smul_bijective : Function.Bijective (fun x : N => (6 : B) • x))

/-- The second localization kills the same original six-torsion module. -/
theorem second_target_isZero : IsZero (H.obj (L.obj mixed)) := by
  let f : mixed ⟶ mixed := (6 : ℕ) • 𝟙 _
  have hf : f = 0 := by
    ext x
    change (6 : ℕ) • x = 0
    simp [nsmul_eq_mul]
  letI : IsIso ((L ⋙ H).map f) := by
    rw [show f = (6 : ℕ) • 𝟙 mixed from rfl, Functor.map_nsmul, Functor.map_id]
    exact six_scalar_isIso _
  exact IsZero.of_epi_eq_zero ((L ⋙ H).map f) (by rw [hf, Functor.map_zero])

/-- Native semilinear base-change composition identifies the direct and successive units. -/
theorem composed_unit (x : ZMod 6) :
    (ModuleCat.extendScalarsComp (algebraMap ℤ A) (algebraMap A B)).hom.app mixed
        ((ModuleCat.extendRestrictScalarsAdj
          ((algebraMap A B).comp (algebraMap ℤ A))).unit.app mixed x) =
      adj₂.unit.app (L.obj mixed) (firstUnit x) := by
  simpa only [firstUnit, adj, adj₂,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply] using
    ModuleCat.extendScalarsComp_hom_app_one_tmul (algebraMap ℤ A) (algebraMap A B) mixed x

/-- The second unit kills the original class surviving the first one. -/
theorem second_unit_first_one_zero : adj₂.unit.app (L.obj mixed) (firstUnit (1 : ZMod 6)) = 0 :=
  ((ModuleCat.isZero_iff_subsingleton (H.obj (L.obj mixed))).mp second_target_isZero).elim _ _

/-- Ordinary degree-zero cohomology after both exact localizations is zero. -/
theorem second_rightDerivedZero_isZero :
    IsZero ((((F ⋙ L) ⋙ H).rightDerived 0).obj mixed) :=
  (((F ⋙ L) ⋙ H).rightDerivedZeroIsoSelf.app mixed).isZero_iff.mpr second_target_isZero

/-- Ordinary degree-zero cohomology after only the first localization remains nonzero. -/
theorem first_rightDerivedZero_not_isZero : ¬ IsZero (((F ⋙ L).rightDerived 0).obj mixed) := by
  intro h
  have hL : IsZero (L.obj mixed) := ((F ⋙ L).rightDerivedZeroIsoSelf.app mixed).isZero_iff.mp h
  have hs : Subsingleton (L.obj mixed) := (ModuleCat.isZero_iff_subsingleton _).mp hL
  exact firstUnit_one_ne_zero (hs.elim _ _)

end MathlibExtTest.MixedSixTwoStageLocalization
