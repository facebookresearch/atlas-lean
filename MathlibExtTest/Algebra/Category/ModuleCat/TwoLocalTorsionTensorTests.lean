/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.LocalizationExactAdjunction
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Two-torsion survives two-local extension of scalars

Localize the integers at `(2)`. The original extension unit on `ℤ/2`
maps to the pure tensor `1 ⊗ 1`. The native localization criterion proves
that this tensor is nonzero: an odd integer cannot annihilate one modulo
two. It gives a nonzero class in the actual multiplication-by-two kernel.
Both the integer input and its localized tensor are nonflat.

Three acts as the identity on this order-two class, while the extension
of `ℤ/3` is zero because three is inverted. The original integer
multiplication/quotient sequence stays exact by localization exactness.
Finally, the native injective resolution of the tensor module gives an
actual K-injective complex whose restriction remains K-injective.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace MathlibExtTest.TwoLocalTorsionTensor

abbrev twoIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}
instance : twoIdeal.IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
abbrev S := Localization.AtPrime twoIdeal
abbrev denominators := twoIdeal.primeCompl
abbrev U := ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ S)
abbrev V := ModuleCat.restrictScalars.{0} (algebraMap ℤ S)
abbrev nativeRegular := V.obj (ModuleCat.of S S)
abbrev M (n : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod n)
abbrev T (n : ℕ) := S ⊗[ℤ] ZMod n
abbrev tensorModule : ModuleCat.{0} S := U.obj (M 2)
abbrev unitMap (n : ℕ) : ZMod n →ₗ[ℤ] T n := TensorProduct.mk ℤ S (ZMod n) 1

instance extension_additive : U.Additive :=
  (ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ S)).left_adjoint_additive

/-- The literal regular-module comparison identifies the native extension
carrier with its canonical localization tensor, without an output premise. -/
def tensorComparison (n : ℕ) : U.obj (M n) ≃+ T n :=
  (TensorProduct.congr
    (ModuleCat.restrictedRegularModuleLinearEquiv (R := ℤ) (S := S))
    (LinearEquiv.refl ℤ (ZMod n))).toAddEquiv

/-- The original native extension-of-scalars unit. -/
abbrev nativeUnit (n : ℕ) : M n ⟶ V.obj (U.obj (M n)) :=
  (ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ S)).unit.app (M n)

/-- The comparison preserves the original unit as `x ↦ 1 ⊗ x`. -/
theorem tensorComparison_nativeUnit (n : ℕ) (x : ZMod n) :
    tensorComparison n ((nativeUnit n).hom x) = unitMap n x := by
  rw [show (nativeUnit n).hom x = (1 : nativeRegular) ⊗ₜ[ℤ] x from
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply (algebraMap ℤ S) (M n) x]
  simp only [tensorComparison, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    ModuleCat.restrictedRegularModuleLinearEquiv, unitMap]

/-- The original pure tensor to be tested before any kernel reader. -/
def unitTensor : T 2 := unitMap 2 1

/-- The localization criterion shows that no odd denominator kills this class. -/
theorem unitTensor_ne_zero : unitTensor ≠ 0 := by
  intro h
  have hk : (1 : ZMod 2) ∈ LinearMap.ker (unitMap 2) := h
  obtain ⟨r, hr, hx⟩ := (IsLocalizedModule.mem_ker_iff denominators).1 hk
  have hz : (r : ZMod 2) = 0 := by simpa only [zsmul_eq_mul, mul_one] using hx
  have hd : (2 : ℤ) ∣ r := (ZMod.intCast_zmod_eq_zero_iff_dvd r 2).1 hz
  exact hr ((Ideal.mem_span_singleton).2 hd)

/-- Nonvanishing holds for the actual native coefficient unit. -/
theorem nativeUnit_one_ne_zero : (nativeUnit 2).hom (1 : ZMod 2) ≠ 0 := by
  intro h
  apply unitTensor_ne_zero
  have ht := congrArg (tensorComparison 2) h
  simpa only [tensorComparison_nativeUnit, map_zero, unitTensor] using ht

/-- The original coefficient-unit class in the actual native extension module. -/
abbrev originalClass : tensorModule := (nativeUnit 2).hom (1 : ZMod 2)

/-- The actual two-torsion integer input is nonflat. -/
theorem integer_input_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI := h
  have hr : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (.of_ne_zero (by decide : (2 : ℤ) ≠ 0))
  exact (by decide : (1 : ZMod 2) ≠ 0) (hr (by norm_num))

/-- Integer linearity of the original native unit retains two-torsion
in the actual localized module. -/
theorem originalClass_two_smul : (2 : S) • originalClass = 0 := by
  have hx : (2 : ℤ) • (1 : ZMod 2) = 0 := by norm_num
  have h := (nativeUnit 2).hom.map_smul (2 : ℤ) (1 : ZMod 2)
  rw [hx, (nativeUnit 2).hom.map_zero] at h
  simpa only [originalClass, RingHom.id_apply, ModuleCat.restrictScalars.smul_def,
    map_ofNat] using h.symm

/-- Two is not a unit in the actual localized ring. -/
theorem two_not_isUnit : ¬ IsUnit (2 : S) := by
  intro h
  apply nativeUnit_one_ne_zero
  exact h.smul_left_cancel.mp (by simpa only [smul_zero] using originalClass_two_smul)

/-- The integer multiplication by two remains nonzero in the localization. -/
theorem two_ne_zero : (2 : S) ≠ 0 := by
  intro h
  have hi := IsLocalization.injective S twoIdeal.primeCompl_le_nonZeroDivisors
  have hz : (2 : ℤ) = 0 := hi (by simpa using h)
  exact (by decide : (2 : ℤ) ≠ 0) hz

/-- The actual native extension is nonflat over the two-local integers. -/
theorem native_extension_two_not_flat : ¬ Module.Flat S tensorModule := by
  intro h
  letI := h
  have hr : IsSMulRegular tensorModule (2 : S) :=
    Module.Flat.isSMulRegular_of_isRegular (.of_ne_zero two_ne_zero)
  exact nativeUnit_one_ne_zero (hr (by simpa only [smul_zero] using originalClass_two_smul))

/-- Three preserves the nonzero two-torsion class. -/
theorem originalClass_three_smul : (3 : S) • originalClass = originalClass := by
  rw [show (3 : S) = 1 + 2 by norm_num, add_smul, one_smul, originalClass_two_smul, add_zero]

/-- The original multiplication-by-two endomorphism on the tensor module. -/
def double : tensorModule ⟶ tensorModule :=
  ModuleCat.ofHom ((2 : S) • (LinearMap.id : tensorModule →ₗ[S] tensorModule))

/-- The original unit tensor determines a map from the regular localized module. -/
def classMap : ModuleCat.of S S ⟶ tensorModule :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton S tensorModule originalClass)

/-- The native kernel lift of the original torsion class. -/
def cycleMap : ModuleCat.of S S ⟶ kernel double :=
  kernel.lift double classMap (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change (2 : S) • (s • originalClass) = 0
    rw [smul_comm, originalClass_two_smul, smul_zero])

/-- A class in the actual native multiplication-by-two kernel. -/
def cycleClass : kernel double := cycleMap.hom 1

/-- The kernel inclusion recovers the original pure tensor. -/
theorem cycleClass_inclusion : (kernel.ι double).hom cycleClass = originalClass := by
  change (cycleMap ≫ kernel.ι double).hom 1 = originalClass
  rw [cycleMap, kernel.lift_ι]
  simp [classMap]

/-- The native kernel class is nonzero by its original inclusion. -/
theorem cycleClass_ne_zero : cycleClass ≠ 0 := by
  intro h
  apply nativeUnit_one_ne_zero
  rw [← cycleClass_inclusion, h, map_zero]

/-- Three belongs to the actual denominator submonoid. -/
theorem three_mem : (3 : ℤ) ∈ denominators := by
  change (3 : ℤ) ∉ twoIdeal
  rw [Ideal.mem_span_singleton]
  norm_num

/-- The actual localization inverts three. -/
theorem three_isUnit : IsUnit (3 : S) := by
  simpa using IsLocalization.map_units S ⟨(3 : ℤ), three_mem⟩

/-- The native localized-module criterion makes the tensor of `ℤ/3` zero. -/
theorem tensorThree_subsingleton : Subsingleton (T 3) := by
  apply (IsLocalizedModule.subsingleton_iff denominators (unitMap 3)).2
  intro x
  refine ⟨3, three_mem, ?_⟩
  change (3 : ℤ) • (x : ZMod 3) = 0
  rw [zsmul_eq_mul, Int.cast_ofNat, ZMod.natCast_self, zero_mul]

/-- The actual native extension of the nonzero odd-torsion input is zero. -/
theorem native_extension_three_isZero : IsZero (U.obj (M 3)) := by
  letI := tensorThree_subsingleton
  letI : Subsingleton (U.obj (M 3)) :=
    ⟨fun x y => (tensorComparison 3).injective (Subsingleton.elim _ _)⟩
  exact ModuleCat.isZero_of_subsingleton _

abbrev integerModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- Multiplication by two on the original integer module. -/
def integerDouble : integerModule ⟶ integerModule :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- The original integer quotient map to the residue module. -/
def integerQuotient : integerModule ⟶ M 2 :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The original multiplication/quotient sequence on integer modules. -/
def integerSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk integerDouble integerQuotient (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((2 : ℤ) * x : ℤ) : ZMod 2) = 0
    norm_num)

/-- Divisibility by two proves exactness of the original integer maps. -/
theorem integerSequence_exact : integerSequence.Exact := by
  apply (ShortComplex.moduleCat_exact_iff integerSequence).2
  change ∀ x : ℤ, (x : ZMod 2) = 0 → ∃ y : ℤ, 2 * y = x
  intro x hx
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
  exact ⟨y, hy.symm⟩

/-- Localization exactness applies to the actual quotient sequence with
its nonflat two-torsion term; no input flatness is required. -/
theorem native_extension_integerSequence_exact : (integerSequence.map U).Exact :=
  ModuleCat.localization_extendScalars_map_exact (S := S) denominators
    integerSequence integerSequence_exact

/-- The given tensor module has a native injective resolution. -/
abbrev tensorResolution := injectiveResolution tensorModule

/-- Extend its genuine nonnegative injective complex to the integer shape. -/
def resolutionComplex : CochainComplex (ModuleCat.{0} S) ℤ :=
  tensorResolution.cocomplex.extend ComplexShape.embeddingUpNat

/-- Exact localization extension transports K-injectivity through actual restriction. -/
theorem restricted_resolution_isKInjective :
    ((V.mapHomologicalComplex (.up ℤ)).obj resolutionComplex).IsKInjective := by
  letI (n : ℕ) : Injective (tensorResolution.cocomplex.X n) := tensorResolution.injective n
  letI : resolutionComplex.IsKInjective := by dsimp only [resolutionComplex]; infer_instance
  exact ModuleCat.localization_restrictScalars_isKInjective (S := S) denominators resolutionComplex

end MathlibExtTest.TwoLocalTorsionTensor
