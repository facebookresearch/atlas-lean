/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Prod.Decomposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic

/-!
# Torsion modules through the product-ring decomposition

The two factors are copies of the integers. Each component is the genuine
integer module `ZMod 4`, and the ambient product module is formed from the
native restriction functors and binary product cone. Its point `(1, 3)` is
chosen before the decomposition. The first and second idempotents detect
`(1, 0)` and `(0, 3)`, while the coefficient map `(x, y) ↦ (3x, 2y)` changes
both components. The native biproduct comparison recovers the same values.

The coefficient module is not flat over the integers: four annihilates its
nonzero unit. Reduction from the integers is surjective and has no linear
section, so the model does not use a projective coefficient module.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ModuleCat.ProductDecomposition

private abbrev K := ℤ × ℤ
private abbrev Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
private abbrev A : ModuleCat.{0} K := (ModuleCat.prodEmbeddingFst ℤ ℤ).obj Q
private abbrev B : ModuleCat.{0} K := (ModuleCat.prodEmbeddingSnd ℤ ℤ).obj Q
private abbrev M : ModuleCat.{0} K := (ModuleCat.binaryProductLimitCone A B).cone.pt

private def point : M := (1, 3)
private def firstPoint : M := (1, 0)
private def secondPoint : M := (0, 3)

private theorem first_idempotent_value :
    ProdIdempotent.e ℤ ℤ • point = firstPoint := by
  change ((1 : ℤ) • (1 : ZMod 4), (0 : ℤ) • (3 : ZMod 4)) = (1, 0)
  simp

private theorem second_idempotent_value :
    ProdIdempotent.f ℤ ℤ • point = secondPoint := by
  change ((0 : ℤ) • (1 : ZMod 4), (1 : ℤ) • (3 : ZMod 4)) = (0, 3)
  simp

private abbrev E := ProdIdempotent.eSubmodule (R := ℤ) (S := ℤ) (M := M)
private abbrev F := ProdIdempotent.fSubmodule (R := ℤ) (S := ℤ) (M := M)

private def firstClass : E :=
  ⟨firstPoint, by
    rw [← first_idempotent_value]
    exact ProdIdempotent.e_smul_mem_eSubmodule point⟩

private def secondClass : F :=
  ⟨secondPoint, by
    rw [← second_idempotent_value]
    exact ProdIdempotent.f_smul_mem_fSubmodule point⟩

private def coefficientMap : M →ₗ[K] M where
  toFun x := ((3 : ℤ) • x.1, (2 : ℤ) • x.2)
  map_add' x y := by ext <;> simp [smul_add]
  map_smul' r x := by
    rcases r with ⟨r, s⟩
    apply Prod.ext
    · change (3 : ℤ) • (r • x.1) = r • ((3 : ℤ) • x.1)
      exact smul_comm 3 r x.1
    · change (2 : ℤ) • (s • x.2) = s • ((2 : ℤ) • x.2)
      exact smul_comm 2 s x.2

private def coefficientHom : M ⟶ M := ModuleCat.ofHom coefficientMap

private theorem coefficient_value : coefficientMap point = ((3 : ZMod 4), 2) := by
  change ((3 : ℤ) • (1 : ZMod 4), (2 : ℤ) • (3 : ZMod 4)) = (3, 2)
  norm_num

private def rawDecomposition := ProdIdempotent.decompEquiv (R := ℤ) (S := ℤ) (M := M)
private def categoricalDecomposition := ProdIdempotent.prodDecompositionIso M

private theorem raw_decomposition_value : rawDecomposition point = (firstClass, secondClass) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact first_idempotent_value
  · exact second_idempotent_value

private def independentlyFormedBiprodPoint :=
  (biprod.mapIso (ProdIdempotent.eSubmoduleIsoEmbeddingFst M)
      (ProdIdempotent.fSubmoduleIsoEmbeddingSnd M)).hom.hom
    ((ProdIdempotent.prodToBiprodIso ℤ ℤ M).hom.hom (firstClass, secondClass))

private theorem categorical_decomposition_value :
    categoricalDecomposition.hom.hom point = independentlyFormedBiprodPoint := by
  change (ProdIdempotent.prodDecompositionIso M).hom.hom point =
    independentlyFormedBiprodPoint
  rw [ProdIdempotent.prodDecompositionIso_hom_apply]
  exact congrArg
    (fun z : E × F =>
      (biprod.mapIso (ProdIdempotent.eSubmoduleIsoEmbeddingFst M)
          (ProdIdempotent.fSubmoduleIsoEmbeddingSnd M)).hom.hom
        ((ProdIdempotent.prodToBiprodIso ℤ ℤ M).hom.hom z))
    (show ((⟨ProdIdempotent.e ℤ ℤ • point,
          ProdIdempotent.e_smul_mem_eSubmodule point⟩ : E),
        (⟨ProdIdempotent.f ℤ ℤ • point,
          ProdIdempotent.f_smul_mem_fSubmodule point⟩ : F)) =
        (firstClass, secondClass) from raw_decomposition_value)

private theorem categorical_reconstruction_value :
    categoricalDecomposition.inv.hom independentlyFormedBiprodPoint = point := by
  rw [ProdIdempotent.prodDecompositionIso_inv_apply]
  change ((1 : ZMod 4), 0) + (0, 3) = (1, 3)
  simp

private def reduction : ℤ →ₗ[ℤ] ZMod 4 :=
  (Int.castAddHom (ZMod 4)).toIntLinearMap

private theorem reduction_surjective : Function.Surjective reduction := by
  intro x
  refine ⟨(x.val : ℤ), ?_⟩
  change ((x.val : ℤ) : ZMod 4) = x
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val x

private theorem reduction_has_no_section :
    ¬ ∃ s : ZMod 4 →ₗ[ℤ] ℤ, reduction.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have hfour : (4 : ℤ) • (1 : ZMod 4) = 0 := by norm_num
  have hz : (4 : ℤ) * s 1 = 0 := by
    have h := s.map_smul (4 : ℤ) (1 : ZMod 4)
    rw [hfour, map_zero] at h
    exact (show (4 : ℤ) * s 1 = 0 from h.symm)
  have hs1 : s 1 = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hid := LinearMap.congr_fun hs (1 : ZMod 4)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hs1, map_zero] at hid
  norm_num at hid

private theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 4) := by
  intro hflat
  letI : Module.Flat ℤ (ZMod 4) := hflat
  have hregular : IsRegular (4 : ℤ) := IsRegular.of_ne_zero (by norm_num)
  have hinj : IsSMulRegular (ZMod 4) (4 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular hregular
  have hzero : (1 : ZMod 4) = 0 := hinj (by norm_num)
  norm_num at hzero

private theorem ambient_not_flat : ¬ Module.Flat K M := by
  intro hflat
  letI : Module.Flat K M := hflat
  have hregular : IsRegular ((4 : ℤ), (4 : ℤ)) := by
    constructor
    · intro x y h
      apply Prod.ext
      · exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.fst h)
      · exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.snd h)
    · intro x y h
      apply Prod.ext
      · exact mul_right_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.fst h)
      · exact mul_right_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.snd h)
  have hinj : IsSMulRegular M ((4 : ℤ), (4 : ℤ)) :=
    Module.Flat.isSMulRegular_of_isRegular hregular
  have hzero : point = 0 := hinj (by
    change ((4 : ℤ) • (1 : ZMod 4), (4 : ℤ) • (3 : ZMod 4)) = (0, 0)
    norm_num)
  have hfirst := congrArg (fun x : M => x.1) hzero
  change (1 : ZMod 4) = 0 at hfirst
  norm_num at hfirst

example : ProdIdempotent.e ℤ ℤ • point = firstPoint := first_idempotent_value

example : ProdIdempotent.f ℤ ℤ • point = secondPoint := second_idempotent_value

example : firstClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : E => (x : M).1) h
  change (1 : ZMod 4) = 0 at hv
  norm_num at hv

example : secondClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : F => (x : M).2) h
  change (3 : ZMod 4) = 0 at hv
  norm_num at hv

example : rawDecomposition point = (firstClass, secondClass) := raw_decomposition_value

example : rawDecomposition.symm (firstClass, secondClass) = point := by
  rw [ProdIdempotent.decompEquiv_symm_apply]
  change ((1 : ZMod 4), 0) + (0, 3) = (1, 3)
  simp

example : categoricalDecomposition.hom.hom point = independentlyFormedBiprodPoint :=
  categorical_decomposition_value

example : categoricalDecomposition.inv.hom independentlyFormedBiprodPoint = point :=
  categorical_reconstruction_value

example : coefficientMap point = ((3 : ZMod 4), 2) := coefficient_value

example : coefficientMap ≠ LinearMap.id := by
  intro h
  have hv := LinearMap.congr_fun h point
  rw [coefficient_value] at hv
  change ((3 : ZMod 4), 2) = (1, 3) at hv
  have hfirst := congrArg Prod.fst hv
  norm_num at hfirst

example : (ProdIdempotent.map_eSubmodule coefficientMap firstClass : M).1 =
    (3 : ZMod 4) := by
  change (3 : ℤ) • (1 : ZMod 4) = 3
  norm_num

example : (ProdIdempotent.map_fSubmodule coefficientMap secondClass : M).2 =
    (2 : ZMod 4) := by
  change (2 : ℤ) • (3 : ZMod 4) = 2
  norm_num

example : (ProdIdempotent.eComponentFunctor.map coefficientHom).hom firstClass =
    ProdIdempotent.map_eSubmodule_R coefficientMap firstClass := rfl

example : (ProdIdempotent.fComponentFunctor.map coefficientHom).hom secondClass =
    ProdIdempotent.map_fSubmodule_S coefficientMap secondClass := rfl

example :
    (ProdIdempotent.decomp (R := ℤ) (S := ℤ) (M := M)).comp coefficientMap =
      (LinearMap.prodMap (ProdIdempotent.map_eSubmodule coefficientMap)
          (ProdIdempotent.map_fSubmodule coefficientMap)).comp
        (ProdIdempotent.decomp (R := ℤ) (S := ℤ) (M := M)) :=
  ProdIdempotent.decomp_natural coefficientMap

example : Function.Surjective reduction := reduction_surjective

example : ¬ ∃ s : ZMod 4 →ₗ[ℤ] ℤ, reduction.comp s = LinearMap.id :=
  reduction_has_no_section

example : ¬ Module.Flat ℤ (ZMod 4) := coefficient_not_flat

example : ¬ Module.Flat K M := ambient_not_flat

end MathlibExtTest.ModuleCat.ProductDecomposition
