/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveComplexCohomologyBound
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# An additive tensor functor which is not left exact

The native tensor functor (ℤ/2)⊗ℤ- kills each injective integral module.
Injectivity extends a map ℤ→I through multiplication by two, producing
a half for every element of I. A pure tensor can then move that scalar
to the coefficient ℤ/2, where it is zero. Its ordinary right-derived
values consequently vanish on every object, by applying the functor to
an actual injective resolution.

Multiplication by two on ℤ is monic, but its tensor image is zero on a
nonzero module. Thus finite-limit preservation fails. The final importing
cases use the existing additive-only cohomology bound with these earned
derived-vanishing inputs; no second bound or output premise is supplied.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Functor TensorProduct
open scoped TensorProduct

namespace TensorModTwoAdditiveOnlyExamples

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev coefficient := ModuleCat.of ℤ (ZMod 2)
private abbrev T : C ⥤ C := tensorLeft coefficient

private def twoZ : Z ⟶ Z :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private lemma twoZ_apply (x : ℤ) : twoZ.hom x = 2 * x := by
  simp only [twoZ, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

private instance twoZ_mono : Mono twoZ := by
  apply (ModuleCat.mono_iff_injective twoZ).2
  intro x y h
  change twoZ.hom x = twoZ.hom y at h
  have hxy : (2 : ℤ) * x = 2 * y := (twoZ_apply x).symm.trans (h.trans (twoZ_apply y))
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy

private lemma half_of_injective (M : C) [Injective M] (m : M) :
    ∃ y : M, (2 : ℤ) • y = m := by
  let f : Z ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m)
  let g : Z ⟶ M := Injective.factorThru f twoZ
  have hw : twoZ ≫ g = f := Injective.comp_factorThru f twoZ
  have hw1 : g.hom (2 : ℤ) = m := by
    have h := congrArg (fun k : Z ⟶ M => k.hom (1 : ℤ)) hw
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, twoZ_apply, mul_one] at h
    simpa only [f, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one] using h
  refine ⟨g.hom (1 : ℤ), ?_⟩
  calc
    (2 : ℤ) • g.hom (1 : ℤ) = g.hom (1 : ℤ) + g.hom (1 : ℤ) := two_zsmul _
    _ = g.hom ((1 : ℤ) + 1) := (_root_.map_add g.hom (1 : ℤ) 1).symm
    _ = g.hom (2 : ℤ) := rfl
    _ = m := hw1

private lemma coefficient_two_smul (x : ZMod 2) : (2 : ℤ) • x = 0 :=
  CharTwo.two_zsmul x

private lemma tensor_two_right_zero (M : C) (x : ZMod 2) (y : M) :
    x ⊗ₜ[ℤ] ((2 : ℤ) • y) = 0 := by
  calc
    x ⊗ₜ[ℤ] ((2 : ℤ) • y) = x ⊗ₜ[ℤ] (y + y) :=
      congrArg (fun z : M => x ⊗ₜ[ℤ] z) (two_zsmul y)
    _ = (x + x) ⊗ₜ[ℤ] y := by rw [TensorProduct.tmul_add, ← TensorProduct.add_tmul]
    _ = 0 := by rw [← two_zsmul x, coefficient_two_smul, TensorProduct.zero_tmul]

private lemma tensor_of_injective_zero (M : C) [Injective M]
    (x : ZMod 2) (m : M) : x ⊗ₜ[ℤ] m = 0 := by
  obtain ⟨y, hy⟩ := half_of_injective M m
  rw [← hy]
  exact tensor_two_right_zero M x y

private lemma every_tensor_of_injective_zero (M : C) [Injective M]
    (z : (ZMod 2) ⊗[ℤ] M) : z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul x m => exact tensor_of_injective_zero M x m
  | add x y hx hy => simp only [hx, hy, add_zero]

private lemma tensor_isZero_injective (M : C) [Injective M] : IsZero (T.obj M) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z = 0
  exact every_tensor_of_injective_zero M z

private lemma tensor_map_tmul {M N : C} (f : M ⟶ N) (x : ZMod 2) (m : M) :
    (T.map f).hom (x ⊗ₜ[ℤ] m) = x ⊗ₜ[ℤ] f.hom m := rfl

private lemma tensor_map_twoZ_zero : T.map twoZ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (T.map twoZ).hom z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact _root_.map_zero ((T.map twoZ).hom)
  | tmul x y =>
      rw [tensor_map_tmul, twoZ_apply, two_mul]
      simpa only [two_zsmul] using tensor_two_right_zero Z x y
  | add x y hx hy => simp only [_root_.map_add, hx, hy, add_zero]

private lemma coefficient_not_isZero : ¬IsZero coefficient := by
  intro hz
  have h : (𝟙 coefficient : coefficient ⟶ coefficient) = 0 := hz.eq_of_src _ _
  have h1 := congrArg (fun f : coefficient ⟶ coefficient => f.hom (1 : ZMod 2)) h
  change (1 : ZMod 2) = 0 at h1
  exact one_ne_zero h1

private lemma tensor_Z_not_isZero : ¬IsZero (T.obj Z) := by
  intro hz
  let e : T.obj Z ≅ coefficient := MonoidalCategory.rightUnitor coefficient
  exact coefficient_not_isZero (hz.of_iso e.symm)

private lemma tensor_map_twoZ_not_mono : ¬Mono (T.map twoZ) := by
  intro hm
  letI : Mono (T.map twoZ) := hm
  have hid : (𝟙 (T.obj Z) : T.obj Z ⟶ T.obj Z) = 0 := by
    apply (cancel_mono (T.map twoZ)).1
    rw [tensor_map_twoZ_zero]
    simp only [comp_zero]
  exact tensor_Z_not_isZero ((IsZero.iff_id_eq_zero _).2 hid)

private lemma tensor_not_preservesFiniteLimits : ¬PreservesFiniteLimits T := by
  intro h
  letI : PreservesFiniteLimits T := h
  have hm : Mono (T.map twoZ) := by infer_instance
  exact tensor_map_twoZ_not_mono hm

private lemma all_rightDerived_tensor_zero (X : C) (r : ℕ) :
    IsZero ((T.rightDerived r).obj X) := by
  let I := injectiveResolution X
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj T r)
  change IsZero (((T.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology r)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _ (tensor_isZero_injective (I.cocomplex.X r))

private lemma tensor_rightDerivedVanishingAbove_zero : T.RightDerivedVanishingAbove 0 := by
  intro X r _
  exact all_rightDerived_tensor_zero X r

example : T.Additive := by infer_instance

example : Mono twoZ := inferInstance

example : T.map twoZ = 0 := tensor_map_twoZ_zero

example : ¬IsZero (T.obj Z) := tensor_Z_not_isZero

example : ¬Mono (T.map twoZ) := tensor_map_twoZ_not_mono

example : ¬PreservesFiniteLimits T := tensor_not_preservesFiniteLimits

example (M : C) [Injective M] : IsZero (T.obj M) := tensor_isZero_injective M

example (X : C) (r : ℕ) : IsZero ((T.rightDerived r).obj X) :=
  all_rightDerived_tensor_zero X r

example (J : CochainComplex C ℤ) [∀ q : ℤ, Injective (J.X q)]
    (b n : ℤ) (hJ : ∀ q : ℤ, b < q → IsZero (J.homology q)) (hn : b < n) :
    IsZero (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology n) := by
  exact isZero_homology_map_of_rightDerivedVanishingAbove T J b 0 hJ
    tensor_rightDerivedVanishingAbove_zero n (by omega)

example (J : CochainComplex C ℤ) [∀ q : ℤ, Injective (J.X q)]
    (hJ : ∀ q : ℤ, (-1 : ℤ) < q → IsZero (J.homology q)) :
    (¬PreservesFiniteLimits T) ∧
      IsZero (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 3) ∧
      IsZero (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 4) := by
  obtain ⟨h3, h4⟩ := isZero_homology_three_and_four_of_dimension_three T J hJ
    (tensor_rightDerivedVanishingAbove_zero.mono (by omega))
  exact ⟨tensor_not_preservesFiniteLimits, h3, h4⟩

example (J : CochainComplex C ℤ) [∀ q : ℤ, Injective (J.X q)]
    (hJ : ∀ q : ℤ, (-1 : ℤ) < q → IsZero (J.homology q)) :
    IsZero (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 4) := by
  exact isZero_homology_four_of_dimension_four T J hJ
    (tensor_rightDerivedVanishingAbove_zero.mono (by omega))

end TensorModTwoAdditiveOnlyExamples
