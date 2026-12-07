/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Flat.ProjectiveDimension
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-! Tests for projective-dimension bounds under flat base change. -/

open CategoryTheory TensorProduct

namespace MathlibExtTest

private theorem zmodTwo_pd_int_le_one : HasProjectiveDimensionLE (ModuleCat.of ℤ (ZMod 2)) 1 := by
  let f : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hC := LinearMap.shortExact_shortComplexKer (f := f) ZMod.intCast_surjective
  have : Module.Free ℤ f.ker := inferInstance
  have hP : CategoryTheory.Projective (ModuleCat.of ℤ ℤ) := inferInstance
  have hK : CategoryTheory.Projective (ModuleCat.of ℤ f.ker) := inferInstance
  exact (hC.hasProjectiveDimensionLT_X₃_iff 0 hP).mpr
    ((projective_iff_hasProjectiveDimensionLE_zero _).mp hK)

/-- Extension from integers to integer polynomials preserves the bound of one for `ZMod 2`. -/
public theorem flatBaseChange_zmodTwo_projectiveDimensionLE :
    HasProjectiveDimensionLE
      (ModuleCat.of (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] ZMod 2)) 1 :=
  (ModuleCat.of ℤ (ZMod 2)).hasProjectiveDimensionLE_tensorProduct_of_flat 1 zmodTwo_pd_int_le_one

private def reduceModTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

local instance : Algebra (ZMod 4) (ZMod 2) := reduceModTwo.toAlgebra

private theorem zmodTwo_pd_zmodFour_not_le_one :
    ¬ HasProjectiveDimensionLE (ModuleCat.of (ZMod 4) (ZMod 2)) 1 := by
  -- The middle term of `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0` is free.
  let g : ZMod 4 →ₗ[ZMod 4] ZMod 2 := Algebra.linearMap _ _
  let f : ZMod 2 →ₗ[ZMod 4] ZMod 4 :=
    { toFun x := (x.val : ZMod 4) * 2
      map_add' := by decide
      map_smul' := by
        change ∀ (r : ZMod 4) (x : ZMod 2), ((reduceModTwo r * x).val : ZMod 4) * 2 =
          r * ((x.val : ZMod 4) * 2)
        decide }
  have hg : Function.Surjective g := ZMod.castHom_surjective (by decide : 2 ∣ 4)
  have hf : Function.Injective f := by
    change ∀ x y : ZMod 2, (x.val : ZMod 4) * 2 = (y.val : ZMod 4) * 2 → x = y
    decide
  have he : Function.Exact f g := by
    change ∀ x : ZMod 4, reduceModTwo x = 0 ↔ ∃ y : ZMod 2, (y.val : ZMod 4) * 2 = x
    decide
  let C := ModuleCat.shortComplexOfCompEqZero f g he.linearMap_comp_eq_zero
  have hC := ModuleCat.shortComplex_shortExact C he hf hg
  intro h
  have h₀ := (hC.hasProjectiveDimensionLT_X₃_iff 0 (by infer_instance)).mp h
  have : Projective (ModuleCat.of (ZMod 4) (ZMod 2)) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr h₀
  have : Module.Projective (ZMod 4) (ZMod 2) :=
    (ModuleCat.of (ZMod 4) (ZMod 2)).projective_of_module_projective
  -- A section would take `1` to an odd residue annihilated by `2`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have h₁ : reduceModTwo (s 1) = 1 := LinearMap.congr_fun hs 1
  have h₂ := s.map_smul (2 : ZMod 4) (1 : ZMod 2)
  rw [show (2 : ZMod 4) • (1 : ZMod 2) = 0 by decide, map_zero, smul_eq_mul] at h₂
  exact (show ∀ x : ZMod 4, reduceModTwo x = 1 → 0 ≠ 2 * x by decide) (s 1) h₁ h₂

/-- Reduction modulo four is non-flat. `ZMod 2` has projective dimension at most one over
`ℤ`, but its scalar extension to `ZMod 4` fails that bound. -/
public theorem nonflatBaseChange_zmodTwo_projectiveDimension_not_le_one :
    ¬ Module.Flat ℤ (ZMod 4) ∧ HasProjectiveDimensionLE (ModuleCat.of ℤ (ZMod 2)) 1 ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of (ZMod 4) (ZMod 4 ⊗[ℤ] ZMod 2)) 1 := by
  have : IsScalarTower ℤ (ZMod 4) (ZMod 2) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun z ↦ by simp)
  let g := AlgHom.liftEquiv ℤ (ZMod 4) (ZMod 2) (ZMod 2) (AlgHom.id ℤ _)
  have h : Function.LeftInverse g (Algebra.TensorProduct.includeRight : ZMod 2 →ₐ[ℤ] _) :=
    fun x ↦ one_smul (ZMod 4) x
  have hs := Algebra.TensorProduct.includeRight_surjective (T := ZMod 2) (S := ZMod 4)
    (R := ℤ) ZMod.intCast_surjective
  let e := LinearEquiv.ofBijective g.toLinearMap ⟨(h.rightInverse_of_surjective hs).injective, h.surjective⟩
  refine ⟨?_, zmodTwo_pd_int_le_one, fun hpd ↦ ?_⟩
  · intro hflat
    have h₄ := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 4)
      (IsRegular.of_ne_zero (show (4 : ℤ) ≠ 0 by decide))
    exact (show (1 : ZMod 4) ≠ 0 by decide)
      (h₄ (show (4 : ℤ) • (1 : ZMod 4) = (4 : ℤ) • 0 by decide))
  · exact zmodTwo_pd_zmodFour_not_le_one
      (ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
        (M := ModuleCat.of (ZMod 4) (ZMod 4 ⊗[ℤ] ZMod 2))
        (N := ModuleCat.of (ZMod 4) (ZMod 2)) e 1)

end MathlibExtTest
