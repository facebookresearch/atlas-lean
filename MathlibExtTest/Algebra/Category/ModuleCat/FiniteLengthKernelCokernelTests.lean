/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.FiniteLengthAbelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Actual torsion kernels and cokernels in the finite-length category

Over the opposite integers, multiplication by two on ZMod 6-op and multiplication by five
on ZMod 10-op have nonzero kernels detected as three and two. Their actual quotient classes
of one are detected by the canonical reductions modulo two and five.

All source points are formed by native kernel lifts and cokernel projections before the
inclusion comparisons. Native short-exact kernel/cokernel rows and module-length bounds
exercise the Abelian category and exact inclusion. Both original coefficient modules are nonflat.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace FiniteLengthKernelCokernelTests

private abbrev R := ℤᵐᵒᵖ
private instance (n : ℕ) : Algebra R (ZMod n)ᵐᵒᵖ :=
  (Int.castRingHom (ZMod n)).op.toAlgebra
private instance (n : ℕ) : Module R (ZMod n)ᵐᵒᵖ := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev M (n : ℕ) : C := ModuleCat.of R (ZMod n)ᵐᵒᵖ
private theorem finiteM (n : ℕ) [NeZero n] : IsFiniteLength R (M n) := by
  let : Finite (M n) :=
    Finite.of_injective (fun x : M n => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R (M n), isArtinian_of_finite (R := R) (M := M n)⟩
private abbrev CF := ModuleCat.FiniteLength.{0, 0} R
private abbrev a6 : CF := ⟨M 6, finiteM 6⟩
private abbrev a10 : CF := ⟨M 10, finiteM 10⟩
private abbrev a2 : CF := ⟨M 2, finiteM 2⟩
private abbrev a5 : CF := ⟨M 5, finiteM 5⟩
private abbrev F : CF ⥤ C := (ModuleCat.finiteLengthProperty R).ι
private abbrev one6 : F.obj a6 := op (1 : ZMod 6)
private abbrev one10 : F.obj a10 := op (1 : ZMod 10)
private abbrev f2 : a6 ⟶ a6 := (op (2 : ℤ) : R) • (𝟙 a6)
private abbrev f5 : a10 ⟶ a10 := (op (5 : ℤ) : R) • (𝟙 a10)
private abbrev g3 : a6 ⟶ a6 := (op (3 : ℤ) : R) • (𝟙 a6)
private abbrev g2 : a10 ⟶ a10 := (op (2 : ℤ) : R) • (𝟙 a10)

private lemma g3_f2 : g3 ≫ f2 = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change op (2 : ZMod 6) * (op (3 : ZMod 6) * x) = 0
  have hz : op (2 : ZMod 6) * op (3 : ZMod 6) = 0 := by decide
  rw [← mul_assoc, hz, zero_mul]
private lemma g2_f5 : g2 ≫ f5 = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change op (5 : ZMod 10) * (op (2 : ZMod 10) * x) = 0
  have hz : op (5 : ZMod 10) * op (2 : ZMod 10) = 0 := by decide
  rw [← mul_assoc, hz, zero_mul]
private abbrev lift6 : a6 ⟶ kernel f2 := kernel.lift f2 g3 g3_f2
private abbrev lift10 : a10 ⟶ kernel f5 := kernel.lift f5 g2 g2_f5
private abbrev kernelPoint6 : F.obj (kernel f2) := (F.map lift6).hom one6
private abbrev kernelPoint10 : F.obj (kernel f5) := (F.map lift10).hom one10
private abbrev kernelDetector6 : F.obj (kernel f2) ⟶ F.obj a6 := F.map (kernel.ι f2)
private abbrev kernelDetector10 : F.obj (kernel f5) ⟶ F.obj a10 := F.map (kernel.ι f5)
private lemma kernelPoint6_value : kernelDetector6.hom kernelPoint6 = op (3 : ZMod 6) := by
  have hc : F.map lift6 ≫ kernelDetector6 = F.map g3 := by
    rw [← F.map_comp, kernel.lift_ι]
  have h := congrArg (fun f : F.obj a6 ⟶ F.obj a6 => f.hom one6) hc
  have hv : (F.map g3).hom one6 = op (3 : ZMod 6) := by
    rw [F.map_smul, F.map_id, ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply]
    decide
  exact h.trans hv
private lemma kernelPoint10_value : kernelDetector10.hom kernelPoint10 = op (2 : ZMod 10) := by
  have hc : F.map lift10 ≫ kernelDetector10 = F.map g2 := by
    rw [← F.map_comp, kernel.lift_ι]
  have h := congrArg (fun f : F.obj a10 ⟶ F.obj a10 => f.hom one10) hc
  have hv : (F.map g2).hom one10 = op (2 : ZMod 10) := by
    rw [F.map_smul, F.map_id, ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply]
    decide
  exact h.trans hv

private def quotientLinear (n m : ℕ) (h : m ∣ n) : (ZMod n)ᵐᵒᵖ →ₗ[R] (ZMod m)ᵐᵒᵖ :=
  let φ := (ZMod.castHom h (ZMod m)).op
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := by
      intro r x
      change φ ((Int.castRingHom (ZMod n)).op r * x) =
        (Int.castRingHom (ZMod m)).op r * φ x
      rw [φ.map_mul]
      congr 1
      apply MulOpposite.unop_injective
      change (ZMod.castHom h (ZMod m)) (r.unop : ZMod n) = (r.unop : ZMod m)
      exact (ZMod.castHom h (ZMod m)).map_intCast r.unop }
private abbrev q6 : a6 ⟶ a2 :=
  ObjectProperty.homMk (ModuleCat.ofHom (quotientLinear 6 2 (by decide)))
private abbrev q10 : a10 ⟶ a5 :=
  ObjectProperty.homMk (ModuleCat.ofHom (quotientLinear 10 5 (by decide)))
private lemma f2_q6 : f2 ≫ q6 = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change quotientLinear 6 2 (by decide) ((op (2 : ℤ) : R) • x) = 0
  rw [(quotientLinear 6 2 (by decide)).map_smul]
  change op (2 : ZMod 2) * _ = 0
  have hz : op (2 : ZMod 2) = 0 := by decide
  rw [hz, zero_mul]
private lemma f5_q10 : f5 ≫ q10 = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change quotientLinear 10 5 (by decide) ((op (5 : ℤ) : R) • x) = 0
  rw [(quotientLinear 10 5 (by decide)).map_smul]
  change op (5 : ZMod 5) * _ = 0
  have hz : op (5 : ZMod 5) = 0 := by decide
  rw [hz, zero_mul]
private abbrev desc6 : cokernel f2 ⟶ a2 := cokernel.desc f2 q6 f2_q6
private abbrev desc10 : cokernel f5 ⟶ a5 := cokernel.desc f5 q10 f5_q10
private abbrev cokernelPoint6 : F.obj (cokernel f2) := (F.map (cokernel.π f2)).hom one6
private abbrev cokernelPoint10 : F.obj (cokernel f5) := (F.map (cokernel.π f5)).hom one10
private abbrev cokernelDetector6 : F.obj (cokernel f2) ⟶ F.obj a2 := F.map desc6
private abbrev cokernelDetector10 : F.obj (cokernel f5) ⟶ F.obj a5 := F.map desc10
private lemma cokernelPoint6_value : cokernelDetector6.hom cokernelPoint6 = op (1 : ZMod 2) := by
  have hc : F.map (cokernel.π f2) ≫ cokernelDetector6 = F.map q6 := by
    rw [← F.map_comp, cokernel.π_desc]
  have h := congrArg (fun f : F.obj a6 ⟶ F.obj a2 => f.hom one6) hc
  exact h.trans ((ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).op.map_one)
private lemma cokernelPoint10_value :
    cokernelDetector10.hom cokernelPoint10 = op (1 : ZMod 5) := by
  have hc : F.map (cokernel.π f5) ≫ cokernelDetector10 = F.map q10 := by
    rw [← F.map_comp, cokernel.π_desc]
  have h := congrArg (fun f : F.obj a10 ⟶ F.obj a5 => f.hom one10) hc
  exact h.trans ((ZMod.castHom (by decide : 5 ∣ 10) (ZMod 5)).op.map_one)

private abbrev kernelRow := ShortComplex.kernelSequence (cokernel.π f2)
private abbrev cokernelRow := ShortComplex.cokernelSequence (kernel.ι f5)
private lemma kernelRow_shortExact : kernelRow.ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
private lemma cokernelRow_shortExact : cokernelRow.ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance

example : ¬ Module.Flat R (M 6) := by
  intro h
  let : Module.Flat R (M 6) := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • one6 = 0 := by decide
  have he : (op (6 : ℤ) : R) • one6 = (op (6 : ℤ) : R) • (0 : M 6) :=
    hz.trans ((smul_zero (op (6 : ℤ)) : (op (6 : ℤ) : R) • (0 : M 6) = 0).symm)
  exact (by decide : one6 ≠ 0) (Module.Flat.isSMulRegular_of_isRegular (M := M 6) hr he)
example : ¬ Module.Flat R (M 10) := by
  intro h
  let : Module.Flat R (M 10) := h
  have hr : IsRegular (op (10 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (10 : ℤ) : R) • one10 = 0 := by decide
  have he : (op (10 : ℤ) : R) • one10 = (op (10 : ℤ) : R) • (0 : M 10) :=
    hz.trans ((smul_zero (op (10 : ℤ)) : (op (10 : ℤ) : R) • (0 : M 10) = 0).symm)
  exact (by decide : one10 ≠ 0) (Module.Flat.isSMulRegular_of_isRegular (M := M 10) hr he)
example : Abelian CF := infer_instance
example : HasKernels CF := infer_instance
example : HasCokernels CF := infer_instance
example : PreservesFiniteLimits F := infer_instance
example : PreservesFiniteColimits F := infer_instance
example : IsIso (kernelComparison f2 F) := infer_instance
example : IsIso (cokernelComparison f5 F) := infer_instance
example : kernelDetector6.hom kernelPoint6 = op (3 : ZMod 6) := kernelPoint6_value
example : kernelDetector10.hom kernelPoint10 = op (2 : ZMod 10) := kernelPoint10_value
example : cokernelDetector6.hom cokernelPoint6 = op (1 : ZMod 2) := cokernelPoint6_value
example : cokernelDetector10.hom cokernelPoint10 = op (1 : ZMod 5) := cokernelPoint10_value
example : kernelPoint6 ≠ 0 := by
  intro h
  exact (by decide : (op (3 : ZMod 6) : F.obj a6) ≠ 0)
    (kernelPoint6_value.symm.trans
      ((congrArg kernelDetector6.hom h).trans kernelDetector6.hom.map_zero))
example : cokernelPoint10 ≠ 0 := by
  intro h
  exact (by decide : (op (1 : ZMod 5) : F.obj a5) ≠ 0)
    (cokernelPoint10_value.symm.trans
      ((congrArg cokernelDetector10.hom h).trans cokernelDetector10.hom.map_zero))
example : (kernel.ι (F.map f2)).hom ((kernelComparison f2 F).hom kernelPoint6) =
    op (3 : ZMod 6) :=
  (congrArg (fun f : F.obj (kernel f2) ⟶ F.obj a6 => f.hom kernelPoint6)
    (kernelComparison_comp_ι f2 F)).trans kernelPoint6_value
example : cokernelDetector6.hom ((cokernelComparison f2 F).hom
    ((cokernel.π (F.map f2)).hom one6)) = op (1 : ZMod 2) :=
  (congrArg cokernelDetector6.hom
    (congrArg (fun f : F.obj a6 ⟶ F.obj (cokernel f2) => f.hom one6)
      (π_comp_cokernelComparison f2 F))).trans cokernelPoint6_value
example : kernelRow.ShortExact := kernelRow_shortExact
example : cokernelRow.ShortExact := cokernelRow_shortExact
example : (kernelRow.map F).ShortExact := kernelRow_shortExact.map F
example : (cokernelRow.map F).ShortExact := cokernelRow_shortExact.map F
example : Module.length R (F.obj (kernel f2)) ≤ Module.length R (F.obj a6) :=
  Module.length_le_of_injective kernelDetector6.hom
    ((ModuleCat.mono_iff_injective kernelDetector6).mp inferInstance)
example : Module.length R (F.obj (cokernel f5)) ≤ Module.length R (F.obj a10) :=
  Module.length_le_of_surjective (F.map (cokernel.π f5)).hom
    ((ModuleCat.epi_iff_surjective (F.map (cokernel.π f5))).mp inferInstance)

end FiniteLengthKernelCokernelTests
