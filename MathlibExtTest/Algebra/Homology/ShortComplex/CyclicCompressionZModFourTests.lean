/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompressionExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# A torsion cyclic compression under the integer-module forgetful functor

Multiplication by two on ZMod 4 gives three consecutive exact pairs.
The compression has a nonzero quotient class represented by one, whose
image is two. Multiplication by three on the middle object preserves the
identity maps on the endomorphism object. Its compressed comparison is
invertible by the short five lemma and sends one to three.

The native forgetful equivalence from integer modules to abelian groups
transports this sequence, its quotient class and its middle comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.CyclicCompressionFunctor

abbrev M := ModuleCat.of ℤ (ZMod 4)
def two : M ⟶ M := (2 : ℕ) • 𝟙 M
def three : M ⟶ M := (3 : ℕ) • 𝟙 M

theorem two_apply (x : ZMod 4) : two x = (2 : ZMod 4) * x := by
  change (2 : ℕ) • x = _
  simp only [nsmul_eq_mul]

theorem three_apply (x : ZMod 4) : three x = (3 : ZMod 4) * x := by
  change (3 : ℕ) • x = _
  simp only [nsmul_eq_mul]

theorem two_sq : two ≫ two = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change two (two x) = 0
  simp only [two_apply]
  rw [← mul_assoc]
  norm_num

theorem two_exact : (ShortComplex.mk two two two_sq).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  apply Submodule.ext
  intro x
  change (∃ y : ZMod 4, two y = x) ↔ two x = 0
  simp only [two_apply]
  exact (by decide : ∀ x : ZMod 4, (∃ y : ZMod 4, 2 * y = x) ↔ 2 * x = 0) x

theorem two_three : two ≫ three = two := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change three (two x) = two x
  simp only [two_apply, three_apply]
  rw [← mul_assoc]
  norm_num

theorem three_two : three ≫ two = two := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change two (three x) = two x
  simp only [two_apply, three_apply]
  rw [← mul_assoc]
  norm_num

abbrev S := CyclicCompression.compressed two two two two_sq two_sq two_sq
def leftClass : S.X₁ := cokernel.π two (1 : ZMod 4)

theorem leftClass_read : S.f leftClass = (2 : ZMod 4) := by
  have h := congrArg (fun f : M ⟶ M => f (1 : ZMod 4))
    (CyclicCompression.π_comp_f two two two two_sq two_sq two_sq)
  simpa only [ModuleCat.comp_apply, leftClass, two_apply, mul_one] using h

theorem leftClass_ne_zero : leftClass ≠ 0 := by
  intro h
  have e := leftClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

abbrev U : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
local instance : U.Additive := inferInstance
local instance : PreservesFiniteLimits U := by
  have : U.IsRightAdjoint := U.asEquivalence.symm.toAdjunction.isRightAdjoint
  infer_instance
local instance : PreservesFiniteColimits U := by
  have : U.IsLeftAdjoint := U.asEquivalence.toAdjunction.isLeftAdjoint
  infer_instance

abbrev T := CyclicCompression.compressed (U.map two) (U.map two) (U.map two)
  (by rw [← U.map_comp, two_sq, U.map_zero])
  (by rw [← U.map_comp, two_sq, U.map_zero])
  (by rw [← U.map_comp, two_sq, U.map_zero])
def comparison : S.map U ≅ T :=
  CyclicCompression.mapFunctorIso U two two two two_sq two_sq two_sq
/-- The canonical comparison fixes the original middle value one. -/
theorem comparison_middle_read : comparison.hom.τ₂ (1 : ZMod 4) = (1 : ZMod 4) :=
  congrArg (fun f : U.obj M ⟶ U.obj M => f (1 : ZMod 4))
    (CyclicCompression.mapFunctorIso_middle U two two two two_sq two_sq two_sq)

def targetClass : T.X₁ :=
  comparison.hom.τ₁ (U.map (cokernel.π two) (1 : ZMod 4))

theorem targetClass_read : T.f targetClass = (2 : ZMod 4) := by
  have h := congrArg (fun f : U.obj S.X₁ ⟶ U.obj M =>
    f (U.map (cokernel.π two) (1 : ZMod 4))) comparison.hom.comm₁₂
  change T.f targetClass = S.f leftClass at h
  exact h.trans leftClass_read

theorem targetClass_ne_zero : targetClass ≠ 0 := by
  intro h
  have e := targetClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

def rightClass : S.X₃ := S.g (1 : ZMod 4)
theorem rightClass_read : kernel.ι two rightClass = (2 : ZMod 4) := by
  have h := congrArg (fun f : M ⟶ M => f (1 : ZMod 4))
    (CyclicCompression.g_comp_ι two two two two_sq two_sq two_sq)
  simpa only [ModuleCat.comp_apply, rightClass, two_apply, mul_one] using h

def targetRightClass : T.X₃ := comparison.hom.τ₃ rightClass
theorem targetRightClass_read :
    kernel.ι (U.map two) targetRightClass = (2 : ZMod 4) := by
  have h := congrArg (fun f : U.obj S.X₃ ⟶ U.obj M => f rightClass)
    (CyclicCompression.mapFunctorIso_ι U two two two two_sq two_sq two_sq)
  change kernel.ι (U.map two) targetRightClass = kernel.ι two rightClass at h
  exact h.trans rightClass_read

theorem targetRightClass_ne_zero : targetRightClass ≠ 0 := by
  intro h
  have e := targetRightClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

def scalarMap : S ⟶ S :=
  CyclicCompression.map two two two two_sq two_sq two_sq
    two two two two_sq two_sq two_sq (𝟙 M) three
    (by simp only [Category.comp_id, Category.id_comp])
    (by rw [two_three, Category.id_comp])
    (by rw [three_two, Category.comp_id])
def targetScalarMap : T ⟶ T :=
  CyclicCompression.mapFunctorMap U two two two two_sq two_sq two_sq
    two two two two_sq two_sq two_sq (𝟙 M) three
    (by simp only [Category.comp_id, Category.id_comp])
    (by rw [two_three, Category.id_comp])
    (by rw [three_two, Category.comp_id])

theorem transport_square :
    U.mapShortComplex.map scalarMap ≫ comparison.hom =
      comparison.hom ≫ targetScalarMap :=
  CyclicCompression.mapFunctorIso_naturality U two two two two_sq two_sq two_sq
    two two two two_sq two_sq two_sq (𝟙 M) three
    (by simp only [Category.comp_id, Category.id_comp])
    (by rw [two_three, Category.id_comp])
    (by rw [three_two, Category.comp_id])

theorem targetScalarMap_read : targetScalarMap.τ₂ (1 : ZMod 4) = (3 : ZMod 4) := by
  change three (1 : ZMod 4) = 3
  rw [three_apply, mul_one]

theorem targetScalarMap_ne_comparison_middle :
    targetScalarMap.τ₂ (1 : ZMod 4) ≠ comparison.hom.τ₂ (1 : ZMod 4) := by
  rw [targetScalarMap_read, comparison_middle_read]
  decide

theorem targetScalarMap_ne_identity : targetScalarMap ≠ 𝟙 T := by
  intro h
  have e := congrArg (fun f : T ⟶ T => f.τ₂ (1 : ZMod 4)) h
  change targetScalarMap.τ₂ (1 : ZMod 4) = 1 at e
  rw [targetScalarMap_read] at e
  exact (by decide : (3 : ZMod 4) ≠ 1) e

theorem targetScalarMap_middle_isIso : IsIso targetScalarMap.τ₂ := by
  have hT : T.ShortExact :=
    CyclicCompression.shortExact_mapped U two two two two_sq two_sq two_sq
      two_exact two_exact two_exact
  have : IsIso targetScalarMap.τ₁ := by
    dsimp only [targetScalarMap, CyclicCompression.mapFunctorMap, CyclicCompression.map]
    infer_instance
  have : IsIso targetScalarMap.τ₃ := by
    dsimp only [targetScalarMap, CyclicCompression.mapFunctorMap, CyclicCompression.map]
    infer_instance
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ targetScalarMap hT hT

end MathlibExtTest.CyclicCompressionFunctor
