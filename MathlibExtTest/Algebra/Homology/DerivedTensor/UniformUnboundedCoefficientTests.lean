/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.ModuleUniformKFlat
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
meta import Lean.Elab.Tactic.Omega

/-!
# Actual unbounded, nonflat coefficient complexes

The coefficient complex has ℤ/2ℤ in every integer degree and zero differential. It is
unbounded in both directions, and every one of its modules is nonflat over ℤ. Its native
cylinder projection is an actual nonzero quasi-isomorphism between unbounded complexes.
The bounded-above native projective resolution of ℤ/2ℤ preserves that quasi-isomorphism
under both actual tensor actions, using the uniform theorem and no global replacement data.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace MathlibExtTest.DerivedTensor.UniformUnboundedCoefficients

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 2)

private def coefficients : CochainComplex C ℤ where
  X _ := N
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private theorem coefficient_not_flat : ¬ Module.Flat ℤ N := by
  intro h
  letI : Module.Flat ℤ N := h
  have hr : IsRegular (2 : ℤ) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := N) hr
  have hz : (2 : ℤ) • (1 : N) = (2 : ℤ) • (0 : N) := by decide
  exact (by decide : (1 : ZMod 2) ≠ 0) (hi hz)

private theorem coefficients_not_boundedAbove (d : ℤ) : ¬ coefficients.IsStrictlyLE d := by
  intro h
  letI : coefficients.IsStrictlyLE d := h
  have hz := coefficients.isZero_of_isStrictlyLE d (d + 1) (by omega)
  have hid : (𝟙 N : N ⟶ N) = 0 := hz.eq_of_src _ _
  exact (by decide : (1 : ZMod 2) ≠ 0) (ConcreteCategory.congr_hom hid (1 : N))

private theorem coefficients_not_boundedBelow (d : ℤ) : ¬ coefficients.IsStrictlyGE d := by
  intro h
  letI : coefficients.IsStrictlyGE d := h
  have hz := coefficients.isZero_of_isStrictlyGE d (d - 1) (by omega)
  have hid : (𝟙 N : N ⟶ N) = 0 := hz.eq_of_src _ _
  exact (by decide : (1 : ZMod 2) ≠ 0) (ConcreteCategory.congr_hom hid (1 : N))

private def projection : coefficients.cylinder ⟶ coefficients :=
  HomologicalComplex.cylinder.π coefficients

private instance projection_quasiIso : QuasiIso projection :=
  (HomologicalComplex.cylinder.homotopyEquiv coefficients
    (fun j => ⟨j - 1, by change (j - 1) + 1 = j; omega⟩)).quasiIso_hom

private theorem projection_ne_zero : projection ≠ 0 := by
  intro h
  have hid : (𝟙 coefficients : coefficients ⟶ coefficients) = 0 := by
    have hc := HomologicalComplex.cylinder.ι₀_π coefficients
    rw [h, Category.comp_zero] at hc
    exact hc.symm
  have hn : (𝟙 N : N ⟶ N) = 0 := congrArg (fun f => f.f 0) hid
  exact (by decide : (1 : ZMod 2) ≠ 0) (ConcreteCategory.congr_hom hn (1 : N))

private abbrev Q := projectiveResolution N
private abbrev K := Q.cochainComplex

example : ¬ Module.Flat ℤ N := coefficient_not_flat

example (i : ℤ) : ¬ Module.Flat ℤ (coefficients.X i) := coefficient_not_flat

example (d : ℤ) : ¬ coefficients.IsStrictlyLE d ∧ ¬ coefficients.IsStrictlyGE d :=
  ⟨coefficients_not_boundedAbove d, coefficients_not_boundedBelow d⟩

example : projection ≠ 0 ∧ QuasiIso projection := ⟨projection_ne_zero, inferInstance⟩

example : K.IsStrictlyLE 0 := inferInstance

example (i : ℤ) : Projective (K.X i) := inferInstance

example : ModuleCat.DerivedTensor.IsKFlat K :=
  ModuleCat.DerivedTensor.projectiveResolution_uniform_isKFlat Q

example : QuasiIso (K ◁ projection) :=
  ModuleCat.DerivedTensor.boundedProjective_tensorLeft_quasiIso K 0 projection

example : QuasiIso (projection ▷ K) :=
  ModuleCat.DerivedTensor.boundedProjective_tensorRight_quasiIso K 0 projection

example : ModuleCat.DerivedTensor.IsKFlat
    (ModuleCat.DerivedTensor.moduleProjectiveCochain N) :=
  ModuleCat.DerivedTensor.moduleProjectiveCochain_uniform_isKFlat N

example : QuasiIso (ModuleCat.DerivedTensor.moduleProjectiveCochain N ◁ projection) :=
  ModuleCat.DerivedTensor.moduleProjectiveCochain_tensorLeft_quasiIso N projection

example : QuasiIso (projection ▷ ModuleCat.DerivedTensor.moduleProjectiveCochain N) :=
  ModuleCat.DerivedTensor.moduleProjectiveCochain_tensorRight_quasiIso N projection

end MathlibExtTest.DerivedTensor.UniformUnboundedCoefficients
