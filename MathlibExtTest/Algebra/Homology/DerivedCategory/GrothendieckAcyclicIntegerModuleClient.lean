/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckCompositionCoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Data.ZMod.Basic

/-!
# A genuine noninjective acyclic integer-module coefficient

The modulus-two integer module is noninjective by the actual factorization
obstruction for multiplication by two on the free integer module. Its positive
derived acyclicity for identity is computed from the native injective
resolution. Thus the bounded comparison uses actual acyclicity and the native
singleton unit, with no degree-zero output isomorphism supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe wM

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace MathlibExtTest.GrothendieckAcyclicIntegerModule

abbrev C := ModuleCat.{0} ℤ
abbrev A : C := ModuleCat.of ℤ ℤ
abbrev M : C := ModuleCat.of ℤ (ZMod 2)

def multiplyTwoAdd : ℤ →+ ℤ where
  toFun x := 2 * x
  map_zero' := by simp
  map_add' x y := mul_add 2 x y

def multiplyTwo : A ⟶ A := ModuleCat.ofHom multiplyTwoAdd.toIntLinearMap

def reduceTwo : A ⟶ M := ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

instance multiplyTwo_mono : Mono multiplyTwo :=
  (ModuleCat.mono_iff_injective multiplyTwo).2 (by
    intro x y h
    change (2 : ℤ) * x = 2 * y at h
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)

theorem modulusTwo_not_injective : ¬ Injective M := by
  intro h
  letI := h
  let g : A ⟶ M := Injective.factorThru reduceTwo multiplyTwo
  have hg : multiplyTwo ≫ g = reduceTwo := Injective.comp_factorThru reduceTwo multiplyTwo
  have hvalue : g.hom (2 : ℤ) = (1 : ZMod 2) := by
    have hv := congrArg (fun f : A ⟶ M => f.hom (1 : ℤ)) hg
    simpa [multiplyTwo, multiplyTwoAdd, reduceTwo] using hv
  have hzero : g.hom (2 : ℤ) = (0 : ZMod 2) := by
    change g.hom ((2 : ℕ) • (1 : ℤ)) = 0
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact one_ne_zero (hvalue.symm.trans hzero)

variable [HasDerivedCategory.{wM} C]

theorem modulusTwo_identity_acyclic : PositiveRightDerivedAcyclic (𝟭 C) M :=
  positiveRightDerivedAcyclic_identity M

example : PositiveRightDerivedAcyclic (𝟭 C) M ∧ ¬ Injective M :=
  ⟨modulusTwo_identity_acyclic, modulusTwo_not_injective⟩

example : IsIso ((𝟭 C).canonicalTotalRightDerivedComplexUnit
    ((CochainComplex.singleFunctor C 0).obj M)) :=
  boundedRightAcyclic_cochain_unit_isIso (𝟭 C) _ ⟨0, inferInstance⟩
    (fun i => positiveRightDerivedAcyclic_identity _)

example (n : ℕ) : IsZero (((𝟭 C).rightDerived (n + 1)).obj M) :=
  modulusTwo_identity_acyclic n

example : IsIso ((canonicalRightDerivedCompositionMap (𝟭 C) (𝟭 C)).app
    ((DerivedCategory.singleFunctor C 0).obj M)) := by
  change IsIso ((canonicalRightDerivedCompositionMap (𝟭 C) (𝟭 C)).app
    (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj M)))
  exact grothendieck_composition_identity_right_isIso (𝟭 C) _ 0

end MathlibExtTest.GrothendieckAcyclicIntegerModule
