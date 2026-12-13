/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.DualNumberPeriodicModels
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# The actual Hom coefficient functor and epsilon-fixed vectors

Coextension along the original quotient `R → k` is the native functor
`Hom_R(k,-)`. Evaluation at one identifies it naturally with epsilon-fixed
vectors. The inverse sends a fixed vector to its actual scalar multiples.
Thus the coefficient functor used by the model inherits native finite-limit
preservation without a left-exactness premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat.DualNumberCoinduction

variable (k : Type u) [Field k]

def coefficientMap : Ring k →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom

@[simp]
theorem coefficientMap_scalarMap (a : k) : coefficientMap k (scalarMap k a) = a := by
  simp [coefficientMap, scalarMap, TrivSqZeroExt.fstHom, TrivSqZeroExt.algebraMap_eq_inl]

@[simp]
theorem coefficientMap_epsilon : coefficientMap k (epsilon k) = 0 := by
  simp [coefficientMap, epsilon, TrivSqZeroExt.fstHom]

abbrev CoefficientObject : ModuleCat.{max u v} (Ring k) :=
  (ModuleCat.restrictScalars (coefficientMap k)).obj (ModuleCat.of k k)

/-- The genuine native Hom_R(k,-) coefficient functor. -/
abbrev coefficientFunctor : ModuleCat.{max u v} (Ring k) ⥤ ModuleCat.{max u v} k :=
  ModuleCat.coextendScalars (coefficientMap k)

private theorem coefficient_value_scalar (X : ModuleCat.{max u v} (Ring k))
    (g : (coefficientFunctor k).obj X) (a : k) :
    g a = a • (g 1 : (forget k).obj X) := by
  change g a = scalarMap k a • (g 1 : X)
  simpa only [ModuleCat.restrictScalars.smul_def, smul_eq_mul,
    coefficientMap_scalarMap, mul_one] using
      (ModuleCat.CoextendScalars.equiv (coefficientMap k) X g).
        map_smul (scalarMap k a) (1 : CoefficientObject k)

private theorem coefficient_value_fixed (X : ModuleCat.{max u v} (Ring k))
    (g : (coefficientFunctor k).obj X) : epsilonLinear k X (g 1) = 0 := by
  have h := (ModuleCat.CoextendScalars.equiv (coefficientMap k) X g).
    map_smul (epsilon k) (1 : CoefficientObject k)
  simpa only [ModuleCat.restrictScalars.smul_def, smul_eq_mul,
    coefficientMap_epsilon, zero_mul, map_zero, epsilonLinear_apply] using h.symm

/-- The original fixed vector defines an actual R-linear function on k. -/
def coefficientFromFixed (X : ModuleCat.{max u v} (Ring k))
    (x : (fixedFunctor k).obj X) : CoefficientObject k →ₗ[Ring k] X where
  toFun a := (a : k) • (x.val : (forget k).obj X)
  map_add' a b := add_smul _ _ _
  map_smul' r a := by
    have he : epsilon k • ((a : k) • (x.val : (forget k).obj X) : X) = 0 := by
      change epsilonLinear k X ((a : k) • x.val) = 0
      rw [map_smul, x.property, smul_zero]
    change (r.1 * (a : k)) • (x.val : (forget k).obj X) =
      r • ((a : k) • (x.val : (forget k).obj X) : X)
    rw [ring_smul_decomposition, he, smul_zero, add_zero, mul_smul]

/-- Evaluation at one and its explicit fixed-vector inverse give the
actual coefficient comparison. -/
def coefficientEquivFixed (X : ModuleCat.{max u v} (Ring k)) :
    (coefficientFunctor k).obj X ≃ₗ[k] (fixedFunctor k).obj X where
  toFun g := ⟨g 1, coefficient_value_fixed k X g⟩
  invFun x := (ModuleCat.CoextendScalars.equiv (coefficientMap k) X).symm
    (coefficientFromFixed k X x)
  left_inv g := by
    apply (ModuleCat.CoextendScalars.equiv (coefficientMap k) X).injective
    apply LinearMap.ext
    intro a
    exact (coefficient_value_scalar k X g a).symm
  right_inv x := by
    apply Subtype.ext
    change (1 : k) • (x.val : (forget k).obj X) = x.val
    exact one_smul _ _
  map_add' g h := by
    apply Subtype.ext
    rfl
  map_smul' a g := by
    apply Subtype.ext
    change g ((1 : k) * a) = a • (g 1 : (forget k).obj X)
    rw [one_mul]
    exact coefficient_value_scalar k X g a

@[simp]
theorem coefficientEquivFixed_apply (X : ModuleCat.{max u v} (Ring k))
    (g : (coefficientFunctor k).obj X) :
    (coefficientEquivFixed k X g).val = g 1 := rfl

/-- The original R-linear map acts on the same fixed vector on both sides. -/
def coefficientFunctorIsoFixed : coefficientFunctor k ≅ fixedFunctor k :=
  NatIso.ofComponents (fun X => (coefficientEquivFixed k X).toModuleIso) (fun f => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    rfl)

instance fixedFunctor_preservesFiniteLimits : PreservesFiniteLimits (fixedFunctor k) :=
  preservesFiniteLimits_of_natIso (coefficientFunctorIsoFixed k)

end ModuleCat.DualNumberCoinduction
