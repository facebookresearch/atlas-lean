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
# Quotient coextension and epsilon-fixed vectors

Let `k` be a field and `R = TrivSqZeroExt k k`. Give `k` its residue
`R`-module action through the first-coordinate projection `R → k`.
Coextension along this projection sends an `R`-module `X` to the
`k`-module `Hom_R(k,X)`.

Evaluation at one identifies this functor naturally with `ker(ε : X → X)`
in the underlying `k`-module. The inverse sends a fixed vector `x` to
`a ↦ a x`. This is a `k`-linear functor isomorphism and preserves
finite limits. Both module categories use the common carrier universe.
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

/-- Coextension along `R → k` computes `Hom_R(k,X)` as a `k`-module. -/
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

/-- An epsilon-fixed vector `x` of an `R`-module `X` defines the `R`-linear map `k → X`, `a ↦ a
x`, with residue action on `k`. -/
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

/-- For an `R`-module `X`, evaluation at one identifies quotient coextension with epsilon-fixed
vectors, with inverse `x ↦ (a ↦ a x)`. -/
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

/-- The quotient coextension and epsilon-fixed-vector functors on `R`-modules are naturally
isomorphic over `k`. -/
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
