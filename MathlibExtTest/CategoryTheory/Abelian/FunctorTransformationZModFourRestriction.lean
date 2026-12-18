/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.FunctorTransformationZModFourProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.PostcompositionFunctorTransformation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Exact scalar restriction of the actual mixed Ext products

For `R = ZMod 4`, the native restriction along `ℤ → R` is additive and
preserves finite limits and colimits. It sends the original arbitrary
doubling transformation and both ordered matrix products to their actual
integer-module maps. Native Ext-zero readers retain their original `0`
and `2` values. No higher-degree scalar-restriction isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives
local instance : HasExt.{0} (ModuleCat.{0} ℤ) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual coefficient-ring change is the canonical `ℤ → ZMod 4`.**
\(b:\mathbb Z\to\mathbb Z/4\mathbb Z\).

Source: the native integer cast ring homomorphism.
-/
def baseRingMap : ℤ →+* R := Int.castRingHom R

/-- **The actual scalar restriction forgets to original integer modules.**
For `R = ZMod 4`, the native functor is `restrictScalars baseRingMap`.

\(H= \operatorname{Res}_b:\operatorname{Mod}(R)\to\operatorname{Mod}(\mathbb Z)\).

Source: the native scalar-restriction functor.
-/
abbrev baseChange : ModuleCat R ⥤ ModuleCat ℤ := ModuleCat.restrictScalars baseRingMap

/-- **The original restricted reader evaluates the native Ext-zero Hom representative.**
For the restricted object `baseChange(V)` with `V=(ZMod 4)²`, it reads
the first coordinate of the actual image of `(1,0)`.

\(q_H(\alpha)= \bigl(\operatorname{addEquiv}_0(\alpha)(1, 0)\bigr)_0\).

Source: the native degree-zero Ext equivalence in `ModuleCat ℤ`.
-/
def readBaseClass (α : Ext.{0} (baseChange.obj V) (baseChange.obj V) 0) : R :=
  (addEquiv₀ α).hom sample 0

/-- **The restricted reader of an original `mk₀ f` is `f(1,0)₀`.**
Here `f` is an integer-linear morphism on the restricted `V=(ZMod 4)²`.

\(q_H([f])= f(1, 0)_0\).

Source: the native bijectivity of `mk₀`.
-/
theorem readBaseClass_mk₀ (f : baseChange.obj V ⟶ baseChange.obj V) :
    readBaseClass (mk₀ f) = f.hom sample 0 := by
  have h : addEquiv₀ (mk₀ f) = f :=
    (mk₀_bijective (X := baseChange.obj V) (Y := baseChange.obj V)).1
      (mk₀_addEquiv₀_apply (mk₀ f))
  exact congrArg (fun g : baseChange.obj V ⟶ baseChange.obj V => g.hom sample 0) h

/-- **Exact scalar restriction retains the actual original Ext-zero reader.**
For `α : Ext⁰(V,V)` over `R = ZMod 4`, native exact transport along
`ℤ → R` has the same first-coordinate value as the original `α`.

\(q_H(H_*\alpha)= q(\alpha)\).

Source: the native exact-functor map of `mk₀` and original scalar restriction.
-/
theorem readBaseClass_native_change (α : Ext.{0} V V 0) :
    readBaseClass (α.mapExactFunctor baseChange) = readClass α := by
  obtain ⟨f, rfl⟩ := (mk₀_bijective (X := V) (Y := V)).2 α
  rw [mapExactFunctor_mk₀, readBaseClass_mk₀, readClass_mk₀]
  rfl

/-- **The first original mixed product still has restricted reader zero.**
For `V=(ZMod 4)²`, this is the exact scalar restriction of `[A]·[τ_V]·[B]`.

\(q_H(H_*\xi_{AB})= 0\).

Source: the actual native reader preservation and original product value.
-/
theorem upperLower_base_read : readBaseClass (upperLower.mapExactFunctor baseChange) = 0 := by
  rw [readBaseClass_native_change, upperLower_read]

/-- **The second original mixed product still has restricted reader `2`.**
For `V=(ZMod 4)²`, this is the exact scalar restriction of `[B]·[τ_V]·[A]`.

\(q_H(H_*\xi_{BA})= 2\).

Source: the actual native reader preservation and original product value.
-/
theorem lowerUpper_base_read : readBaseClass (lowerUpper.mapExactFunctor baseChange) = 2 := by
  rw [readBaseClass_native_change, lowerUpper_read]

/-- **The two ordered native Ext products remain unequal after exact scalar restriction.**
For `R = ZMod 4`, their original restricted reader values are `0` and `2`.

\(H_*\xi_{AB}\ne H_*\xi_{BA}\).

Source: the actual nonzero scalar and native reader values.
-/
theorem ordered_base_products_ne :
    upperLower.mapExactFunctor baseChange ≠ lowerUpper.mapExactFunctor baseChange := by
  intro h
  have hv := congrArg readBaseClass h
  rw [upperLower_base_read, lowerUpper_base_read] at hv
  exact two_ne_zero hv.symm

/-- **Exact scalar restriction retains the actual mixed-product transformation endpoint.**
For `R = ZMod 4`, `V=R²`, `A=E₀₁`, `B=E₁₀`, and doubling `τ`, the
native integer-module product uses `baseChange(τ_V)` with its original order.

\([H(A)][H(\tau_V)][H(B)]= H_*([A][B])[H(\tau_V)]\).

Source: the new exact-postcomposition product law on the actual client.
-/
theorem native_base_change_transformation :
    (mk₀ (baseChange.map upper)).comp
        ((mk₀ (baseChange.map (doubling.app V))).comp
          (mk₀ (baseChange.map lower)) (zero_add 0)) (zero_add 0) =
      (((mk₀ upper).comp (mk₀ lower) (zero_add 0)).mapExactFunctor baseChange).comp
        (mk₀ (baseChange.map (doubling.app V))) (add_zero 0) := by
  have h := TransformationInterchange.native_mixed_product_postcomposition_endpoint
    doubling baseChange (mk₀ upper) (mk₀ lower) (zero_add 0)
  simpa only [comp_mapExactFunctor, id_mapExactFunctor, mapExactFunctor_mk₀] using h

end CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests
