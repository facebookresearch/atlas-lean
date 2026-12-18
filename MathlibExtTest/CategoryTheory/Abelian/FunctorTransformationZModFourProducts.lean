/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.FunctorTransformationZModFourData

/-!
# Two unequal nonzero mixed Ext products through actual doubling

For `R = ZMod 4`, the two original matrix units `A,B` on `V = R²`
have native Ext-zero classes. Inserting the same noninvertible natural
doubling component gives the distinct products `2E₁₁` and `2E₀₀`.
Both are nonzero. Their sum is doubling, and a second target doubling
kills each product. These are actual native Ext classes and Hom readers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual ordered mixed product is `[A] · [τ_V] · [B]` in `Ext⁰(V,V)`.**
Here `R = ZMod 4`, `V = R²`, `A=E₀₁`, `B=E₁₀` and `τ=id+id`.
Native composition acts in the original category order.

\(\xi_{AB}= [A][\tau_V][B]\).

Source: client definition using native Yoneda composition.
-/
def upperLower : Ext.{0} V V 0 :=
  (mk₀ upper).comp ((mk₀ (doubling.app V)).comp (mk₀ lower) (zero_add 0)) (zero_add 0)

/-- **The second actual ordered mixed product is `[B] · [τ_V] · [A]`.**
Here `R = ZMod 4`, `V = R²`, `A=E₀₁`, `B=E₁₀` and `τ=id+id`.

\(\xi_{BA}= [B][\tau_V][A]\).

Source: client definition using native Yoneda composition.
-/
def lowerUpper : Ext.{0} V V 0 :=
  (mk₀ lower).comp ((mk₀ (doubling.app V)).comp (mk₀ upper) (zero_add 0)) (zero_add 0)

/-- **The first ordered Ext product is the original Hom composite `A ≫ τ_V ≫ B`.**
For `V = (ZMod 4)²`, native `mk₀` retains the displayed order.

\(\xi_{AB}= [B\circ\tau_V\circ A]= [2E_{11}]\).

Source: native degree-zero Yoneda composition.
-/
theorem upperLower_mk₀ : upperLower = mk₀ (upper ≫ doubling.app V ≫ lower) := by
  unfold upperLower
  rw [mk₀_comp_mk₀, mk₀_comp_mk₀]

/-- **The second ordered Ext product is the original Hom composite `B ≫ τ_V ≫ A`.**
For `V = (ZMod 4)²`, native `mk₀` retains the displayed order.

\(\xi_{BA}= [A\circ\tau_V\circ B]= [2E_{00}]\).

Source: native degree-zero Yoneda composition.
-/
theorem lowerUpper_mk₀ : lowerUpper = mk₀ (lower ≫ doubling.app V ≫ upper) := by
  unfold lowerUpper
  rw [mk₀_comp_mk₀, mk₀_comp_mk₀]

/-- **The original first-coordinate reader of `[A] · [τ_V] · [B]` is zero.**
For `R = ZMod 4`, `V = R²` and sample `(1,0)`, the actual image is zero.

\(q(\xi_{AB})= 0\).

Source: the displayed original linear maps.
-/
theorem upperLower_read : readClass upperLower = 0 := by
  rw [upperLower_mk₀, readClass_mk₀]
  rfl

/-- **The original first-coordinate reader of `[B] · [τ_V] · [A]` is `2`.**
For `R = ZMod 4`, `V = R²` and sample `(1,0)`, its image is `(2,0)`.

\(q(\xi_{BA})= 2\).

Source: the displayed original linear maps.
-/
theorem lowerUpper_read : readClass lowerUpper = 2 := by
  rw [lowerUpper_mk₀, readClass_mk₀]
  change (1 : R) + 1 = 2
  decide

/-- **The two actual native Ext products are unequal over `R = ZMod 4`.**
For `V = R²`, their original first-coordinate values at `(1,0)` are `0` and `2`.

\(\xi_{AB}\ne\xi_{BA}\).

Source: the original nonzero scalar and reader values.
-/
theorem ordered_products_ne : upperLower ≠ lowerUpper := by
  intro h
  have hv := congrArg readClass h
  rw [upperLower_read, lowerUpper_read] at hv
  exact two_ne_zero hv.symm

/-- **The actual second-coordinate sample reader uses `(0,1)` in `V = (ZMod 4)²`.**
For `α : Ext⁰(V,V)`, it evaluates the native Hom representative at this original sample.

\(q_1(\alpha)= \bigl(\operatorname{addEquiv}_0(\alpha)(0, 1)\bigr)_1\).

Source: the native degree-zero Ext equivalence.
-/
def readSecondClass (α : Ext.{0} V V 0) : R := (addEquiv₀ α).hom ![0, 1] 1

/-- **The original second-coordinate reader of `mk₀ f` is `f(0,1)₁`.**
For `f : V ⟶ V` and `R = ZMod 4`, native bijectivity fixes this representative.

\(q_1([f])= f(0, 1)_1\).

Source: the native degree-zero Ext equivalence.
-/
theorem readSecondClass_mk₀ (f : V ⟶ V) :
    readSecondClass (mk₀ f) = f.hom ![0, 1] 1 := by
  have h : addEquiv₀ (mk₀ f) = f :=
    (mk₀_bijective (X := V) (Y := V)).1 (mk₀_addEquiv₀_apply (mk₀ f))
  exact congrArg (fun g : V ⟶ V => g.hom ![0, 1] 1) h

/-- **The original second-coordinate value of `[A] · [τ_V] · [B]` is `2`.**
For `V = (ZMod 4)²`, the original sample `(0,1)` maps to `(0,2)`.

\(q_1(\xi_{AB})= 2\).

Source: the displayed original linear maps.
-/
theorem upperLower_second_read : readSecondClass upperLower = 2 := by
  rw [upperLower_mk₀, readSecondClass_mk₀]
  change (1 : R) + 1 = 2
  decide

/-- **The actual first ordered mixed Ext product is nonzero over `R = ZMod 4`.**
For `V = R²`, its original second-coordinate value is the nonzero scalar `2`.

\(\xi_{AB}\ne0\).

Source: the original reader and native zero class.
-/
theorem upperLower_ne_zero : upperLower ≠ 0 := by
  intro h
  have hv := congrArg readSecondClass h
  rw [upperLower_second_read, ← mk₀_zero (X := V) (Y := V), readSecondClass_mk₀] at hv
  exact two_ne_zero hv

/-- **The actual second ordered mixed Ext product is nonzero over `R = ZMod 4`.**
For `V = R²`, its original first-coordinate value is the nonzero scalar `2`.

\(\xi_{BA}\ne0\).

Source: the original reader and native zero class.
-/
theorem lowerUpper_ne_zero : lowerUpper ≠ 0 := by
  intro h
  have hv := congrArg readClass h
  rw [lowerUpper_read, ← mk₀_zero (X := V) (Y := V), readClass_mk₀] at hv
  exact two_ne_zero hv

/-- **The sum of the two actual ordered products is the native doubling class.**
For `V = (ZMod 4)²`, `2E₁₁ + 2E₀₀ = 2id` is an original Hom identity.

\(\xi_{AB}+\xi_{BA}= [\tau_V]\).

Source: the original matrix-unit maps and native additivity of `mk₀`.
-/
theorem ordered_products_add : upperLower + lowerUpper = mk₀ (doubling.app V) := by
  rw [upperLower_mk₀, lowerUpper_mk₀, ← mk₀_add]
  apply congrArg (fun f : V ⟶ V => mk₀ f)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j
  fin_cases j <;> simp [upper, lower, doubling, ModuleCat.hom_comp]

/-- **The actual first ordered product satisfies the new native middle-transformation law.**
For `R = ZMod 4`, native identity exact functors carry `[A] · [τ_V] · [B]`
to `[A ≫ B] · [τ_V]`, retaining the actual noninvertible `τ=id+id`.

\([A][\tau_V][B]= [A][B][\tau_V]\).

Source: the new generic product law instantiated on the original client.
-/
theorem upperLower_native_transformation :
    upperLower = ((mk₀ upper).comp (mk₀ lower) (zero_add 0)).comp
      (mk₀ (doubling.app V)) (add_zero 0) := by
  have h := TransformationInterchange.native_middle_transformation_right
    doubling (mk₀ upper) (mk₀ lower) (zero_add 0)
  simpa only [id_mapExactFunctor] using h

/-- **A second actual target doubling kills the nonzero first mixed Ext product.**
For `V = (ZMod 4)²`, the original Hom composite has coefficient `4`.
The statement concerns native target postcomposition, not an assumed reflection property.

\(\xi_{AB}[\tau_V]= 0\).

Source: the original finite-ring maps.
-/
theorem upperLower_second_doubling :
    upperLower.comp (mk₀ (doubling.app V)) (add_zero 0) = 0 := by
  rw [upperLower_mk₀, mk₀_comp_mk₀]
  apply (mk₀_eq_zero_iff _).2
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j
  fin_cases j
  · rfl
  · change (x 1 + x 1) + (x 1 + x 1) = 0
    have h : ∀ a : R, (a + a) + (a + a) = 0 := by
      intro a
      fin_cases a <;> decide
    exact h (x 1)

end CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests
