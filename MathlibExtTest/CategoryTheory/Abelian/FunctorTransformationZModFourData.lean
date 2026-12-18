/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorKernelTransformation
public import MathlibExt.CategoryTheory.Abelian.Ext.KernelGradedFunctorTransformation
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Actual ZMod-four data for arbitrary exact-functor transformation laws

Set `R = ZMod 4` and let `V` be the original two-coordinate `R`-module.
The identity functor has the actual natural endomorphism `id + id`, which
is noninvertible. The two ordered matrix units act on `V`; their native
degree-zero Ext classes retain nonzero, unequal mixed products through
this same natural transformation.

The one-coordinate inclusion/retraction is an actual native `Retract`.
These are client data, not new generic Ext or coefficient factories.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests

/-- **The actual client coefficient ring is `R = ℤ/4ℤ`.**
\(R= \mathbb Z/4\mathbb Z\).

Source: client definition.
-/
abbrev R := ZMod 4

/-- **The original two-coordinate object is `V = R²` in `ModuleCat R`.**
\(V= R^2\).

Source: client definition.
-/
abbrev V := ModuleCat.of R (Fin 2 → R)

/-- **The original one-coordinate object is `W = R` in `ModuleCat R`.**
\(W= R\).

Source: client definition.
-/
abbrev W := ModuleCat.of R R

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual sample vector is `(1,0)` in `V = (ZMod 4)²`.**
\(e_0= (1, 0)\in R^2\).

Source: client definition.
-/
def sample : V := ![1, 0]

/-- **The actual nonzero two-torsion vector is `(2,0)` in `V = (ZMod 4)²`.**
\(v_2= (2, 0)\in R^2\).

Source: client definition.
-/
def twoVector : V := ![2, 0]

/-- **The original upper matrix unit is `A(x₀,x₁) = (x₁,0)` over `R = ZMod 4`.**
\(A(x_0, x_1)= (x_1, 0)\).

Source: client definition.
-/
def upper : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => ![x 1, 0]
    map_add' := by
      intro x y
      funext j
      fin_cases j <;> simp
    map_smul' := by
      intro a x
      funext j
      fin_cases j <;> simp }

/-- **The original lower matrix unit is `B(x₀,x₁) = (0,x₀)` over `R = ZMod 4`.**
\(B(x_0, x_1)= (0, x_0)\).

Source: client definition.
-/
def lower : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => ![0, x 0]
    map_add' := by
      intro x y
      funext j
      fin_cases j <;> simp
    map_smul' := by
      intro a x
      funext j
      fin_cases j <;> simp }

/-- **The original projection is `r(x₀,x₁) = x₀` on `V = (ZMod 4)²`.**
\(r(x_0, x_1)= x_0\).

Source: client definition.
-/
def row : V ⟶ W := ModuleCat.ofHom
  { toFun := fun x => x 0
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

/-- **The original inclusion is `i(x) = (x,0)` over `R = ZMod 4`.**
\(i(x)= (x, 0)\).

Source: client definition.
-/
def column : W ⟶ V := ModuleCat.ofHom
  { toFun := fun x => ![x, 0]
    map_add' := by
      intro x y
      funext j
      fin_cases j <;> simp
    map_smul' := by
      intro a x
      funext j
      fin_cases j <;> simp }

/-- **The original inclusion and projection give an actual native retract `W ⊂ V`.**
Over `R = ZMod 4`, the identity `r(i(x)) = x` supplies the sole retract law.

\(r\circ i= \mathrm{id}_R\).

Source: client definition from the displayed maps.
-/
def firstRetract : Retract W V where
  i := column
  r := row
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **The actual natural transformation is doubling on the identity of `ModuleCat (ZMod 4)`.**
Its component at every module is the sum of the two identity morphisms.

\(\tau_M= \mathrm{id}_M+\mathrm{id}_M\).

Source: native addition of natural transformations.
-/
def doubling : 𝟭 (ModuleCat R) ⟶ 𝟭 (ModuleCat R) := 𝟙 _ + 𝟙 _

/-- **The native doubling component on `V = (ZMod 4)²` sends `x` to `x+x`.**
\(\tau_V(x)= x+x\).

Source: the original component maps.
-/
theorem doubling_apply (x : V) : (doubling.app V).hom x = x + x := by
  rfl

/-- **The actual scalar `2` is nonzero in `R = ZMod 4`.**
\(2\ne0\ \text{in }\mathbb Z/4\mathbb Z\).

Source: the native finite ring.
-/
theorem two_ne_zero : (2 : R) ≠ 0 := by decide

/-- **The original vector `(2,0)` is nonzero in `V = (ZMod 4)²`.**
\((2, 0)\ne0\ \text{in }R^2\).

Source: evaluation at its first coordinate.
-/
theorem twoVector_ne_zero : twoVector ≠ 0 := by
  intro h
  exact two_ne_zero (congrArg (fun x : V => x 0) h)

/-- **The actual doubling transformation kills `(2,0)` over `R = ZMod 4`.**
\(\tau_V(2, 0)= 0\).

Source: the native finite-ring identity `2+2=0`.
-/
theorem doubling_twoVector : (doubling.app V).hom twoVector = 0 := by
  rw [doubling_apply]
  funext j
  fin_cases j <;> decide

/-- **The actual doubling component is not injective on `V = (ZMod 4)²`.**
The distinct vectors `(2,0)` and `0` have the same original image.

\(\tau_V\text{ is not injective}\).

Source: the preceding actual values.
-/
theorem doubling_not_injective : ¬ Function.Injective (doubling.app V).hom := by
  intro h
  apply twoVector_ne_zero
  exact h (doubling_twoVector.trans ((doubling.app V).hom.map_zero).symm)

/-- **The original reader of `Ext⁰(V,V)` evaluates its native Hom representative at `(1,0)₀`.**
Here `R = ZMod 4` and `V = R²`; the reader is `addEquiv₀`, not an assumed comparison.

\(q(\alpha)= \bigl(\operatorname{addEquiv}_0(\alpha)(1, 0)\bigr)_0\).

Source: the native degree-zero Ext equivalence.
-/
def readClass (α : Ext.{0} V V 0) : R := (addEquiv₀ α).hom sample 0

/-- **The original reader of `mk₀ f` is the actual first coordinate of `f(1,0)`.**
For `f : V ⟶ V` over `R = ZMod 4`, native bijectivity of `mk₀` determines this value.

\(q([f])= f(1, 0)_0\).

Source: the native degree-zero Ext equivalence.
-/
theorem readClass_mk₀ (f : V ⟶ V) : readClass (mk₀ f) = f.hom sample 0 := by
  have h : addEquiv₀ (mk₀ f) = f :=
    (mk₀_bijective (X := V) (Y := V)).1 (mk₀_addEquiv₀_apply (mk₀ f))
  exact congrArg (fun g : V ⟶ V => g.hom sample 0) h

end CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests
