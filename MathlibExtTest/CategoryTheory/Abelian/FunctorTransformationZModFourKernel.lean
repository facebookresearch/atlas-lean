/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.FunctorTransformationZModFourProducts

/-!
# Actual nonzero kernel products and nonreflection under doubling

For the original `R = ZMod 4` retract `R ⊂ R²`, the upper matrix unit
has a native Ext-zero class in the actual source kernel. Its mixed product
through doubling is the nonzero class `2E₁₁`. A second target doubling
kills this same kernel class. The arbitrary-transformation naturality
square holds, while this actual target coefficient map is not injective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The original upper matrix unit gives an actual source-kernel Ext-zero class.**
For `R = ZMod 4`, `W = R`, `V = R²` and `i(x)=(x,0)`, the original
upper map `A(x₀,x₁)=(x₁,0)` satisfies `i ≫ A = 0`.

\([i][A]= 0, \quad k_A= [A]\in\ker R_i\).

Source: the original maps and native kernel definition.
-/
def upperKernel : sourceKernel firstRetract 0 V :=
  ⟨mk₀ upper, by
    change (mk₀ column).comp (mk₀ upper) (zero_add 0) = 0
    rw [mk₀_comp_mk₀]
    apply (mk₀_eq_zero_iff _).2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j
    fin_cases j <;> simp [column, upper, ModuleCat.hom_comp]⟩

/-- **The original mixed kernel product is `[A] · [τ_V] · [B]`.**
For `R = ZMod 4`, `V = R²`, the actual first-coordinate retract and
`τ=id+id`, native right Yoneda composition keeps this class in `ker R_i`.

\(\widetilde k= k_A[\tau_V][B]\in\ker R_i\).

Source: the actual native source-kernel product.
-/
def mixedKernelProduct : sourceKernel firstRetract 0 V :=
  sourceKernelRightComp firstRetract 0
    ((mk₀ (doubling.app V)).comp (mk₀ lower) (zero_add 0)) (zero_add 0) upperKernel

/-- **The original larger representative of the mixed kernel product is `upperLower`.**
Here `R = ZMod 4`, `V = R²`, `A=E₀₁`, `B=E₁₀` and `τ=id+id`.

\(\operatorname{val}(\widetilde k)= \xi_{AB}\).

Source: the actual native kernel-product definition.
-/
theorem mixedKernelProduct_val : mixedKernelProduct.val = upperLower := rfl

/-- **The actual mixed kernel product is nonzero over `R = ZMod 4`.**
For the original retract `R ⊂ R²`, its larger representative is the
proved nonzero Ext-zero class `2E₁₁`.

\(\widetilde k\ne0\).

Source: the actual nonzero mixed-product reader.
-/
theorem mixedKernelProduct_ne_zero : mixedKernelProduct ≠ 0 := by
  intro h
  exact upperLower_ne_zero (congrArg (fun k : sourceKernel firstRetract 0 V => k.val) h)

/-- **The original mixed kernel class satisfies the arbitrary-transformation product square.**
For `R = ZMod 4`, native identity exact functors and `τ=id+id`, its
larger representative equals target doubling of the original `[A]·[B]` kernel product.

\(\widetilde k= C_{\tau_V}(k_A[B])\).

Source: the new generic mixed kernel-product law on the actual client.
-/
theorem mixedKernelProduct_native_transformation :
    mixedKernelProduct.val =
      (sourceKernelCoefficient firstRetract 0 (doubling.app V)
        (sourceKernelRightComp firstRetract 0 (mk₀ lower) (zero_add 0) upperKernel)).val := by
  have h := TransformationInterchange.native_kernel_mixed_product_right
    doubling firstRetract upperKernel (mk₀ lower) (zero_add 0)
  have hv := congrArg
    (fun k : sourceKernel (firstRetract.map (𝟭 (ModuleCat R))) 0 V => k.val) h
  simpa only [id_mapExactFunctor] using hv

/-- **A second actual target doubling kills the same nonzero kernel product.**
For `R = ZMod 4` and the original retract `R ⊂ R²`, this is the
native coefficient map on `ker R_i`, with no assumed injectivity or isomorphism.

\(C_{\tau_V}(\widetilde k)= 0\).

Source: the proved original larger-class value.
-/
theorem mixedKernelProduct_second_doubling :
    sourceKernelCoefficient firstRetract 0 (doubling.app V) mixedKernelProduct = 0 := by
  apply Subtype.ext
  exact upperLower_second_doubling

/-- **The original target doubling map on the actual source kernel is not injective.**
For `R = ZMod 4` and `R ⊂ R²`, the nonzero mixed kernel class and `0`
have the same native coefficient image.

\(C_{\tau_V}:\ker R_i\to\ker R_i\text{ is not injective}\).

Source: the actual kernel class and its second-doubling value.
-/
theorem actual_kernel_coefficient_not_injective :
    ¬ Function.Injective (sourceKernelCoefficient firstRetract 0 (doubling.app V)) := by
  intro h
  apply mixedKernelProduct_ne_zero
  exact h (mixedKernelProduct_second_doubling.trans
    (sourceKernelCoefficient firstRetract 0 (doubling.app V)).map_zero.symm)

end CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests
