/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorKernelTransformation
public import MathlibExt.CategoryTheory.Abelian.Ext.GradedFunctorTransformationInterchange
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractYoneda

/-!
# Mixed graded products on the actual source kernel

For an original source retract `r : Retract X Y`, exact additive functors
`F,G` and arbitrary `τ : F ⟶ G`, the kernel coordinate of a native Ext
class has the same mixed Yoneda interchange as the original larger class.
The actual kernel comes from `r`; the target change uses `τ_Z`, and the
source change uses the native retract comparison of `τ_X,τ_Y`.

No kernel object, kernel equivalence, map factory or multiplicative
coefficient refinement is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G) {X Y Z T : C} (r : Retract X Y)

/-- **The actual kernel product changes its middle exact functor without changing its class.**
For `k : ker R_r` of degree `p`, `β : Ext Z T q` and `h : p + q = n`,
the mixed product `F_*k · [τ_Z] · G_*β` equals target change by `τ_T`
of the original `F_*(k · β)` kernel class.

\(F_*^{\ker}k[\tau_Z]G_*\beta= C_{\tau_T}\bigl(F_*^{\ker}(k\beta)\bigr)\).

Source: derived here.
-/
theorem native_kernel_mixed_product_right {p q n : ℕ}
    (k : sourceKernel r p Z) (β : Ext.{wC} Z T q) (h : p + q = n) :
    sourceKernelRightComp (r.map F) p
        ((mk₀ (τ.app Z)).comp (β.mapExactFunctor G) (zero_add q)) h
        (sourceKernelMapExactFunctor F r p k) =
      sourceKernelCoefficient (r.map F) n (τ.app T)
        (sourceKernelMapExactFunctor F r n (sourceKernelRightComp r p β h k)) := by
  apply Subtype.ext
  exact native_middle_transformation_right τ k.val β h

/-- **The same kernel product retains the actual source transformation comparison.**
For `k : ker R_r` of degree `p` and `β : Ext Z T q`, target change by
`τ_Z` before right product by `Gβ` equals the native retract comparison
after `G_*(k · β)` in the actual degree `n = p + q`.

\(C_{\tau_Z}(F_*^{\ker}k)G_*\beta= A_\tau\bigl(G_*^{\ker}(k\beta)\bigr)\).

Source: derived here.
-/
theorem native_kernel_mixed_product_left {p q n : ℕ}
    (k : sourceKernel r p Z) (β : Ext.{wC} Z T q) (h : p + q = n) :
    sourceKernelRightComp (r.map F) p (β.mapExactFunctor G) h
        (sourceKernelCoefficient (r.map F) p (τ.app Z)
          (sourceKernelMapExactFunctor F r p k)) =
      sourceKernelComparison (NatTrans.retractArrowApp τ r) n
        (sourceKernelMapExactFunctor G r n (sourceKernelRightComp r p β h k)) := by
  apply Subtype.ext
  exact native_middle_transformation_left τ k.val β h

/-- **The actual kernel comparison agrees with the middle-transformation product.**
For the same original `r,k,β`, mixed product through `τ_Z` equals right
product by `Gβ` after the actual source comparison of `G_*k`.

\(F_*^{\ker}k[\tau_Z]G_*\beta= A_\tau(G_*^{\ker}k)G_*\beta\).

Source: derived here.
-/
theorem native_kernel_mixed_product_comparison {p q n : ℕ}
    (k : sourceKernel r p Z) (β : Ext.{wC} Z T q) (h : p + q = n) :
    sourceKernelRightComp (r.map F) p
        ((mk₀ (τ.app Z)).comp (β.mapExactFunctor G) (zero_add q)) h
        (sourceKernelMapExactFunctor F r p k) =
      sourceKernelRightComp (r.map F) p (β.mapExactFunctor G) h
        (sourceKernelComparison (NatTrans.retractArrowApp τ r) p
          (sourceKernelMapExactFunctor G r p k)) := by
  rw [← native_kernel_transformation τ r p k]
  apply Subtype.ext
  exact native_middle_transformation_two_sides τ k.val β h

/-- **The original complementary coordinate has the actual mixed graded product.**
For `α : Ext Y Z p`, the kernel factor is the original `K_r α` and
the mixed product with `β : Ext Z T q` represents `F_*(K_r α · β)`
after target coefficient change by `τ_T`.

\(F_*^{\ker}(K_r\alpha)[\tau_Z]G_*\beta= C_{\tau_T}\bigl(F_*^{\ker}((K_r\alpha)\beta)\bigr)\).

Source: derived here.
-/
theorem native_kernelPart_mixed_product {p q n : ℕ}
    (α : Ext.{wC} Y Z p) (β : Ext.{wC} Z T q) (h : p + q = n) :
    sourceKernelRightComp (r.map F) p
        ((mk₀ (τ.app Z)).comp (β.mapExactFunctor G) (zero_add q)) h
        (sourceKernelPart (r.map F) p (F.obj Z) (α.mapExactFunctor F)) =
      sourceKernelCoefficient (r.map F) n (τ.app T)
        (sourceKernelMapExactFunctor F r n
          (sourceKernelRightComp r p β h (sourceKernelPart r p Z α))) := by
  rw [← sourceKernelPart_mapExactFunctor]
  exact native_kernel_mixed_product_right τ r (sourceKernelPart r p Z α) β h

/-- **The zero transformation annihilates every actual mixed kernel product.**
For the original `r,k,β` of degrees `p,q`, the middle component of
`0 : F ⟶ G` is zero, so the mixed product is the zero kernel class.

\(F_*^{\ker}k[0]G_*\beta= 0\).

Source: derived here.
-/
theorem native_kernel_mixed_product_zero {p q n : ℕ}
    (k : sourceKernel r p Z) (β : Ext.{wC} Z T q) (h : p + q = n) :
    sourceKernelRightComp (r.map F) p
      ((mk₀ ((0 : F ⟶ G).app Z)).comp (β.mapExactFunctor G) (zero_add q)) h
      (sourceKernelMapExactFunctor F r p k) = 0 := by
  apply Subtype.ext
  exact native_mixed_product_zero_transformation k.val β h

end CategoryTheory.Abelian.Ext.TransformationInterchange
