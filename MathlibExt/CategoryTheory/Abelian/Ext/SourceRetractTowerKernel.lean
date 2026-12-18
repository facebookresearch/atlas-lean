/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractTower

/-!
# The native kernel of composite source restriction

For actual retracts \(X\subset Y\subset P\), the kernel of the original composite
restriction decomposes as \(\ker R_r\times\ker R_s\). The original larger class
maps to \((R_s\alpha,K_s\alpha)\); its inverse is \(E_sk+l\).
The first component is in the smaller kernel because the original composite
restriction vanishes. This is an all-degree native Ext decomposition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y P Z : C} (r : Retract X Y) (s : Retract Y P) (n : ℕ)

/-- **An original composite-kernel class restricts to the actual first kernel.**
For `k : ker R_{rs}`, the smaller component is \(R_s(k.val)\in\ker R_r\).

Source: derived here.
-/
def sourceTowerKernelFirst (Z : C) :
    sourceKernel (r.trans s) n Z →+ sourceKernel r n Z where
  toFun k := ⟨sourceRestriction s n Z k.val, by
    change sourceRestriction r n Z (sourceRestriction s n Z k.val) = 0
    rw [← sourceRestriction_trans]
    exact k.property⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (sourceRestriction s n Z)
  map_add' k l := by
    apply Subtype.ext
    exact map_add (sourceRestriction s n Z) k.val l.val

/-- **The composite source kernel has its original two-kernel additive chart.**
For the actual `r`, `s`, `Z` and `n`,
\(\ker R_{rs}\simeq\ker R_r\times\ker R_s\) by \(k\mapsto(R_sk,K_sk)\).

Source: derived here.
-/
def sourceTowerKernelEquiv (Z : C) :
    sourceKernel (r.trans s) n Z ≃+ (sourceKernel r n Z × sourceKernel s n Z) where
  toFun k := (sourceTowerKernelFirst r s n Z k, sourceKernelPart s n Z k.val)
  invFun x := ⟨sourceExtension s n Z x.1.val + x.2.val, by
    change sourceRestriction (r.trans s) n Z
      (sourceExtension s n Z x.1.val + x.2.val) = 0
    rw [sourceRestriction_trans, map_add, sourceRestriction_extension, x.2.property,
      add_zero]
    exact x.1.property⟩
  left_inv k := by
    apply Subtype.ext
    exact (sourceKernelPart_decomposition s n k.val).symm
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change sourceRestriction s n Z (sourceExtension s n Z x.1.val + x.2.val) = x.1.val
      rw [map_add, sourceRestriction_extension, x.2.property, add_zero]
    · change sourceKernelPart s n Z (sourceExtension s n Z x.1.val + x.2.val) = x.2
      rw [map_add, sourceKernelPart_extension, sourceKernelPart_kernel, zero_add]
  map_add' k l := by
    apply Prod.ext
    · exact map_add (sourceTowerKernelFirst r s n Z) k l
    · exact map_add (sourceKernelPart s n Z) k.val l.val

/-- **The composite-kernel chart reads the original two kernel components.**
For `k : ker R_{rs}`, \(\Theta_{\ker}k=(R_sk,K_sk)\), with native subtype witnesses.

Source: derived here.
-/
@[simp]
theorem sourceTowerKernelEquiv_apply (k : sourceKernel (r.trans s) n Z) :
    sourceTowerKernelEquiv r s n Z k =
      (sourceTowerKernelFirst r s n Z k, sourceKernelPart s n Z k.val) := rfl

/-- **The composite-kernel inverse retains the actual original extension and inclusion.**
For `(k,l) : ker R_r × ker R_s`, its original class is \(E_s(k.val)+l.val\).

Source: derived here.
-/
@[simp]
theorem sourceTowerKernelEquiv_symm_val (x : sourceKernel r n Z × sourceKernel s n Z) :
    ((sourceTowerKernelEquiv r s n Z).symm x).val =
      sourceExtension s n Z x.1.val + x.2.val := rfl

/-- **The original tower-kernel decomposition has no extra vanishing premise.**
For `k : ker R_{rs}`, \(k.val=E_s(R_sk)+(K_sk).val\).

Source: derived here.
-/
theorem sourceTowerKernel_decomposition (k : sourceKernel (r.trans s) n Z) :
    k.val = sourceExtension s n Z (sourceTowerKernelFirst r s n Z k).val +
      (sourceKernelPart s n Z k.val).val :=
  sourceKernelPart_decomposition s n k.val

end CategoryTheory.Abelian.Ext
