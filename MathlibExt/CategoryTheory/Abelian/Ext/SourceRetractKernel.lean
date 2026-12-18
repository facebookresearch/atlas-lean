/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetract
public import Mathlib.Algebra.Group.Subgroup.Basic
meta import Mathlib.Tactic.Abel

/-!
# The actual kernel component of native source restriction

For an actual source retract \(X\subset Y\), the native additive subgroup
\(\ker R\subset\operatorname{Ext}^n(Y,Z)\) has an explicit complementary projection
\(K(\alpha)=\alpha-E(R\alpha)\). The original native Ext group is therefore
additively equivalent to \(\operatorname{Ext}^n(X,Z)\times\ker R\).
The inverse sends \((\beta,k)\) to \(E\beta+k\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C} (r : Retract X Y) (n : ℕ)

/-- **The kernel is the native additive kernel of original restriction.**
For `r : Retract X Y`, target `Z` and degree `n`, use \(\ker R\subset Ext^n(Y,Z)\).

Source: derived here.
-/
abbrev sourceKernel (Z : C) : AddSubgroup (Ext.{w} Y Z n) :=
  (sourceRestriction r n Z).ker

/-- **The original complementary class is an additive kernel projection.**
For the same `r`, `Z` and `n`, set \(K\alpha=\alpha-E(R\alpha)\).
Membership in the actual kernel follows from \(RE=1\).

Source: derived here.
-/
def sourceKernelPart (Z : C) : Ext.{w} Y Z n →+ sourceKernel r n Z where
  toFun α := ⟨α - sourceExtension r n Z (sourceRestriction r n Z α), by
    change sourceRestriction r n Z
      (α - sourceExtension r n Z (sourceRestriction r n Z α)) = 0
    rw [map_sub, sourceRestriction_extension, sub_self]⟩
  map_zero' := by
    apply Subtype.ext
    simp only [map_zero, sub_zero]
  map_add' α β := by
    apply Subtype.ext
    change (α + β) - sourceExtension r n Z (sourceRestriction r n Z (α + β)) = _
    simp only [map_add]
    abel

/-- **The native kernel reader retains the original larger class.**
For `α : Ext Y Z n`, \((K\alpha).val=\alpha-E(R\alpha)\).

Source: derived here.
-/
@[simp]
theorem sourceKernelPart_val (α : Ext.{w} Y Z n) :
    (sourceKernelPart r n Z α).val =
      α - sourceExtension r n Z (sourceRestriction r n Z α) := rfl

/-- **The kernel projection fixes actual kernel classes.**
For `k : ker R`, \(K(k.val)=k\).

Source: derived here.
-/
@[simp]
theorem sourceKernelPart_kernel (k : sourceKernel r n Z) :
    sourceKernelPart r n Z k.val = k := by
  apply Subtype.ext
  change k.val - sourceExtension r n Z (sourceRestriction r n Z k.val) = k.val
  rw [k.property, map_zero, sub_zero]

/-- **Every original larger class has its smaller-plus-kernel decomposition.**
For `α : Ext Y Z n`, \(\alpha=E(R\alpha)+(K\alpha).val\).

Source: derived here.
-/
theorem sourceKernelPart_decomposition (α : Ext.{w} Y Z n) :
    α = sourceExtension r n Z (sourceRestriction r n Z α) +
      (sourceKernelPart r n Z α).val := by
  rw [sourceKernelPart_val]
  abel

/-- **An extended smaller class has zero complementary kernel part.**
For `β : Ext X Z n`, \(K(E\beta)=0\).

Source: derived here.
-/
@[simp]
theorem sourceKernelPart_extension (β : Ext.{w} X Z n) :
    sourceKernelPart r n Z (sourceExtension r n Z β) = 0 := by
  apply Subtype.ext
  change sourceExtension r n Z β -
    sourceExtension r n Z (sourceRestriction r n Z (sourceExtension r n Z β)) = 0
  rw [sourceRestriction_extension, sub_self]

/-- **The actual native Ext group has an earned additive product chart.**
For `r : Retract X Y`, target `Z` and degree `n`,
\(Ext^n(Y,Z)\simeq Ext^n(X,Z)\times\ker R\) by \(\alpha\mapsto(R\alpha,K\alpha)\).

Source: derived here.
-/
def sourceSplitEquiv (Z : C) :
    Ext.{w} Y Z n ≃+ (Ext.{w} X Z n × sourceKernel r n Z) where
  toFun α := (sourceRestriction r n Z α, sourceKernelPart r n Z α)
  invFun x := sourceExtension r n Z x.1 + x.2.val
  left_inv α := (sourceKernelPart_decomposition r n α).symm
  right_inv x := by
    apply Prod.ext
    · change sourceRestriction r n Z (sourceExtension r n Z x.1 + x.2.val) = x.1
      rw [map_add, sourceRestriction_extension, x.2.property, add_zero]
    · change sourceKernelPart r n Z (sourceExtension r n Z x.1 + x.2.val) = x.2
      rw [map_add, sourceKernelPart_extension, sourceKernelPart_kernel, zero_add]
  map_add' α β := by
    apply Prod.ext
    · exact map_add (sourceRestriction r n Z) α β
    · exact map_add (sourceKernelPart r n Z) α β

/-- **The product chart reads the original restriction and kernel projection.**
For `α : Ext Y Z n`, \(\Theta\alpha=(R\alpha,K\alpha)\).

Source: derived here.
-/
@[simp]
theorem sourceSplitEquiv_apply (α : Ext.{w} Y Z n) :
    sourceSplitEquiv r n Z α =
      (sourceRestriction r n Z α, sourceKernelPart r n Z α) := rfl

/-- **The inverse chart recombines the actual original classes.**
For `x : Ext X Z n × ker R`, \(\Theta^{-1}(x)=E(x.1)+x.2.val\).

Source: derived here.
-/
@[simp]
theorem sourceSplitEquiv_symm_apply (x : Ext.{w} X Z n × sourceKernel r n Z) :
    (sourceSplitEquiv r n Z).symm x = sourceExtension r n Z x.1 + x.2.val := rfl

/-- **A larger class vanishes exactly when both native components vanish.**
For `α : Ext Y Z n`, \(\alpha=0\iff R\alpha=0\land K\alpha=0\).

Source: derived here.
-/
theorem sourceSplitEquiv_zero_iff (α : Ext.{w} Y Z n) :
    α = 0 ↔ sourceRestriction r n Z α = 0 ∧ sourceKernelPart r n Z α = 0 := by
  constructor
  · rintro rfl
    exact ⟨map_zero _, map_zero _⟩
  · rintro ⟨hR, hK⟩
    apply (sourceSplitEquiv r n Z).injective
    change (sourceRestriction r n Z α, sourceKernelPart r n Z α) =
      (sourceRestriction r n Z 0, sourceKernelPart r n Z 0)
    simp only [hR, hK, map_zero]

/-- **Restriction is injective exactly when its actual complementary kernel is trivial.**
For `r`, `Z` and `n`, injectivity of \(R\) is equivalent to \(\ker R=\{0\}\).

Source: derived here.
-/
theorem sourceRestriction_injective_iff :
    Function.Injective (sourceRestriction r n Z) ↔
      ∀ k : sourceKernel r n Z, k = 0 := by
  constructor
  · intro h k
    apply Subtype.ext
    exact h (k.property.trans (map_zero _).symm)
  · intro h α β hab
    have hk := h (sourceKernelPart r n Z (α - β))
    have hR : sourceRestriction r n Z (α - β) = 0 := by
      rw [map_sub, hab, sub_self]
    have hz := (sourceSplitEquiv_zero_iff r n (α - β)).2 ⟨hR, hk⟩
    exact sub_eq_zero.mp hz

end CategoryTheory.Abelian.Ext
