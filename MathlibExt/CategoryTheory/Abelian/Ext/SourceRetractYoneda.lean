/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractKernel
meta import Lean.Elab.Tactic.Omega

/-!
# Positive-degree Yoneda products on the actual source kernel

Let `r : Retract X Y` in an abelian category with native small Ext groups.
The right product by \(\beta\in Ext^m(Z,T)\) sends the actual subgroup
\(\ker(R:Ext^n(Y,Z)\to Ext^n(X,Z))\) into the kernel in degree \(n+m\).
Both coordinates of the original split chart commute with this product.
All associativity equations use the original native degree witnesses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped BigOperators

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z T U : C} (r : Retract X Y)

/-- **A right Yoneda product preserves the actual source kernel.**
For `β : Ext Z T m` and `h : n + m = k`, the map is
\(\alpha\mapsto\alpha\smile\beta:\ker R_n\to\ker R_k\).

Source: derived here.
-/
def sourceKernelRightComp (n : ℕ) {m k : ℕ} (β : Ext.{w} Z T m)
    (h : n + m = k) : sourceKernel r n Z →+ sourceKernel r k T where
  toFun α := ⟨α.val.comp β h, by
    change sourceRestriction r k T (α.val.comp β h) = 0
    rw [sourceRestriction_comp, α.property, zero_comp]⟩
  map_zero' := by
    apply Subtype.ext
    exact zero_comp Y n β k h
  map_add' α α' := by
    apply Subtype.ext
    exact add_comp α.val α'.val β h

/-- **The product reader is the unchanged native Ext product.**
For `α : ker R_n`, \((\alpha\smile_{\ker}\beta).val=\alpha.val\smile\beta\).

Source: derived here.
-/
@[simp]
theorem sourceKernelRightComp_val (n : ℕ) {m k : ℕ} (β : Ext.{w} Z T m)
    (h : n + m = k) (α : sourceKernel r n Z) :
    (sourceKernelRightComp r n β h α).val = α.val.comp β h := rfl

/-- **The complementary class commutes with positive-degree right multiplication.**
For `α : Ext Y Z n`, `β : Ext Z T m` and `h : n + m = k`,
\(K(\alpha)\smile_{\ker}\beta=K(\alpha\smile\beta)\).

Source: derived here.
-/
theorem sourceKernelPart_comp {n m k : ℕ} (α : Ext.{w} Y Z n)
    (β : Ext.{w} Z T m) (h : n + m = k) :
    sourceKernelRightComp r n β h (sourceKernelPart r n Z α) =
      sourceKernelPart r k T (α.comp β h) := by
  apply Subtype.ext
  change (β.postcomp Y h)
      (α - sourceExtension r n Z (sourceRestriction r n Z α)) =
    α.comp β h - sourceExtension r k T (sourceRestriction r k T (α.comp β h))
  rw [map_sub, sourceRestriction_comp, sourceExtension_comp]

/-- **The actual split chart transports the whole graded right product.**
For `r`, `α : Ext Y Z n`, `β : Ext Z T m` and `h : n + m = k`,
\(\Theta(\alpha\smile\beta)=(R\alpha\smile\beta,K\alpha\smile_{\ker}\beta)\).

Source: derived here.
-/
theorem sourceSplitEquiv_comp {n m k : ℕ} (α : Ext.{w} Y Z n)
    (β : Ext.{w} Z T m) (h : n + m = k) :
    sourceSplitEquiv r k T (α.comp β h) =
      ((sourceRestriction r n Z α).comp β h,
        sourceKernelRightComp r n β h (sourceKernelPart r n Z α)) := by
  apply Prod.ext
  · exact sourceRestriction_comp r n α β h
  · exact (sourceKernelPart_comp r α β h).symm

/-- **Kernel multiplication is associative with the original degree equalities.**
For `α : ker R_a`, `β : Ext Z T b` and `γ : Ext T U c`,
\((\alpha\smile_{\ker}\beta)\smile_{\ker}\gamma=
\alpha\smile_{\ker}(\beta\smile\gamma)\).

Source: derived here.
-/
theorem sourceKernelRightComp_assoc {a b c ab bc abc : ℕ}
    (α : sourceKernel r a Z) (β : Ext.{w} Z T b) (γ : Ext.{w} T U c)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    sourceKernelRightComp r ab γ (show ab + c = abc by omega)
        (sourceKernelRightComp r a β hab α) =
      sourceKernelRightComp r a (β.comp γ hbc) (show a + bc = abc by omega) α := by
  apply Subtype.ext
  exact comp_assoc α.val β γ hab hbc h

/-- **The native identity coefficient fixes every actual kernel class.**
For `α : ker R_n`, \(\alpha\smile_{\ker}[1_Z]=\alpha\).

Source: derived here.
-/
@[simp]
theorem sourceKernelRightComp_id (n : ℕ) (α : sourceKernel r n Z) :
    sourceKernelRightComp r n (mk₀ (𝟙 Z)) (add_zero n) α = α := by
  apply Subtype.ext
  exact comp_mk₀_id α.val

/-- **Zero right coefficients annihilate the original kernel.**
For `α : ker R_n` and `h : n + m = k`, \(\alpha\smile_{\ker}0=0\).

Source: derived here.
-/
@[simp]
theorem sourceKernelRightComp_zero (n m k : ℕ) (h : n + m = k)
    (α : sourceKernel r n Z) :
    sourceKernelRightComp r n (0 : Ext.{w} Z T m) h α = 0 := by
  apply Subtype.ext
  exact comp_zero α.val T m k h

/-- **The product is additive in the right Ext coefficient.**
For `α : ker R_n` and `β,γ : Ext Z T m`,
\(\alpha\smile_{\ker}(\beta+\gamma)=
\alpha\smile_{\ker}\beta+\alpha\smile_{\ker}\gamma\).

Source: derived here.
-/
theorem sourceKernelRightComp_add {n m k : ℕ} (α : sourceKernel r n Z)
    (β γ : Ext.{w} Z T m) (h : n + m = k) :
    sourceKernelRightComp r n (β + γ) h α =
      sourceKernelRightComp r n β h α + sourceKernelRightComp r n γ h α := by
  apply Subtype.ext
  exact comp_add α.val β γ h

/-- **A finite right sum remains the original finite sum in the kernel.**
For a finite family `β i : Ext Z T m` and `α : ker R_n`,
\(\alpha\smile_{\ker}\sum_i\beta_i=\sum_i\alpha\smile_{\ker}\beta_i\).

Source: derived here.
-/
theorem sourceKernelRightComp_sum {n m k : ℕ} {ι : Type*} [Fintype ι]
    (α : sourceKernel r n Z) (β : ι → Ext.{w} Z T m) (h : n + m = k) :
    sourceKernelRightComp r n (∑ i, β i) h α =
      ∑ i, sourceKernelRightComp r n (β i) h α := by
  let F : Ext.{w} Z T m →+ sourceKernel r k T :=
    AddMonoidHom.mk' (fun γ => sourceKernelRightComp r n γ h α)
      (fun γ δ => sourceKernelRightComp_add r α γ δ h)
  exact map_sum F β Finset.univ

end CategoryTheory.Abelian.Ext
