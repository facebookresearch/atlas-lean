/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractCoefficient

/-!
# Native Ext kernel comparisons under an actual retract square

For `f : X ⟶ X'` and `g : Y ⟶ Y'`, an actual `RetractArrow f g` supplies
both original splitting squares. Contravariant native precomposition by `g`
then maps the actual larger source kernels. In the original split coordinates
the comparison is diagonal, with the smaller comparison given by `f`.
Right Yoneda products and arbitrary target maps commute with this comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y X' Y' Z T : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
  (a : RetractArrow f g) (n : ℕ)

/-- **The original inclusion square transports native Ext restriction.**
For actual `a : RetractArrow f g` and `α : Ext Y' Z n`,
\(R_a(g^*\alpha)=f^*(R_{a'}\alpha)\).

Source: derived here.
-/
theorem sourceRestriction_comparison (α : Ext.{w} Y' Z n) :
    sourceRestriction a.left n Z ((mk₀ g).comp α (zero_add n)) =
      (mk₀ f).comp (sourceRestriction a.right n Z α) (zero_add n) := by
  change (mk₀ a.i.left).comp ((mk₀ g).comp α (zero_add n)) (zero_add n) =
    (mk₀ f).comp ((mk₀ a.i.right).comp α (zero_add n)) (zero_add n)
  rw [mk₀_comp_mk₀_assoc, a.i_w, ← mk₀_comp_mk₀_assoc]

/-- **The original projection square transports native Ext extension.**
For the same actual square and `β : Ext X' Z n`,
\(g^*(E_{a'}\beta)=E_a(f^*\beta)\).

Source: derived here.
-/
theorem sourceExtension_comparison (β : Ext.{w} X' Z n) :
    (mk₀ g).comp (sourceExtension a.right n Z β) (zero_add n) =
      sourceExtension a.left n Z ((mk₀ f).comp β (zero_add n)) := by
  change (mk₀ g).comp ((mk₀ a.r.right).comp β (zero_add n)) (zero_add n) =
    (mk₀ a.r.left).comp ((mk₀ f).comp β (zero_add n)) (zero_add n)
  rw [mk₀_comp_mk₀_assoc, ← a.r_w, ← mk₀_comp_mk₀_assoc]

/-- **An actual retract square maps original native Ext kernels.**
For `a : RetractArrow f g`, the map from \(\ker R_{a'}\) to \(\ker R_a\)
is the unchanged native precomposition \(g^*\).

Source: derived here.
-/
def sourceKernelComparison : sourceKernel a.right n Z →+ sourceKernel a.left n Z where
  toFun α := ⟨(mk₀ g).comp α.val (zero_add n), by
    change sourceRestriction a.left n Z ((mk₀ g).comp α.val (zero_add n)) = 0
    rw [sourceRestriction_comparison, α.property, comp_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact comp_zero (mk₀ g) Z n n (zero_add n)
  map_add' α β := by
    apply Subtype.ext
    exact comp_add (mk₀ g) α.val β.val (zero_add n)

/-- **The source-kernel comparison has the original native precomposition reader.**
For `α : ker R_{a'}`, its larger class is \([g]\smile\alpha.val\).

Source: derived here.
-/
@[simp]
theorem sourceKernelComparison_val (α : sourceKernel a.right n Z) :
    (sourceKernelComparison a n α).val = (mk₀ g).comp α.val (zero_add n) := rfl

/-- **Complementary projection commutes with the actual source comparison.**
For `a : RetractArrow f g` and `α : Ext Y' Z n`,
\(g^*_{\ker}(K_{a'}\alpha)=K_a(g^*\alpha)\).

Source: derived here.
-/
theorem sourceKernelPart_comparison (α : Ext.{w} Y' Z n) :
    sourceKernelComparison a n (sourceKernelPart a.right n Z α) =
      sourceKernelPart a.left n Z ((mk₀ g).comp α (zero_add n)) := by
  apply Subtype.ext
  change ((mk₀ g).precomp Z (zero_add n))
      (α - sourceExtension a.right n Z (sourceRestriction a.right n Z α)) =
    (mk₀ g).comp α (zero_add n) - sourceExtension a.left n Z
      (sourceRestriction a.left n Z ((mk₀ g).comp α (zero_add n)))
  rw [map_sub, sourceRestriction_comparison, sourceExtension_comparison]

/-- **The actual source comparison is diagonal in the original native split chart.**
For `α : Ext Y' Z n`, \(\Theta_a(g^*\alpha)=
(f^*(R_{a'}\alpha),g^*_{\ker}(K_{a'}\alpha))\).

Source: derived here.
-/
theorem sourceSplitEquiv_comparison (α : Ext.{w} Y' Z n) :
    sourceSplitEquiv a.left n Z ((mk₀ g).comp α (zero_add n)) =
      ((mk₀ f).comp (sourceRestriction a.right n Z α) (zero_add n),
        sourceKernelComparison a n (sourceKernelPart a.right n Z α)) := by
  apply Prod.ext
  · exact sourceRestriction_comparison a n α
  · exact (sourceKernelPart_comparison a n α).symm

/-- **The actual source-kernel comparison commutes with all right Yoneda products.**
For `α : ker R_{a'}` and `β : Ext Z T m`,
\(g^*_{\ker}(\alpha)\smile\beta=g^*_{\ker}(\alpha\smile\beta)\).

Source: derived here.
-/
theorem sourceKernelComparison_comp {m k : ℕ} (α : sourceKernel a.right n Z)
    (β : Ext.{w} Z T m) (h : n + m = k) :
    sourceKernelRightComp a.left n β h (sourceKernelComparison a n α) =
      sourceKernelComparison a k (sourceKernelRightComp a.right n β h α) := by
  apply Subtype.ext
  exact comp_assoc (mk₀ g) α.val β (zero_add n) h (by simpa using h)

/-- **Arbitrary target coefficients commute with the original source square.**
For `a : RetractArrow f g`, `t : Z ⟶ T` and `α : ker R_{a'}`, the two
orders of source precomposition and target postcomposition give the same class.

Source: derived here.
-/
theorem sourceKernelComparison_coefficient (t : Z ⟶ T) (α : sourceKernel a.right n Z) :
    sourceKernelCoefficient a.left n t (sourceKernelComparison a n α) =
      sourceKernelComparison a n (sourceKernelCoefficient a.right n t α) :=
  sourceKernelComparison_comp a n α (mk₀ t) (add_zero n)

end CategoryTheory.Abelian.Ext
