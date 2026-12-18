/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractCoefficient

/-!
# Coherent native Ext coordinates for two original source retracts

For actual retracts \(X\subset Y\subset P\), native restriction along the composite
is the composition of the two original restrictions. The larger Ext group has
the explicit three-component chart \((R_1R_2\alpha,K_1R_2\alpha,K_2\alpha)\).
This chart uses native `AddEquiv.prodCongr` on the two previously earned charts.
Its recombination formula retains both original kernel inclusions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y P Z T : C} (r : Retract X Y) (s : Retract Y P) (n : ℕ)

/-- **Restriction along an actual retract tower is the original composed restriction.**
For `r : Retract X Y`, `s : Retract Y P` and `α : Ext P Z n`,
\(R_{rs}\alpha=R_r(R_s\alpha)\).

Source: derived here.
-/
theorem sourceRestriction_trans (α : Ext.{w} P Z n) :
    sourceRestriction (r.trans s) n Z α =
      sourceRestriction r n Z (sourceRestriction s n Z α) := by
  change (mk₀ (r.i ≫ s.i)).comp α (zero_add n) =
    (mk₀ r.i).comp ((mk₀ s.i).comp α (zero_add n)) (zero_add n)
  exact (mk₀_comp_mk₀_assoc r.i s.i α).symm

/-- **Extension along an actual retract tower is the original composed extension.**
For `β : Ext X Z n`, \(E_{rs}\beta=E_s(E_r\beta)\).

Source: derived here.
-/
theorem sourceExtension_trans (β : Ext.{w} X Z n) :
    sourceExtension (r.trans s) n Z β =
      sourceExtension s n Z (sourceExtension r n Z β) := by
  change (mk₀ (s.r ≫ r.r)).comp β (zero_add n) =
    (mk₀ s.r).comp ((mk₀ r.r).comp β (zero_add n)) (zero_add n)
  exact (mk₀_comp_mk₀_assoc s.r r.r β).symm

/-- **Two actual source retracts give an earned three-component Ext chart.**
For `r`, `s`, `Z` and `n`, the chart has target
\((Ext^n(X,Z)\times\ker R_r)\times\ker R_s\).

Source: derived here.
-/
def sourceTowerSplitEquiv (Z : C) :
    Ext.{w} P Z n ≃+ ((Ext.{w} X Z n × sourceKernel r n Z) × sourceKernel s n Z) :=
  (sourceSplitEquiv s n Z).trans
    (AddEquiv.prodCongr (sourceSplitEquiv r n Z) (AddEquiv.refl _))

/-- **The tower chart reads the two original restriction and kernel stages.**
For `α : Ext P Z n`, its coordinates are
\(((R_rR_s\alpha,K_rR_s\alpha),K_s\alpha)\).

Source: derived here.
-/
@[simp]
theorem sourceTowerSplitEquiv_apply (α : Ext.{w} P Z n) :
    sourceTowerSplitEquiv r s n Z α =
      ((sourceRestriction r n Z (sourceRestriction s n Z α),
        sourceKernelPart r n Z (sourceRestriction s n Z α)), sourceKernelPart s n Z α) := rfl

/-- **The inverse tower chart retains the original two-stage recombination.**
For `((β,k),l)` in the actual product, the inverse is \(E_s(E_r\beta+k.val)+l.val\).

Source: derived here.
-/
@[simp]
theorem sourceTowerSplitEquiv_symm_apply
    (x : (Ext.{w} X Z n × sourceKernel r n Z) × sourceKernel s n Z) :
    (sourceTowerSplitEquiv r s n Z).symm x =
      sourceExtension s n Z (sourceExtension r n Z x.1.1 + x.1.2.val) + x.2.val := rfl

/-- **Recombination along the tower agrees with the original composite extension.**
For the actual triple `((β,k),l)`, the larger class is
\(E_{rs}\beta+E_s(k.val)+l.val\).

Source: derived here.
-/
theorem sourceTowerSplitEquiv_symm_expanded
    (x : (Ext.{w} X Z n × sourceKernel r n Z) × sourceKernel s n Z) :
    (sourceTowerSplitEquiv r s n Z).symm x =
      sourceExtension (r.trans s) n Z x.1.1 +
        sourceExtension s n Z x.1.2.val + x.2.val := by
  rw [sourceTowerSplitEquiv_symm_apply, map_add, sourceExtension_trans]

/-- **The first tower coordinate is restriction along the actual composite retract.**
For `α : Ext P Z n`, \((\Theta_{r,s}\alpha).1.1=R_{rs}\alpha\).

Source: derived here.
-/
theorem sourceTowerSplitEquiv_first (α : Ext.{w} P Z n) :
    (sourceTowerSplitEquiv r s n Z α).1.1 = sourceRestriction (r.trans s) n Z α :=
  (sourceRestriction_trans r s n α).symm

/-- **All three tower components commute with arbitrary target morphisms.**
For `α : Ext P Z n` and `g : Z ⟶ T`, the original smaller and two kernel
coordinates transform by their respective native target coefficient maps.

Source: derived here.
-/
theorem sourceTowerSplitEquiv_coefficient (α : Ext.{w} P Z n) (g : Z ⟶ T) :
    sourceTowerSplitEquiv r s n T (α.comp (mk₀ g) (add_zero n)) =
      ((((sourceRestriction r n Z (sourceRestriction s n Z α)).comp
          (mk₀ g) (add_zero n)),
        sourceKernelCoefficient r n g
          (sourceKernelPart r n Z (sourceRestriction s n Z α))),
        sourceKernelCoefficient s n g (sourceKernelPart s n Z α)) := by
  apply Prod.ext
  · apply Prod.ext
    · change sourceRestriction r n T
        (sourceRestriction s n T (α.comp (mk₀ g) (add_zero n))) = _
      rw [sourceRestriction_comp, sourceRestriction_comp]
    · change sourceKernelPart r n T
        (sourceRestriction s n T (α.comp (mk₀ g) (add_zero n))) = _
      rw [sourceRestriction_comp]
      exact (sourceKernelPart_comp r _ (mk₀ g) (add_zero n)).symm
  · exact (sourceKernelPart_comp s α (mk₀ g) (add_zero n)).symm

end CategoryTheory.Abelian.Ext
