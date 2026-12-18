/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorTransformationInterchange
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractExactFunctor
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractComparison

/-!
# Actual source-kernel naturality under an exact-functor transformation

An arbitrary transformation `τ : F ⟶ G` carries an actual source retract to
the native retract of its two component arrows. Native target coefficient
postcomposition with `τ_Z` then agrees with original source precomposition
by `τ_Y` after the two exact-functor maps on Ext.

The same square holds on the original source kernels and complementary
classes. No transformation is assumed invertible, and no new kernel,
comparison, coefficient map or Ext factory is defined.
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
  (τ : F ⟶ G) {X Y Z : C} (r : Retract X Y) (n : ℕ)

/-- **The actual original source kernel commutes with an arbitrary exact-functor transformation.**
For `k : ker R_r`, target postcomposition by `τ_Z` after `F_*^ker`
equals the native `τ_Y` source comparison after `G_*^ker`.

\(C_{\tau_Z}(F_*^{\ker}k)= A_{\tau}(G_*^{\ker}k)\).

Source: derived here.
-/
theorem native_kernel_transformation (k : sourceKernel r n Z) :
    sourceKernelCoefficient (r.map F) n (τ.app Z) (sourceKernelMapExactFunctor F r n k) =
      sourceKernelComparison (NatTrans.retractArrowApp τ r) n
        (sourceKernelMapExactFunctor G r n k) := by
  apply Subtype.ext
  exact mapExactFunctor_comp_mk₀_natTransApp k.val τ

/-- **The original complementary class satisfies the actual transformed kernel square.**
For `α : Ext Y Z n`, both transformed kernel representatives are those
obtained from the same original `K_r α`.

\(C_{\tau_Z}\bigl(K_{Fr}(F_*\alpha)\bigr)= A_\tau\bigl(K_{Gr}(G_*\alpha)\bigr)\).

Source: derived here.
-/
theorem native_kernelPart_transformation (α : Ext.{wC} Y Z n) :
    sourceKernelCoefficient (r.map F) n (τ.app Z)
      (sourceKernelPart (r.map F) n (F.obj Z) (α.mapExactFunctor F)) =
      sourceKernelComparison (NatTrans.retractArrowApp τ r) n
        (sourceKernelPart (r.map G) n (G.obj Z) (α.mapExactFunctor G)) := by
  rw [← sourceKernelPart_mapExactFunctor, ← sourceKernelPart_mapExactFunctor]
  exact native_kernel_transformation τ r n (sourceKernelPart r n Z α)

/-- **The original restriction coordinate satisfies the actual native transformation square.**
For `α : Ext Y Z n`, the two smaller transformed classes are the native
changes of `R_r α`, with the original source component `τ_X`.

\(R_{Fr}(F_*\alpha)[\tau_Z]= [\tau_X]R_{Gr}(G_*\alpha)\).

Source: derived here.
-/
theorem native_restriction_transformation (α : Ext.{wC} Y Z n) :
    (sourceRestriction (r.map F) n (F.obj Z) (α.mapExactFunctor F)).comp
      (mk₀ (τ.app Z)) (add_zero n) =
      (mk₀ (τ.app X)).comp
        (sourceRestriction (r.map G) n (G.obj Z) (α.mapExactFunctor G)) (zero_add n) := by
  rw [sourceRestriction_mapExactFunctor, sourceRestriction_mapExactFunctor]
  exact mapExactFunctor_comp_mk₀_natTransApp (sourceRestriction r n Z α) τ

/-- **Both original split coordinates satisfy the same native transformation diagram.**
For `α : Ext Y Z n`, the smaller coordinate uses `τ_X` and the actual
kernel coordinate uses the native retract comparison of `τ_X,τ_Y`.

\(\bigl(R_{Fr}(F_*\alpha)[\tau_Z], C_{\tau_Z}K_{Fr}(F_*\alpha)\bigr)=
\bigl([\tau_X]R_{Gr}(G_*\alpha), A_\tau K_{Gr}(G_*\alpha)\bigr)\).

Source: derived here.
-/
theorem native_split_transformation (α : Ext.{wC} Y Z n) :
    (((sourceSplitEquiv (r.map F) n (F.obj Z) (α.mapExactFunctor F)).1).comp
        (mk₀ (τ.app Z)) (add_zero n),
      sourceKernelCoefficient (r.map F) n (τ.app Z)
        (sourceSplitEquiv (r.map F) n (F.obj Z) (α.mapExactFunctor F)).2) =
    ((mk₀ (τ.app X)).comp
        (sourceSplitEquiv (r.map G) n (G.obj Z) (α.mapExactFunctor G)).1 (zero_add n),
      sourceKernelComparison (NatTrans.retractArrowApp τ r) n
        (sourceSplitEquiv (r.map G) n (G.obj Z) (α.mapExactFunctor G)).2) := by
  apply Prod.ext
  · exact native_restriction_transformation τ r n α
  · exact native_kernelPart_transformation τ r n α

end CategoryTheory.Abelian.Ext.TransformationInterchange
