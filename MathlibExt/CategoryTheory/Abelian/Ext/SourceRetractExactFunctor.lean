/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractCoefficient
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Native exact-functor transport of the actual source Ext kernel

An additive functor preserving finite limits and finite colimits has the native
`mapExactFunctor` operation on Ext. Such a functor transports the original retract,
restriction, extension and kernel projection. The actual split chart commutes
with that native map. The source and target category, Hom and Ext universes
remain independent. The transport here uses precisely the native exact-functor
hypotheses; arbitrary target coefficient maps were treated separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasExt.{w₃} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y Z T : C} (r : Retract X Y) (n : ℕ)

/-- **Native exact-functor transport preserves the original restriction equation.**
For the actual `r`, native exact `F` and `α : Ext Y Z n`,
\(R_{Fr}(F_*\alpha)=F_*(R_r\alpha)\).

Source: derived here.
-/
theorem sourceRestriction_mapExactFunctor (α : Ext.{w₁} Y Z n) :
    sourceRestriction (r.map F) n (F.obj Z) (α.mapExactFunctor F) =
      (sourceRestriction r n Z α).mapExactFunctor F := by
  change (mk₀ (F.map r.i)).comp (α.mapExactFunctor F) (zero_add n) =
    ((mk₀ r.i).comp α (zero_add n)).mapExactFunctor F
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀]

/-- **Native exact-functor transport preserves the original extension equation.**
For `β : Ext X Z n`, \(E_{Fr}(F_*\beta)=F_*(E_r\beta)\).

Source: derived here.
-/
theorem sourceExtension_mapExactFunctor (β : Ext.{w₁} X Z n) :
    sourceExtension (r.map F) n (F.obj Z) (β.mapExactFunctor F) =
      (sourceExtension r n Z β).mapExactFunctor F := by
  change (mk₀ (F.map r.r)).comp (β.mapExactFunctor F) (zero_add n) =
    ((mk₀ r.r).comp β (zero_add n)).mapExactFunctor F
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀]

/-- **The actual native Ext kernel has an earned exact-functor map.**
For `r`, `F`, `Z` and `n`, send \(k\in\ker R_r\) to \(F_*k\in\ker R_{Fr}\).

Source: derived here.
-/
def sourceKernelMapExactFunctor :
    sourceKernel r n Z →+ sourceKernel (r.map F) n (F.obj Z) where
  toFun k := ⟨k.val.mapExactFunctor F, by
    change sourceRestriction (r.map F) n (F.obj Z) (k.val.mapExactFunctor F) = 0
    rw [sourceRestriction_mapExactFunctor, k.property, mapExactFunctor_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact mapExactFunctor_zero F Y Z n
  map_add' k l := by
    apply Subtype.ext
    exact mapExactFunctor_add F k.val l.val

/-- **The exact-functor kernel reader is the unchanged native Ext transport.**
For `k : ker R_r`, \((F_*^{\ker}k).val=F_*(k.val)\).

Source: derived here.
-/
@[simp]
theorem sourceKernelMapExactFunctor_val (k : sourceKernel r n Z) :
    (sourceKernelMapExactFunctor F r n k).val = k.val.mapExactFunctor F := rfl

/-- **The actual complementary kernel projection commutes with native transport.**
For `α : Ext Y Z n`, \(F_*^{\ker}(K_r\alpha)=K_{Fr}(F_*\alpha)\).

Source: derived here.
-/
theorem sourceKernelPart_mapExactFunctor (α : Ext.{w₁} Y Z n) :
    sourceKernelMapExactFunctor F r n (sourceKernelPart r n Z α) =
      sourceKernelPart (r.map F) n (F.obj Z) (α.mapExactFunctor F) := by
  apply Subtype.ext
  change (F.mapExtAddHom Y Z n)
      (α - sourceExtension r n Z (sourceRestriction r n Z α)) =
    α.mapExactFunctor F - sourceExtension (r.map F) n (F.obj Z)
      (sourceRestriction (r.map F) n (F.obj Z) (α.mapExactFunctor F))
  rw [map_sub, sourceRestriction_mapExactFunctor, sourceExtension_mapExactFunctor] <;> rfl

/-- **The original native product chart is natural under an exact functor.**
For actual `r`, native exact `F` and `α : Ext Y Z n`,
\(\Theta_{Fr}(F_*\alpha)=(F_*(R_r\alpha),F_*^{\ker}(K_r\alpha))\).

Source: derived here.
-/
theorem sourceSplitEquiv_mapExactFunctor (α : Ext.{w₁} Y Z n) :
    sourceSplitEquiv (r.map F) n (F.obj Z) (α.mapExactFunctor F) =
      ((sourceRestriction r n Z α).mapExactFunctor F,
        sourceKernelMapExactFunctor F r n (sourceKernelPart r n Z α)) := by
  apply Prod.ext
  · exact sourceRestriction_mapExactFunctor F r n α
  · exact (sourceKernelPart_mapExactFunctor F r n α).symm

/-- **Native exact transport preserves every graded kernel Yoneda product.**
For `k : ker R_n(Z)`, `β : Ext Z T m` and `h : n + m = d`,
\(F_*^{\ker}(k\smile\beta)=F_*^{\ker}(k)\smile F_*\beta\).

Source: derived here.
-/
theorem sourceKernelMapExactFunctor_comp {m d : ℕ} (k : sourceKernel r n Z)
    (β : Ext.{w₁} Z T m) (h : n + m = d) :
    sourceKernelMapExactFunctor F r d (sourceKernelRightComp r n β h k) =
      sourceKernelRightComp (r.map F) n (β.mapExactFunctor F) h
        (sourceKernelMapExactFunctor F r n k) := by
  apply Subtype.ext
  exact mapExactFunctor_comp F k.val β h

/-- **Exact-functor kernel transport commutes with every original target map.**
For `g : Z ⟶ T` and `k : ker R_n(Z)`,
\(F_*^{\ker}(K(g)k)=K(Fg)(F_*^{\ker}k)\).

Source: derived here.
-/
theorem sourceKernelMapExactFunctor_coefficient (g : Z ⟶ T) (k : sourceKernel r n Z) :
    sourceKernelMapExactFunctor F r n (sourceKernelCoefficient r n g k) =
      sourceKernelCoefficient (r.map F) n (F.map g) (sourceKernelMapExactFunctor F r n k) := by
  apply Subtype.ext
  change (k.val.comp (mk₀ g) (add_zero n)).mapExactFunctor F = _
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀] <;> rfl

/-- **Composed native exact functors give composed actual kernel transports.**
For native exact `F : C ⥤ D`, `G : D ⥤ E` and `k : ker R_n(Z)`,
\((G\circ F)_*^{\ker}k=G_*^{\ker}(F_*^{\ker}k)\).

Source: derived here.
-/
theorem sourceKernelMapExactFunctor_functorComp
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (k : sourceKernel r n Z) :
    sourceKernelMapExactFunctor (F ⋙ G) r n k =
      sourceKernelMapExactFunctor G (r.map F) n (sourceKernelMapExactFunctor F r n k) := by
  apply Subtype.ext
  exact comp_mapExactFunctor k.val F G

end CategoryTheory.Abelian.Ext
