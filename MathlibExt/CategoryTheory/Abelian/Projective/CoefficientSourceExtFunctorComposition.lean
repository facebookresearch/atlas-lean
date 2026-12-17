/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtAction
public import
  MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyFunctorTransport

/-!
# Composition of coefficient functors in source-End actions

Let $F:\mathcal C\to\mathcal D$ and $H:\mathcal D\to\mathcal E$ be additive functors
preserving homology and projectives, with $H$ exact. A natural coefficient
endomorphism $a$ of $F$ maps to $H(a)$ on $HF$. The actual given-model source-End
action commutes with the map on Ext induced by $H$.

The source and target comparison maps are the original mapped augmented maps,
combined with the existing composition comparisons. The same equality retains
target morphisms, right Yoneda products and every source coefficient power.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w w' u v u' v' u'' v''

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w'} E]
variable {F : C ⥤ D} [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable (H : D ⥤ E) [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]
variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]
variable {X : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution (F.obj X))
variable (ψ : ProjectiveResolution.Hom Q (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P) Q (𝟙 (F.obj X)))
variable {M N : D}

/-- For an additive exact coefficient functor $H$ preserving projectives, the Ext
map induced by $H$ intertwines the actual source-End action of
$a\in\operatorname{End}(F)^{\mathrm{op}}$
with the action of $H(a)$ on the original mapped comparison models.

Source: derived here.
-/
theorem coefficientSourceExtAction_mapExactFunctor (a : (End F)ᵐᵒᵖ) (n : ℕ)
    (ξ : Ext.{w} (F.obj X) M n) :
    (coefficientSourceExtAction P Q ψ φ M n a ξ).mapExactFunctor H =
      coefficientSourceExtAction P (H.mapProjectiveResolution Q)
        (coefficientCompositeReverseHom H P Q ψ)
        (coefficientCompositeForwardHom H P Q φ) (H.obj M) n
        (MulOpposite.op (End.of (Functor.whiskerRight a.unop.asHom H)))
        (ξ.mapExactFunctor H) :=
  coefficientCompositeConjugate_chainExtAction H P Q Q ψ φ a.unop.asHom n ξ

/-- For the actual given-model coefficient source-End action and an additive exact
functor $H$ preserving projectives, further coefficient transport retains every
target map $f:M\to N$ together with the source coefficient endomorphism.

Source: derived here.
-/
theorem coefficientSourceExtAction_map_target (a : (End F)ᵐᵒᵖ) (n : ℕ)
    (ξ : Ext.{w} (F.obj X) M n) (f : M ⟶ N) :
    (coefficientSourceExtAction P Q ψ φ N n a
        (ξ.comp (Ext.mk₀ f) (add_zero n))).mapExactFunctor H =
      (coefficientSourceExtAction P (H.mapProjectiveResolution Q)
        (coefficientCompositeReverseHom H P Q ψ)
        (coefficientCompositeForwardHom H P Q φ) (H.obj M) n
        (MulOpposite.op (End.of (Functor.whiskerRight a.unop.asHom H)))
        (ξ.mapExactFunctor H)).comp (Ext.mk₀ (H.map f)) (add_zero n) := by
  rw [coefficientSourceExtAction_target, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, coefficientSourceExtAction_mapExactFunctor]

/-- For the actual given-model source-End action, further additive exact
projective-preserving coefficient transport retains every right Yoneda factor
$\beta\in\operatorname{Ext}^q(M,N)$.

Source: derived here.
-/
theorem coefficientSourceExtAction_map_product (a : (End F)ᵐᵒᵖ)
    (p q t : ℕ) (h : p + q = t)
    (ξ : Ext.{w} (F.obj X) M p) (β : Ext.{w} M N q) :
    (coefficientSourceExtAction P Q ψ φ N t a (ξ.comp β h)).mapExactFunctor H =
      (coefficientSourceExtAction P (H.mapProjectiveResolution Q)
        (coefficientCompositeReverseHom H P Q ψ)
        (coefficientCompositeForwardHom H P Q φ) (H.obj M) p
        (MulOpposite.op (End.of (Functor.whiskerRight a.unop.asHom H)))
        (ξ.mapExactFunctor H)).comp (β.mapExactFunctor H) h := by
  rw [coefficientSourceExtAction_product, Ext.mapExactFunctor_comp,
    coefficientSourceExtAction_mapExactFunctor]

/-- For further exact coefficient transport and the actual given-model source-End
action, every natural power of a coefficient endomorphism satisfies the same
intertwining equality on Ext.

Source: derived here.
-/
theorem coefficientSourceExtAction_map_power (a : (End F)ᵐᵒᵖ) (k n : ℕ)
    (ξ : Ext.{w} (F.obj X) M n) :
    (coefficientSourceExtAction P Q ψ φ M n (a ^ k) ξ).mapExactFunctor H =
      coefficientSourceExtAction P (H.mapProjectiveResolution Q)
        (coefficientCompositeReverseHom H P Q ψ)
        (coefficientCompositeForwardHom H P Q φ) (H.obj M) n
        (MulOpposite.op (End.of (Functor.whiskerRight (a ^ k).unop.asHom H)))
        (ξ.mapExactFunctor H) :=
  coefficientSourceExtAction_mapExactFunctor H P Q ψ φ (a ^ k) n ξ

end CategoryTheory.ProjectiveResolution
