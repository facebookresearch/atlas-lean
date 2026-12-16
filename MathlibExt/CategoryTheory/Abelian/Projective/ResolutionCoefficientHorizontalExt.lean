/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientInterchange
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientExtNaturality

/-!
# Horizontal coefficient transformations on Ext

Let $\alpha:F\Rightarrow F'$ and $\beta:G\Rightarrow G'$ be natural transformations between
additive exact functors preserving projectives. Their horizontal composite has component
$\theta_X=G'(\alpha_X)\circ\beta_{F(X)}$. The comparison from successive to composite
coefficient transport intertwines the induced resolution maps. On Ext, both orders give
$(\theta_X)^*((G'F')_*\xi)=(\theta_Y)_*((GF)_*\xi)$. The same action is retained by inverse
comparison and identity transport.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' w'' u v u' v' u'' v''

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable [HasExt.{w} C] [HasExt.{w'} D] [HasExt.{w''} E]
variable {F F' : C ⥤ D} {G G' : D ⥤ E}
variable [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
variable [F.PreservesProjectiveObjects] [F'.PreservesProjectiveObjects]
variable [G.PreservesProjectiveObjects] [G'.PreservesProjectiveObjects]
variable [F.PreservesHomology] [F'.PreservesHomology]
variable [G.PreservesHomology] [G'.PreservesHomology]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
variable {X Y : C} (P : ProjectiveResolution X)

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. For the horizontal transformation
with $\theta_X=G'(\alpha_X)\beta_{F(X)}$, transport of a projective resolution $P_\bullet\to X$
acts by $(\theta_X)^*((G'F')_*\xi)=(\theta_Y)_*((GF)_*\xi)$. Here
$\xi\in\operatorname{Ext}^n(X,Y)$ and $H_*$ denotes the Ext map of a coefficient functor $H$.

Source: derived here.
-/
theorem horizontalNatTrans_chainExtAction (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (G.mapProjectiveResolution (F.mapProjectiveResolution P))
        (G'.mapProjectiveResolution (F'.mapProjectiveResolution P))
        (NatTrans.mapProjectiveResolutionHorizontal P α β).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  rw [chainExtAction_of_hom]
  simpa only [Ext.comp_mapExactFunctor] using
    (Ext.mapExactFunctor_comp_mk₀_natTransApp ξ (α ◫ β)).symm

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. For a projective resolution
$P_\bullet\to X$ and $\xi\in\operatorname{Ext}^n(X,Y)$, applying the inner coefficient
transformation before the outer one gives $(\theta_X)^*((G'F')_*\xi)=(\theta_Y)_*((GF)_*\xi)$.

Source: derived here.
-/
theorem horizontalNatTrans_chainExtAction_interchange (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (G.mapProjectiveResolution (F.mapProjectiveResolution P))
        (G'.mapProjectiveResolution (F'.mapProjectiveResolution P))
        ((G.mapProjectiveResolutionHom (NatTrans.mapProjectiveResolution P α)).hom ≫
          (NatTrans.mapProjectiveResolution (F'.mapProjectiveResolution P) β).hom)
        (G'.obj (F'.obj Y)) n ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  rw [NatTrans.mapProjectiveResolution_interchange]
  exact horizontalNatTrans_chainExtAction P α β n ξ

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. For a projective resolution
$P_\bullet\to X$ and $\xi\in\operatorname{Ext}^n(X,Y)$, direct composite transport gives
$(\theta_X)^*((G^{\prime}F^{\prime})_*\xi)=(\theta_Y)_*((GF)_*\xi)$ for the horizontal
coefficient transformation $\theta$.

Source: derived here.
-/
theorem horizontalNatTrans_chainExtAction_direct (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction ((F ⋙ G).mapProjectiveResolution P) ((F' ⋙ G').mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P (α ◫ β)).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  simpa only [Ext.comp_mapExactFunctor] using coefficientNatTrans_chainExtAction P
    (α ◫ β) n ξ

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. For a projective resolution
$P_\bullet\to X$ and $\xi\in\operatorname{Ext}^n(X,Y)$, the models $G(F(P))$ and $(GF)(P)$ give
the same source action $(\theta_X)^*$ on the transported class $(G^{\prime}F^{\prime})_*\xi$.

Source: derived here.
-/
theorem horizontalNatTrans_chainExtAction_modelComparison (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (G.mapProjectiveResolution (F.mapProjectiveResolution P))
        (G'.mapProjectiveResolution (F'.mapProjectiveResolution P))
        (NatTrans.mapProjectiveResolutionHorizontal P α β).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      chainExtAction ((F ⋙ G).mapProjectiveResolution P) ((F' ⋙ G').mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P (α ◫ β)).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') :=
  (horizontalNatTrans_chainExtAction P α β n ξ).trans
    (horizontalNatTrans_chainExtAction_direct P α β n ξ).symm

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. For a projective resolution
$P_\bullet\to X$, let $h_P=G^{\prime}(\alpha_P)\beta_{F(P)}$ and let
$\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ be complex-composition comparison. Then
$\mu_{F^{\prime},G^{\prime},P}h_P\mu_{F,G,P}^{-1}=\theta_P$, where $\theta_P$ is componentwise
application of $\theta$.

Source: derived here.
-/
theorem horizontalNatTrans_conjugate (α : F ⟶ F') (β : G ⟶ G') :
    (F.mapProjectiveResolutionCompIso G P).inv ≫
        (NatTrans.mapProjectiveResolutionHorizontal P α β).hom ≫
        (F'.mapProjectiveResolutionCompIso G' P).hom =
      (NatTrans.mapProjectiveResolution P (α ◫ β)).hom := by
  rw [← Category.assoc, NatTrans.mapProjectiveResolutionHorizontal_compIso_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. For a projective resolution
$P_\bullet\to X$ and $\xi\in\operatorname{Ext}^n(X,Y)$, transport through the
complex-composition comparisons induces $(\theta_X)^*((G'F')_*\xi)=(\theta_Y)_*((GF)_*\xi)$ on
Ext.

Source: derived here.
-/
theorem horizontalNatTrans_chainExtAction_conjugate (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction ((F ⋙ G).mapProjectiveResolution P) ((F' ⋙ G').mapProjectiveResolution P)
        ((F.mapProjectiveResolutionCompIso G P).inv ≫
          (NatTrans.mapProjectiveResolutionHorizontal P α β).hom ≫
          (F'.mapProjectiveResolutionCompIso G' P).hom) (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  rw [horizontalNatTrans_conjugate]
  exact horizontalNatTrans_chainExtAction_direct P α β n ξ

end CategoryTheory.ProjectiveResolution

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w'} D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {X Y : C} (P : ProjectiveResolution X)

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive exact functors preserving projectives between abelian categories. Write $H_*$ for the
Ext map induced by a coefficient functor $H$. For $\xi\in\operatorname{Ext}^n(X,Y)$, a
resolution $P$ and its identity transport $\mathrm{Id}_*(P)$ induce the same source action
$(\tau_X)^*$ on $G_*\xi$.

Source: derived here.
-/
theorem coefficientNatTrans_chainExtAction_identityModel (τ : F ⟶ G)
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (F.mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P))
        (G.mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P))
        (NatTrans.mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P) τ).hom
        (G.obj Y) n (ξ.mapExactFunctor G) =
      chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Y) n (ξ.mapExactFunctor G) :=
  (coefficientNatTrans_chainExtAction ((𝟭 C).mapProjectiveResolution P) τ n ξ).trans
    (coefficientNatTrans_chainExtAction P τ n ξ).symm

end CategoryTheory.ProjectiveResolution
