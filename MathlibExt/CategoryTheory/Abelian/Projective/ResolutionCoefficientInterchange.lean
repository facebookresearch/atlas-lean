/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorIdentity

/-!
# Interchange of coefficient transformations

For $\alpha:F\Rightarrow F'$ and $\beta:G\Rightarrow G'$, the chain map between successively
mapped projective resolutions is obtained first from $\beta_{F(P)}$ and then from
$G'(\alpha_P)$. Naturality identifies this with the other order. The component is
$\theta_X=G'(\alpha_X)\circ\beta_{F(X)}$, and the composition comparison
$\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ satisfies $\theta_P\mu_{F,G,P}=\mu_{F',G',P}h_P$. Its inverse
and the identity comparisons retain the corresponding squares.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]
variable {X : C} (P : ProjectiveResolution X)

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. The degree-$n$
component of $\mu_{F,G,P}:G(F(P))\to(GF)(P)$ is $1_{GF(P_n)}$.

Source: derived here.
-/
@[simp] theorem mapProjectiveResolutionCompIso_hom_f (n : ℕ) :
    (mapProjectiveResolutionCompIso F G P).hom.f n =
      𝟙 (G.obj (F.obj (P.complex.X n))) := rfl

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. The inverse
comparison has component $(\mu_{F,G,P}^{-1})_n=1_{GF(P_n)}$.

Source: derived here.
-/
@[simp] theorem mapProjectiveResolutionCompIso_inv_f (n : ℕ) :
    (mapProjectiveResolutionCompIso F G P).inv.f n =
      𝟙 (G.obj (F.obj (P.complex.X n))) := rfl

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable {F F' : C ⥤ D} {G G' : D ⥤ E}
variable [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
variable [F.PreservesProjectiveObjects] [F'.PreservesProjectiveObjects]
variable [G.PreservesProjectiveObjects] [G'.PreservesProjectiveObjects]
variable [F.PreservesHomology] [F'.PreservesHomology]
variable [G.PreservesHomology] [G'.PreservesHomology]
variable {X : C} (P : ProjectiveResolution X)

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. Fix a projective resolution
$P_\bullet\to X$; transformations on $P$ are applied componentwise. The horizontal resolution
map is $h_P=G'(\alpha_P)\beta_{F(P)}$ and has augmented base
$\theta_X=G'(\alpha_X)\beta_{F(X)}$.

Source: derived here.
-/
def mapProjectiveResolutionHorizontal (α : F ⟶ F') (β : G ⟶ G') :
    ProjectiveResolution.Hom (G.mapProjectiveResolution (F.mapProjectiveResolution P))
      (G'.mapProjectiveResolution (F'.mapProjectiveResolution P)) ((α ◫ β).app X) :=
  ProjectiveResolution.Hom.cast
    ((mapProjectiveResolution (F.mapProjectiveResolution P) β).comp
      (G'.mapProjectiveResolutionHom (mapProjectiveResolution P α)))
    (hcomp_app α β X).symm

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. Fix a projective resolution
$P_\bullet\to X$; transformations on $P$ are applied componentwise. The horizontal chain map is
$h_P=G^{\prime}(\alpha_P)\beta_{F(P)}$: the outer coefficient acts first.

Source: derived here.
-/
theorem mapProjectiveResolutionHorizontal_hom (α : F ⟶ F') (β : G ⟶ G') :
    (mapProjectiveResolutionHorizontal P α β).hom =
      (mapProjectiveResolution (F.mapProjectiveResolution P) β).hom ≫
        (G'.mapProjectiveResolutionHom (mapProjectiveResolution P α)).hom := rfl

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. Fix a projective resolution
$P_\bullet\to X$; transformations on $P$ are applied componentwise. Coefficient naturality gives
$G'(\alpha_P)\beta_{F(P)}=\beta_{F'(P)}G(\alpha_P)$.

Source: derived here.
-/
theorem mapProjectiveResolution_interchange (α : F ⟶ F') (β : G ⟶ G') :
    (G.mapProjectiveResolutionHom (mapProjectiveResolution P α)).hom ≫
        (mapProjectiveResolution (F'.mapProjectiveResolution P) β).hom =
      (mapProjectiveResolutionHorizontal P α β).hom :=
  mapProjectiveResolution_hom_naturality (F.mapProjectiveResolution P)
    (F'.mapProjectiveResolution P) β (mapProjectiveResolution P α)

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. Fix a projective resolution
$P_\bullet\to X$; transformations on $P$ are applied componentwise. With
$h_P=G^{\prime}(\alpha_P)\beta_{F(P)}$ and $\mu_{F,G,P}:G(F(P))\cong(GF)(P)$, horizontal
transport satisfies $\theta_P\mu_{F,G,P}=\mu_{F',G',P}h_P$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionHorizontal_compIso (α : F ⟶ F') (β : G ⟶ G') :
    (F.mapProjectiveResolutionCompIso G P).hom ≫ (mapProjectiveResolution P (α ◫ β)).hom =
      (mapProjectiveResolutionHorizontal P α β).hom ≫
        (F'.mapProjectiveResolutionCompIso G' P).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (𝟙 (G.obj (F.obj (P.complex.X n)))) ≫ (α ◫ β).app (P.complex.X n) =
    (β.app (F.obj (P.complex.X n)) ≫ G'.map (α.app (P.complex.X n))) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, hcomp_app]

/-- Let $\mathcal C,\mathcal D,\mathcal E$ be abelian categories. Let $F,F^{\prime}:\mathcal
C\to\mathcal D$ and $G,G^{\prime}:\mathcal D\to\mathcal E$ be additive exact functors preserving
projectives, with transformations $\alpha:F\Rightarrow F^{\prime}$ and $\beta:G\Rightarrow
G^{\prime}$. Put $\theta_X=G^{\prime}(\alpha_X)\beta_{F(X)}$. Fix a projective resolution
$P_\bullet\to X$; transformations on $P$ are applied componentwise. With
$h_P=G^{\prime}(\alpha_P)\beta_{F(P)}$ and $\mu_{F,G,P}:G(F(P))\cong(GF)(P)$, the inverse
comparison satisfies $h_P\mu_{F,G,P}^{-1}=\mu_{F',G',P}^{-1}\theta_P$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionHorizontal_compIso_inv (α : F ⟶ F') (β : G ⟶ G') :
    (F.mapProjectiveResolutionCompIso G P).inv ≫
        (mapProjectiveResolutionHorizontal P α β).hom =
      (mapProjectiveResolution P (α ◫ β)).hom ≫
        (F'.mapProjectiveResolutionCompIso G' P).inv := by
  apply (cancel_epi (F.mapProjectiveResolutionCompIso G P).hom).1
  calc
    (F.mapProjectiveResolutionCompIso G P).hom ≫
        ((F.mapProjectiveResolutionCompIso G P).inv ≫
          (mapProjectiveResolutionHorizontal P α β).hom) =
        (mapProjectiveResolutionHorizontal P α β).hom := by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = ((mapProjectiveResolutionHorizontal P α β).hom ≫
          (F'.mapProjectiveResolutionCompIso G' P).hom) ≫
          (F'.mapProjectiveResolutionCompIso G' P).inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = ((F.mapProjectiveResolutionCompIso G P).hom ≫
          (mapProjectiveResolution P (α ◫ β)).hom) ≫
          (F'.mapProjectiveResolutionCompIso G' P).inv := by
      rw [mapProjectiveResolutionHorizontal_compIso]
    _ = (F.mapProjectiveResolutionCompIso G P).hom ≫
          ((mapProjectiveResolution P (α ◫ β)).hom ≫
            (F'.mapProjectiveResolutionCompIso G' P).inv) := Category.assoc _ _ _

/-- Let $P_\bullet\to X$ be a projective resolution and $\alpha:F\Rightarrow F^{\prime}$ a
transformation of additive functors preserving homology and projectives between abelian
categories. For identity comparison $\eta_P:\mathrm{Id}_*(P)\cong P$, one has
$\alpha_PF(\eta_P)=F^{\prime}(\eta_P)\alpha_{\mathrm{Id}_*(P)}$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolution_identityComparison (α : F ⟶ F') :
    (F.mapProjectiveResolutionHom (Functor.mapProjectiveResolutionIdHom P)).hom ≫
        (mapProjectiveResolution P α).hom =
      (mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P) α).hom ≫
        (F'.mapProjectiveResolutionHom (Functor.mapProjectiveResolutionIdHom P)).hom :=
  mapProjectiveResolution_hom_naturality ((𝟭 C).mapProjectiveResolution P) P α
    (Functor.mapProjectiveResolutionIdHom P)

end CategoryTheory.NatTrans
