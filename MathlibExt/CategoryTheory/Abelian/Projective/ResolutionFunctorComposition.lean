/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.PreservesHomologyComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison

/-!
# Composition of coefficient transport on resolutions

Let $F$ and $G$ be additive exact functors between abelian categories which preserve projective
objects. For a projective resolution $P_\bullet\to X$, the comparison
$\mu_P:G(F(P))\cong(GF)(P)$ retains the whole augmentation: $\pi_{(GF)(P)}\mu_P=\pi_{G(F(P))}$.
The forward and inverse maps are augmented resolution comparisons, natural in all resolution
maps. Their homotopy classes agree with identity-base comparison maps.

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
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. It compares
successive and composite transport of the augmented resolution.

Source: derived here.
-/
def mapProjectiveResolutionCompIso :
    (G.mapProjectiveResolution (F.mapProjectiveResolution P)).complex ≅
      ((F ⋙ G).mapProjectiveResolution P).complex :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.down ℕ)).app P.complex

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. If $\pi$ denotes
each resolution augmentation, the comparison satisfies $\pi_{(GF)(P)}\mu_P=\pi_{G(F(P))}$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionCompIso_hom_π :
    (mapProjectiveResolutionCompIso F G P).hom ≫ ((F ⋙ G).mapProjectiveResolution P).π =
      (G.mapProjectiveResolution (F.mapProjectiveResolution P)).π := by
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.down ℕ)
  change e.hom.app P.complex ≫
      ((F ⋙ G).mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) (.down ℕ) 0).hom.app X =
    (G.mapHomologicalComplex (.down ℕ)).map
        ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
          (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X) ≫
      (HomologicalComplex.singleMapHomologicalComplex G (.down ℕ) 0).hom.app (F.obj X)
  rw [(G.mapHomologicalComplex (.down ℕ)).map_comp,
    ← Category.assoc, ← e.hom.naturality P.π,
    HomologicalComplex.singleMapHomologicalComplex_comp_hom_app F G (.down ℕ) 0 X]
  simp only [Functor.comp_map, Category.assoc,
    (e.app ((ChainComplex.single₀ C).obj X)).hom_inv_id_assoc]

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. If $\pi$ denotes
each resolution augmentation, the inverse comparison satisfies
$\pi_{G(F(P))}\mu_P^{-1}=\pi_{(GF)(P)}$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionCompIso_inv_π :
    (mapProjectiveResolutionCompIso F G P).inv ≫
        (G.mapProjectiveResolution (F.mapProjectiveResolution P)).π =
      ((F ⋙ G).mapProjectiveResolution P).π := by
  apply (cancel_epi (mapProjectiveResolutionCompIso F G P).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    mapProjectiveResolutionCompIso_hom_π]

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. The forward map
$\mu_P$ is an augmented resolution comparison over $1_{GF(X)}$.

Source: derived here.
-/
def mapProjectiveResolutionCompHom :
    ProjectiveResolution.Hom (G.mapProjectiveResolution (F.mapProjectiveResolution P))
      ((F ⋙ G).mapProjectiveResolution P) (𝟙 (G.obj (F.obj X))) where
  hom := (mapProjectiveResolutionCompIso F G P).hom
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolutionCompIso_hom_π F G P)
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      Category.comp_id] using h

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. The inverse map
$\mu_P^{-1}$ is an augmented resolution comparison over $1_{GF(X)}$.

Source: derived here.
-/
def mapProjectiveResolutionCompInvHom :
    ProjectiveResolution.Hom ((F ⋙ G).mapProjectiveResolution P)
      (G.mapProjectiveResolution (F.mapProjectiveResolution P)) (𝟙 (G.obj (F.obj X))) where
  hom := (mapProjectiveResolutionCompIso F G P).inv
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolutionCompIso_inv_π F G P)
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      Category.comp_id] using h

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. The forward and
inverse comparison maps satisfy $\mu_P^{-1}\mu_P=1_{G(F(P))}$.

Source: derived here.
-/
theorem mapProjectiveResolutionCompHom_comp_inv :
    (mapProjectiveResolutionCompHom F G P).hom ≫ (mapProjectiveResolutionCompInvHom F G P).hom =
      𝟙 (G.mapProjectiveResolution (F.mapProjectiveResolution P)).complex :=
  (mapProjectiveResolutionCompIso F G P).hom_inv_id

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. The inverse and
forward comparison maps satisfy $\mu_P\mu_P^{-1}=1_{(GF)(P)}$.

Source: derived here.
-/
theorem mapProjectiveResolutionCompInvHom_comp_hom :
    (mapProjectiveResolutionCompInvHom F G P).hom ≫ (mapProjectiveResolutionCompHom F G P).hom =
      𝟙 ((F ⋙ G).mapProjectiveResolution P).complex :=
  (mapProjectiveResolutionCompIso F G P).inv_hom_id

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. For a projective
resolution $Q_\bullet\to Y$ and an augmented map $u:P\to Q$, the comparisons satisfy
$\mu_{F,G,Q}G(F(u))=(GF)(u)\mu_{F,G,P}$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionCompHom_naturality {f : X ⟶ Y}
    (φ : ProjectiveResolution.Hom P Q f) :
    (G.mapProjectiveResolutionHom (F.mapProjectiveResolutionHom φ)).hom ≫
        (mapProjectiveResolutionCompHom F G Q).hom =
      (mapProjectiveResolutionCompHom F G P).hom ≫ ((F ⋙ G).mapProjectiveResolutionHom φ).hom := by
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.down ℕ)
  simpa only [mapProjectiveResolutionCompHom, mapProjectiveResolutionCompIso,
    Functor.mapProjectiveResolutionHom_hom, Functor.comp_map] using e.hom.naturality φ.hom

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ successive additive functors
preserving homology and projectives between abelian categories. Write
$\mu_P=\mu_{F,G,P}:G(F(P))\cong(GF)(P)$ for complex-composition comparison. The class of $\mu_P$
is the identity-base comparison between the projective resolutions $G(F(P))$ and $(GF)(P)$.

Source: derived here.
-/
theorem mapProjectiveResolutionCompHom_quotient :
    (HomotopyCategory.quotient E _).map (mapProjectiveResolutionCompHom F G P).hom =
      (HomotopyCategory.quotient E _).map
        (ProjectiveResolution.lift (𝟙 (G.obj (F.obj X)))
          (G.mapProjectiveResolution (F.mapProjectiveResolution P))
          ((F ⋙ G).mapProjectiveResolution P)) :=
  HomotopyCategory.eq_of_homotopy _ _
    (ProjectiveResolution.liftHomotopy (𝟙 (G.obj (F.obj X))) _ _
      (mapProjectiveResolutionCompHom F G P).hom_comp_π
      (ProjectiveResolution.liftHom (𝟙 (G.obj (F.obj X)))
        (G.mapProjectiveResolution (F.mapProjectiveResolution P))
        ((F ⋙ G).mapProjectiveResolution P)).hom_comp_π)

end CategoryTheory.Functor
