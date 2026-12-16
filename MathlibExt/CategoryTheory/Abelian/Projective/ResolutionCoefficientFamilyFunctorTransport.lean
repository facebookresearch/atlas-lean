/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientFamilyNaturality
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtTransport

/-!
# Further coefficient transport of supplied-family maps

Let $\tau:F\Rightarrow G$ be a transformation of additive functors preserving homology
and projectives, and let $H$ be another such functor. Given supplied model comparisons,
the coefficient map $\kappa=\phi_G\tau_P\psi_F$ can first be transported by $H$.
The composition comparisons for $H(F(P))$ and $(HF)(P)$ give actual comparison maps
for the composite coefficient functors.

The mapped original coefficient map and the direct composite transport are augmented
over $H(\tau_X)$, and their original chain maps are homotopic. For exact $H$, their
graded Ext actions commute with coefficient transport, target maps and right Yoneda
products.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u v u' v' u'' v''

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable (H : D ⥤ E) [H.Additive] [H.PreservesHomology] [H.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))

/-- For a projective resolution $P\to X$, additive homology- and projective-preserving
functors $F,H$ and an augmented reverse comparison $\psi_F:Q_F\to F(P)$, the original
mapped reverse comparison followed by composition comparison gives
$H(Q_F)\to(HF)(P)$ over $1_{HF(X)}$.

Source: derived here.
-/
def coefficientCompositeReverseHom
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X))) :
    ProjectiveResolution.Hom (H.mapProjectiveResolution QF)
      ((F ⋙ H).mapProjectiveResolution P) (𝟙 (H.obj (F.obj X))) :=
  (((H.mapProjectiveResolutionHom ψF).cast (H.map_id (F.obj X))).comp
    (Functor.mapProjectiveResolutionCompHom (F := F) (G := H) (P := P))).cast
      (Category.id_comp (𝟙 (H.obj (F.obj X))))

/-- For a projective resolution $P\to X$, additive homology- and projective-preserving
functors $G,H$ and an augmented forward comparison $\phi_G:G(P)\to Q_G$, inverse
composition comparison followed by the original mapped forward map gives
$(HG)(P)\to H(Q_G)$ over $1_{HG(X)}$.

Source: derived here.
-/
def coefficientCompositeForwardHom
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X))) :
    ProjectiveResolution.Hom ((G ⋙ H).mapProjectiveResolution P)
      (H.mapProjectiveResolution QG) (𝟙 (H.obj (G.obj X))) :=
  ((Functor.mapProjectiveResolutionCompInvHom (F := G) (G := H) (P := P)).comp
    ((H.mapProjectiveResolutionHom φG).cast (H.map_id (G.obj X)))).cast
      (Category.id_comp (𝟙 (H.obj (G.obj X))))

/-- For projective comparison models of $F,G$ and another additive functor $H$
preserving homology and projectives, the original composition comparisons give
the direct augmented coefficient map for $\tau H:HF\Rightarrow HG$ on the same
mapped models $H(Q_F),H(Q_G)$.

Source: derived here.
-/
def coefficientCompositeConjugateHom
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) :
    ProjectiveResolution.Hom (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
      (H.map (τ.app X)) :=
  coefficientConjugateHom P (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
    (coefficientCompositeReverseHom H P QF ψF)
    (coefficientCompositeForwardHom H P QG φG) (Functor.whiskerRight τ H)

/-- For supplied projective coefficient models, the original mapped coefficient map
$H_*(\kappa)$ and the direct map of $\tau H:HF\Rightarrow HG$ through the actual
composition comparisons are chain-homotopic. Both are augmented over $H(\tau_X)$.

Source: derived here.
-/
def coefficientCompositeConjugateHomotopy
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) :
    Homotopy
      ((H.mapHomologicalComplex (.down ℕ)).map
        (coefficientConjugateHom P QF QG ψF φG τ).hom)
      (coefficientCompositeConjugateHom H P QF QG ψF φG τ).hom := by
  let a := H.mapProjectiveResolutionHom (coefficientConjugateHom P QF QG ψF φG τ)
  let b := coefficientCompositeConjugateHom H P QF QG ψF φG τ
  exact liftHomotopy (H.map (τ.app X)) a.hom b.hom a.hom_comp_π b.hom_comp_π

/-- For supplied projective coefficient models and additive $H$ preserving homology
and projectives, passage to homotopy classes equates the original mapped coefficient
map with the direct composite map through the actual composition comparisons.

Source: derived here.
-/
theorem coefficientCompositeConjugate_quotient
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) :
    (HomotopyCategory.quotient E _).map
        ((H.mapHomologicalComplex (.down ℕ)).map
          (coefficientConjugateHom P QF QG ψF φG τ).hom) =
      (HomotopyCategory.quotient E _).map
        (coefficientCompositeConjugateHom H P QF QG ψF φG τ).hom :=
  HomotopyCategory.eq_of_homotopy _ _
    (coefficientCompositeConjugateHomotopy H P QF QG ψF φG τ)

section Ext

variable [HasExt.{w} D] [HasExt.{w'} E]
variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]
variable {M N : D}

/-- For supplied projective coefficient models and an additive exact functor $H$
preserving projectives, the direct composite coefficient map $\kappa_H$ satisfies
$H_*(\kappa^*\xi)=\kappa_H^*(H_*\xi)$ in every Ext degree and target.

Source: derived here.
-/
theorem coefficientCompositeConjugate_chainExtAction
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) (n : ℕ) (ξ : Ext.{w} (G.obj X) M n) :
    (chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG τ).hom M n ξ)
        .mapExactFunctor H =
      chainExtAction (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
        (coefficientCompositeConjugateHom H P QF QG ψF φG τ).hom
        (H.obj M) n (ξ.mapExactFunctor H) := by
  rw [chainExtAction_mapExactFunctor]
  exact chainExtAction_homotopy (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
    (coefficientCompositeConjugateHomotopy H P QF QG ψF φG τ) n (ξ.mapExactFunctor H)

/-- Under an additive exact projective-preserving coefficient functor $H$, the direct
composite map $\kappa_H$ on supplied models retains right Yoneda products:
$H_*(\kappa^*(\beta\circ\xi))=H_*(\beta)\circ\kappa_H^*(H_*\xi)$.

Source: derived here.
-/
theorem coefficientCompositeConjugate_chainExtAction_product
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) (p q t : ℕ) (h : p + q = t)
    (ξ : Ext.{w} (G.obj X) M p) (β : Ext.{w} M N q) :
    (chainExtAction QF QG (coefficientConjugateHom P QF QG ψF φG τ).hom N t
        (ξ.comp β h)).mapExactFunctor H =
      (chainExtAction (H.mapProjectiveResolution QF) (H.mapProjectiveResolution QG)
        (coefficientCompositeConjugateHom H P QF QG ψF φG τ).hom
        (H.obj M) p (ξ.mapExactFunctor H)).comp (β.mapExactFunctor H) h := by
  rw [chainExtAction_product, Ext.comp_mapExactFunctor,
    coefficientCompositeConjugate_chainExtAction]

end Ext

end CategoryTheory.ProjectiveResolution
