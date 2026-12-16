/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonEndCoefficient
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonCoefficientExtAction

/-!
# Coefficient naturality of transported chain endomorphisms

Let $P\to X$ be a projective resolution and $F,G$ additive functors preserving
homology and projectives between abelian categories. Fix resolutions $Q_F\to F(X)$
and $Q_G\to G(X)$ with augmented comparison maps in both directions. A transformation
$\tau:F\Rightarrow G$ gives the transported coefficient map
$\kappa=\phi_G\tau_P\psi_F:Q_F\to Q_G$.

For a chain endomorphism $u$ of $P$, put $V_F(u)=\phi_FF_*(u)\psi_F$ and define
$V_G(u)$ similarly. Their augmentations are $F(b_P(u))$ and $G(b_P(u))$, where
$b_P$ is descent through augmentation. Naturality of $\tau$ on this object map gives
the chain homotopy $\kappa V_F(u)\simeq V_G(u)\kappa$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X)
variable (QF : ProjectiveResolution (F.obj X)) (QG : ProjectiveResolution (G.obj X))

/-- Let $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ be projective resolutions and
$\tau:F\Rightarrow G$ a transformation of additive functors preserving homology and
projectives. Augmented identity maps $\psi_F:Q_F\to F(P)$ and $\phi_G:G(P)\to Q_G$
give the augmented map $\kappa=\phi_G\tau_P\psi_F$ over $\tau_X$.

Source: derived here.
-/
def coefficientConjugateHom
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) : ProjectiveResolution.Hom QF QG (τ.app X) :=
  (ψF.comp ((τ.mapProjectiveResolution P).comp φG)).cast
    (by simp only [Category.id_comp, Category.comp_id])

/-- Let $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ be projective resolutions, with
$F,G$ additive functors preserving homology and projectives between abelian categories.
For $\tau:F\Rightarrow G$ and augmented identity maps $\psi_F,\phi_G$, the chain map is
$\kappa=\phi_G\tau_P\psi_F$, with the same original components of all three maps.

Source: derived here.
-/
@[simp] theorem coefficientConjugateHom_hom
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) :
    (coefficientConjugateHom P QF QG ψF φG τ).hom =
      ψF.hom ≫ (τ.mapProjectiveResolution P).hom ≫ φG.hom := rfl

/-- Let $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ be projective resolutions for
additive functors $F,G$ preserving homology and projectives between abelian categories.
For $\tau:F\Rightarrow G$ and augmented identity maps, transport
$\kappa=\phi_G\tau_P\psi_F:Q_F\to Q_G$ has augmentation
$\pi_{Q_G}\kappa=S(\tau_X)\pi_{Q_F}$, where $S$ places an object in degree zero.

Source: derived here.
-/
@[reassoc] theorem coefficientConjugateHom_π
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (τ : F ⟶ G) :
    (coefficientConjugateHom P QF QG ψF φG τ).hom ≫ QG.π =
      QF.π ≫ (ChainComplex.single₀ D).map (τ.app X) :=
  (coefficientConjugateHom P QF QG ψF φG τ).hom_comp_π

/-- Let $P\to X$ and $Q_F\to F(X)$ be projective resolutions, with $F$ additive and
preserving homology and projectives. Augmented identity maps $\phi_F,\psi_F$ transport
$u\in\operatorname{End}(P)$ to $V_F(u)=\phi_FF_*(u)\psi_F$, an augmented endomorphism
over $F(b_P(u))$, where $b_P$ is descent through the original augmentation.

Source: derived here.
-/
def mappedComparisonConjugateEndHom
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (u : End P.complex) :
    ProjectiveResolution.Hom QF QF (F.map (chainBaseMap P P u.asHom)) := by
  let v := comparisonConjugateEndOfHoms (F.mapProjectiveResolution P) QF φF ψF
    ((F.mapHomologicalComplex (.down ℕ)).mapEnd u)
  let a := homOfChainMap QF QF v.asHom
  have hb : cochainBaseEndRingHom QF v = F.mapEnd (cochainBaseEndRingHom P u) := by
    rw [comparisonConjugateEndOfHoms_base, cochainBaseEndRingHom_mapFunctor]
  exact a.cast (congrArg End.asHom hb)

/-- For a projective resolution $P\to X$, additive coefficient functor $F$ preserving
homology and projectives, and augmented identity comparisons to $Q_F\to F(X)$,
the augmented transported endomorphism has literal chain map $\phi_FF_*(u)\psi_F$.

Source: derived here.
-/
@[simp] theorem mappedComparisonConjugateEndHom_hom
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (u : End P.complex) :
    (mappedComparisonConjugateEndHom P QF φF ψF u).hom =
      (comparisonConjugateEndOfHoms (F.mapProjectiveResolution P) QF φF ψF
        ((F.mapHomologicalComplex (.down ℕ)).mapEnd u)).asHom := rfl

/-- Let $P\to X$, $Q_F\to F(X)$ and $Q_G\to G(X)$ be projective resolutions,
$\tau:F\Rightarrow G$ a transformation of additive functors preserving homology and
projectives, and $\phi_F,\psi_F,\phi_G,\psi_G$ augmented identity comparisons.
For $V_H(u)=\phi_HH_*(u)\psi_H$ and $\kappa=\phi_G\tau_P\psi_F$, coefficient
naturality gives the homotopy $\kappa V_F(u)\simeq V_G(u)\kappa$.

Source: derived here.
-/
def coefficientConjugateNaturalityHomotopy
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
    (τ : F ⟶ G) (u : End P.complex) :
    Homotopy
      ((mappedComparisonConjugateEndHom P QF φF ψF u).hom ≫
        (coefficientConjugateHom P QF QG ψF φG τ).hom)
      ((coefficientConjugateHom P QF QG ψF φG τ).hom ≫
        (mappedComparisonConjugateEndHom P QG φG ψG u).hom) := by
  let aF := mappedComparisonConjugateEndHom P QF φF ψF u
  let aG := mappedComparisonConjugateEndHom P QG φG ψG u
  let κ := coefficientConjugateHom P QF QG ψF φG τ
  let left := aF.comp κ
  let right := (κ.comp aG).cast (τ.naturality (chainBaseMap P P u.asHom)).symm
  exact liftHomotopy _ left.hom right.hom left.hom_comp_π right.hom_comp_π

/-- For a projective resolution $P\to X$ and comparison models $Q_F\to F(X)$,
$Q_G\to G(X)$ under additive functors preserving homology and projectives, put
$V_H(u)=\phi_HH_*(u)\psi_H$ and $\kappa=\phi_G\tau_P\psi_F$ for $\tau:F\Rightarrow G$.
Their homotopy classes satisfy
$q(\kappa V_F(u))=q(V_G(u)\kappa)$, where $q$ denotes homotopy classes.

Source: derived here.
-/
theorem coefficientConjugateNaturality_quotient
    (φF : ProjectiveResolution.Hom (F.mapProjectiveResolution P) QF (𝟙 (F.obj X)))
    (ψF : ProjectiveResolution.Hom QF (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
    (φG : ProjectiveResolution.Hom (G.mapProjectiveResolution P) QG (𝟙 (G.obj X)))
    (ψG : ProjectiveResolution.Hom QG (G.mapProjectiveResolution P) (𝟙 (G.obj X)))
    (τ : F ⟶ G) (u : End P.complex) :
    (HomotopyCategory.quotient D _).map
        ((mappedComparisonConjugateEndHom P QF φF ψF u).hom ≫
          (coefficientConjugateHom P QF QG ψF φG τ).hom) =
      (HomotopyCategory.quotient D _).map
        ((coefficientConjugateHom P QF QG ψF φG τ).hom ≫
          (mappedComparisonConjugateEndHom P QG φG ψG u).hom) :=
  HomotopyCategory.eq_of_homotopy _ _
    (coefficientConjugateNaturalityHomotopy P QF QG φF ψF φG ψG τ u)

end CategoryTheory.ProjectiveResolution
