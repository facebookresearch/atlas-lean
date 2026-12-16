/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Coefficient maps of projective resolutions

Let $P_\bullet\to X$ be a projective resolution in an abelian category. For additive exact
functors $F,G$ preserving projectives and a natural transformation $\tau:F\Rightarrow G$,
applying $\tau$ to each term gives a chain map $\tau_P:F(P)\to G(P)$. It satisfies
$\pi_{G(P)}\tau_P=S(\tau_X)\pi_{F(P)}$, where $S$ places an object in degree zero. These maps
retain identity, composition, addition, and naturality in resolution maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [H.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive functors preserving homology and projectives between abelian categories. Write
$\tau_P:F(P)\to G(P)$ for its componentwise chain map. For the chain map $\tau_P:F(P)\to G(P)$,
the augmentations satisfy $\pi_{G(P)}\tau_P=S(\tau_X)\pi_{F(P)}$, where $S$ places an object in
degree zero.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolution_π (τ : F ⟶ G) :
    (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫ (G.mapProjectiveResolution P).π =
      (F.mapProjectiveResolution P).π ≫ (ChainComplex.single₀ D).map (τ.app X) := by
  let χF := HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0
  let χG := HomologicalComplex.singleMapHomologicalComplex G (.down ℕ) 0
  change (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫
      (G.mapHomologicalComplex (.down ℕ)).map P.π ≫ χG.hom.app X =
    ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫ χF.hom.app X) ≫
      (ChainComplex.single₀ D).map (τ.app X)
  rw [← Category.assoc, ← (τ.mapHomologicalComplex (.down ℕ)).naturality P.π,
    HomologicalComplex.natTransMapHomologicalComplex_app_single_obj τ (.down ℕ) 0 X]
  simp only [Category.assoc, (χG.app X).inv_hom_id, Category.comp_id]

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive functors preserving homology and projectives between abelian categories. Write
$\tau_P:F(P)\to G(P)$ for its componentwise chain map. This is an augmented resolution map over
$\tau_X:F(X)\to G(X)$.

Source: derived here.
-/
def mapProjectiveResolution (τ : F ⟶ G) :
    ProjectiveResolution.Hom (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
      (τ.app X) where
  hom := (τ.mapHomologicalComplex (.down ℕ)).app P.complex
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolution_π P τ)
    simpa only [HomologicalComplex.comp_f] using h

@[simp] theorem mapProjectiveResolution_hom (τ : F ⟶ G) :
    (mapProjectiveResolution P τ).hom =
      (τ.mapHomologicalComplex (.down ℕ)).app P.complex := rfl

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive functors preserving homology and projectives between abelian categories. Write
$\tau_P:F(P)\to G(P)$ for its componentwise chain map. The induced coefficient map has component
$(\tau_P)_n=\tau_{P_n}$ for every degree $n$.

Source: derived here.
-/
@[simp] theorem mapProjectiveResolution_f (τ : F ⟶ G) (n : ℕ) :
    (mapProjectiveResolution P τ).hom.f n = τ.app (P.complex.X n) := rfl

/-- Let $P_\bullet\to X$ be a projective resolution and $F$ an additive functor preserving homology
and projectives between abelian categories. The identity natural transformation of $F$ induces
the augmented identity map of $F(P)$.

Source: derived here.
-/
theorem mapProjectiveResolution_id :
    mapProjectiveResolution P (𝟙 F) =
      ProjectiveResolution.Hom.id (F.mapProjectiveResolution P) := by
  apply ProjectiveResolution.Hom.ext
  change ((𝟙 F).mapHomologicalComplex (.down ℕ)).app P.complex = 𝟙 _
  simpa only [NatTrans.id_app] using congrArg (fun τ => τ.app P.complex)
    (NatTrans.mapHomologicalComplex_id (.down ℕ) F)

/-- Let $P_\bullet\to X$ be a projective resolution, and let $F,G,H$ be additive functors preserving
homology and projectives between abelian categories. For $\tau:F\Rightarrow G$ and
$\sigma:G\Rightarrow H$, componentwise chain transport satisfies
$(\sigma\circ\tau)_P=\sigma_P\tau_P$.

Source: derived here.
-/
theorem mapProjectiveResolution_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    mapProjectiveResolution P (τ ≫ σ) =
      (mapProjectiveResolution P τ).comp (mapProjectiveResolution P σ) := by
  apply ProjectiveResolution.Hom.ext
  change ((τ ≫ σ).mapHomologicalComplex (.down ℕ)).app P.complex =
    (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫
      (σ.mapHomologicalComplex (.down ℕ)).app P.complex
  simpa only [NatTrans.comp_app] using congrArg (fun τ => τ.app P.complex)
    (NatTrans.mapHomologicalComplex_comp (.down ℕ) τ σ)

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive functors preserving homology and projectives between abelian categories. Write
$\tau_P:F(P)\to G(P)$ for its componentwise chain map. For an augmented resolution map $u:P\to
Q$ over $f:X\to Y$, the augmented coefficient maps satisfy $\tau_QF(u)=G(u)\tau_P$, with base
equality $\tau_YF(f)=G(f)\tau_X$.

Source: derived here.
-/
theorem mapProjectiveResolution_naturality (τ : F ⟶ G) {f : X ⟶ Y}
    (φ : ProjectiveResolution.Hom P Q f) :
    ((F.mapProjectiveResolutionHom φ).comp (mapProjectiveResolution Q τ)).cast
        (τ.naturality f) =
      (mapProjectiveResolution P τ).comp (G.mapProjectiveResolutionHom φ) := by
  apply ProjectiveResolution.Hom.ext
  simpa only [ProjectiveResolution.Hom.cast_hom, ProjectiveResolution.Hom.comp_hom,
    Functor.mapProjectiveResolutionHom_hom, mapProjectiveResolution_hom] using
      (τ.mapHomologicalComplex (.down ℕ)).naturality φ.hom

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive functors preserving homology and projectives between abelian categories. Write
$\tau_P:F(P)\to G(P)$ for its componentwise chain map. For an augmented map $u:P\to Q$ between
projective resolutions $P\to X$ and $Q\to Y$, the coefficient chain maps satisfy
$\tau_QF(u)=G(u)\tau_P$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolution_hom_naturality (τ : F ⟶ G) {f : X ⟶ Y}
    (φ : ProjectiveResolution.Hom P Q f) :
    (F.mapProjectiveResolutionHom φ).hom ≫ (mapProjectiveResolution Q τ).hom =
      (mapProjectiveResolution P τ).hom ≫ (G.mapProjectiveResolutionHom φ).hom := by
  simpa only [ProjectiveResolution.Hom.cast_hom, ProjectiveResolution.Hom.comp_hom] using
    congrArg (fun ψ => ψ.hom) (mapProjectiveResolution_naturality P Q τ φ)

/-- Let $P_\bullet\to X$ be a projective resolution and $\tau:F\Rightarrow G$ a transformation of
additive functors preserving homology and projectives between abelian categories. Write
$\tau_P:F(P)\to G(P)$ for its componentwise chain map. For another transformation
$\sigma:F\Rightarrow G$, the sum acts by $(\tau+\sigma)_P=\tau_P+\sigma_P$.

Source: derived here.
-/
theorem mapProjectiveResolution_add_hom (τ σ : F ⟶ G) :
    (mapProjectiveResolution P (τ + σ)).hom =
      (mapProjectiveResolution P τ).hom + (mapProjectiveResolution P σ).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- Let $P_\bullet\to X$ be a projective resolution and $F,G$ additive functors preserving homology
and projectives between abelian categories. The zero transformation $F\Rightarrow G$ induces the
zero chain map $F(P)\to G(P)$.

Source: derived here.
-/
@[simp] theorem mapProjectiveResolution_zero_hom :
    (mapProjectiveResolution P (0 : F ⟶ G)).hom = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end CategoryTheory.NatTrans
