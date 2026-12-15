/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison

/-!
# Identity transport of projective resolutions

For a projective resolution $P_\bullet\to X$ in an abelian category, the identity coefficient
functor gives a comparison $\eta_P:\mathrm{Id}_*(P)\cong P$. It retains the augmentation,
$\pi_P\eta_P=\pi_{\mathrm{Id}_*(P)}$, and both directions are augmented resolution maps. The
comparison is natural in resolution maps and has the homotopy class of an identity-base
comparison.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. This
gives an isomorphism of the identity-transported and original resolution complexes.

Source: derived here.
-/
def mapProjectiveResolutionIdIso : ((𝟭 C).mapProjectiveResolution P).complex ≅ P.complex :=
  (Functor.mapHomologicalComplexIdIso C (.down ℕ)).app P.complex

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. If
$\pi$ denotes each resolution augmentation, then $\pi_P\eta_P=\pi_{\mathrm{Id}_*(P)}$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionIdIso_hom_π :
    (mapProjectiveResolutionIdIso P).hom ≫ P.π = ((𝟭 C).mapProjectiveResolution P).π := by
  let e := Functor.mapHomologicalComplexIdIso C (.down ℕ)
  change e.hom.app P.complex ≫ P.π =
    ((𝟭 C).mapHomologicalComplex (.down ℕ)).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex (𝟭 C) (.down ℕ) 0).hom.app X
  rw [HomologicalComplex.singleMapHomologicalComplex_id_hom_app]
  simpa only [Functor.id_map] using (e.hom.naturality P.π).symm

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. If
$\pi$ denotes each resolution augmentation, the inverse satisfies
$\pi_{\mathrm{Id}_*(P)}\eta_P^{-1}=\pi_P$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionIdIso_inv_π :
    (mapProjectiveResolutionIdIso P).inv ≫ ((𝟭 C).mapProjectiveResolution P).π = P.π := by
  apply (cancel_epi (mapProjectiveResolutionIdIso P).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    mapProjectiveResolutionIdIso_hom_π]

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. The
forward map $\eta_P$ is an augmented comparison over $1_X$.

Source: derived here.
-/
def mapProjectiveResolutionIdHom :
    ProjectiveResolution.Hom ((𝟭 C).mapProjectiveResolution P) P (𝟙 X) where
  hom := (mapProjectiveResolutionIdIso P).hom
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolutionIdIso_hom_π P)
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      Category.comp_id] using h

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. The
inverse map $\eta_P^{-1}$ is an augmented comparison over $1_X$.

Source: derived here.
-/
def mapProjectiveResolutionIdInvHom :
    ProjectiveResolution.Hom P ((𝟭 C).mapProjectiveResolution P) (𝟙 X) where
  hom := (mapProjectiveResolutionIdIso P).inv
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (mapProjectiveResolutionIdIso_inv_π P)
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      Category.comp_id] using h

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. The
identity comparison maps satisfy $\eta_P^{-1}\eta_P=1_{\mathrm{Id}_*(P)}$.

Source: derived here.
-/
theorem mapProjectiveResolutionIdHom_comp_inv :
    (mapProjectiveResolutionIdHom P).hom ≫ (mapProjectiveResolutionIdInvHom P).hom =
      𝟙 ((𝟭 C).mapProjectiveResolution P).complex :=
  (mapProjectiveResolutionIdIso P).hom_inv_id

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. The
forward and inverse maps satisfy $\eta_P\eta_P^{-1}=1_P$.

Source: derived here.
-/
theorem mapProjectiveResolutionIdInvHom_comp_hom :
    (mapProjectiveResolutionIdInvHom P).hom ≫ (mapProjectiveResolutionIdHom P).hom =
      𝟙 P.complex := (mapProjectiveResolutionIdIso P).inv_hom_id

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. For a
projective resolution $Q_\bullet\to Y$ and an augmented map $u:P\to Q$, one has
$\eta_Q\mathrm{Id}_*(u)=u\eta_P$.

Source: derived here.
-/
@[reassoc]
theorem mapProjectiveResolutionIdHom_naturality {f : X ⟶ Y}
    (φ : ProjectiveResolution.Hom P Q f) :
    ((𝟭 C).mapProjectiveResolutionHom φ).hom ≫ (mapProjectiveResolutionIdHom Q).hom =
      (mapProjectiveResolutionIdHom P).hom ≫ φ.hom := by
  let e := Functor.mapHomologicalComplexIdIso C (.down ℕ)
  simpa only [mapProjectiveResolutionIdHom, mapProjectiveResolutionIdIso,
    Functor.mapProjectiveResolutionHom_hom, Functor.id_map] using e.hom.naturality φ.hom

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category. Write
$\eta_P:\mathrm{Id}_*(P)\cong P$ for the comparison from identity coefficient transport. The
class of $\eta_P$ is the identity-base comparison from $\mathrm{Id}_*(P)$ to $P$.

Source: derived here.
-/
theorem mapProjectiveResolutionIdHom_quotient :
    (HomotopyCategory.quotient C _).map (mapProjectiveResolutionIdHom P).hom =
      (HomotopyCategory.quotient C _).map
        (ProjectiveResolution.lift (𝟙 X) ((𝟭 C).mapProjectiveResolution P) P) :=
  HomotopyCategory.eq_of_homotopy _ _
    (ProjectiveResolution.liftHomotopy (𝟙 X) _ _
      (mapProjectiveResolutionIdHom P).hom_comp_π
      (ProjectiveResolution.liftHom (𝟙 X) ((𝟭 C).mapProjectiveResolution P) P).hom_comp_π)

end CategoryTheory.Functor
