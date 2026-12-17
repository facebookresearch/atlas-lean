/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplexMorphism
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationMorphism
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCohomologyNaturality

/-!
**Specified projective-resolution maps of regular principal presentations.**

For a ring $R$, left-regular $a,b\in R$, and $sa=br$, the existing regular
projective resolutions of $R/aR$ and $R/bR$ have the supplied resolution
morphism whose degree-zero map is $\lambda_s$ and degree-one map is $\lambda_r$.
Its base map is the original cokernel map $q_{r,s}([x])=[sx]$.

The maps preserve identities and compose with parameters $(tr,us)$.
The explicit supplied map is homotopic to the projective lift of its base map.
The original regular carriers, ring universe and independent lift height are retained.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- **Supplied resolution morphism of a principal presentation square.**

For left-regular $a,b\in R$ and $sa=br$, the regular projective resolutions
receive a morphism over $q_{r,s}:R/aR\to R/bR$, $[x]\mapsto[sx]$.
Its two potentially nonzero chain components are $\lambda_s$ in degree zero
and $\lambda_r$ in degree one.

Source: derived here.
-/
def principalProjectivePresentationHom (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    ProjectiveResolution.Hom (projectiveResolution.{u, v} R a ha)
      (projectiveResolution.{u, v} R b hb) (principalQuotientMap R a b r s h) := by
  letI : Projective (sequence.{u, v} R a).X₁ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  letI : Projective (sequence.{u, v} R a).X₂ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  letI : Projective (sequence.{u, v} R b).X₁ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  letI : Projective (sequence.{u, v} R b).X₂ := by
    change Projective (rightRegular.{u, v} R)
    infer_instance
  exact ProjectiveResolution.ofPresentationHom (sequence_shortExact R a ha)
    (sequence_shortExact R b hb) (principalPresentationMorphism R a b r s h)

/-- **Chain map of the specified principal resolution morphism.**

For left-regular $a,b\in R$ and $sa=br$, the supplied morphism
has the explicit two-term chain map induced by the original short-complex
presentation morphism $(\lambda_r,\lambda_s,q_{r,s})$.

Source: derived here.
-/
theorem principalProjectivePresentationHom_hom (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    (principalProjectivePresentationHom.{u, v} R a b r s h ha hb).hom =
      presentationComplexMap (principalPresentationMorphism R a b r s h) := rfl

/-- **Degree-zero principal resolution-map component.**

For left-regular $a,b\in R$ and $sa=br$, the degree-zero component of
the specified projective map is left multiplication by $s$.
This is the parameter of the quotient representative map $[x]\mapsto[sx]$.

Source: derived here.
-/
theorem principalProjectivePresentationHom_f_zero (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    (principalProjectivePresentationHom.{u, v} R a b r s h ha hb).hom.f 0 =
      leftMultiplication.{u, v} R s := rfl

/-- **Degree-one principal resolution-map component.**

For left-regular $a,b\in R$ and $sa=br$, the degree-one component of
the specified projective map is left multiplication by $r$.
This is the parameter that acts on first tensor homology.

Source: derived here.
-/
theorem principalProjectivePresentationHom_f_one (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    (principalProjectivePresentationHom.{u, v} R a b r s h ha hb).hom.f 1 =
      leftMultiplication.{u, v} R r := rfl

/-- **Ordered composition of the specified principal projective maps.**

For left-regular $a,b,c\in R$, $sa=br$ and $ub=ct$, composing the specified
resolution maps gives parameters $(tr,us)$. The base-map cast
uses precisely the original quotient-map composition equality.

Source: derived here.
-/
theorem principalProjectivePresentationHom_comp (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (hc : IsLeftRegular c) :
    ((principalProjectivePresentationHom.{u, v} R a b r s h ha hb).comp
      (principalProjectivePresentationHom.{u, v} R b c t u h' hb hc)).cast
        (principalQuotientMap_comp R a b c r s t u h h') =
      principalProjectivePresentationHom R a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') ha hc := by
  apply ProjectiveResolution.Hom.ext
  simp only [ProjectiveResolution.Hom.cast_hom, ProjectiveResolution.Hom.comp_hom,
    principalProjectivePresentationHom_hom, presentationComplexMap_comp,
    principalPresentationMorphism_comp]

/-- **Identity of the specified principal projective maps.**

For left-regular $a\in R$, the supplied projective map for $(1,1)$ is the
identity map after the original quotient-map identity cast.
Its two regular-module chain components are identities and its higher zero components agree.

Source: derived here.
-/
theorem principalProjectivePresentationHom_id (a : R) (ha : IsLeftRegular a) :
    (principalProjectivePresentationHom.{u, v} R a a 1 1 (by simp) ha ha).cast
        (principalQuotientMap_id R a) =
      ProjectiveResolution.Hom.id (projectiveResolution.{u, v} R a ha) := by
  apply ProjectiveResolution.Hom.ext
  simp only [ProjectiveResolution.Hom.cast_hom, principalProjectivePresentationHom_hom,
    principalPresentationMorphism_id, presentationComplexMap_id,
    ProjectiveResolution.Hom.id_hom]

/-- **All-degree Ext pullback of the explicit principal model map.**

For left-regular $a,b\in R$, $sa=br$, a right $R$-module $M$ and
$e\in\operatorname{Ext}^n_R(R/bR,M)$, precomposition by the extended cochain map
of the specified projective morphism equals the intrinsic pullback by
$q_{r,s}([x])=[sx]$. The cohomology-class readers use the existing regular projective models.

Source: derived here.
-/
theorem principalProjectivePresentationHom_ext_precomp
    (M : ModuleCat.{max u v} Rᵐᵒᵖ) (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (n : ℕ)
    (e : Ext.{max u v} (quotient.{u, v} R b) M n) :
    CochainComplex.HomComplex.CohomologyClass.precompMap
      (principalProjectivePresentationHom.{u, v} R a b r s h ha hb).hom'
        ((projectiveResolution.{u, v} R b hb).extEquivCohomologyClass e) =
      (projectiveResolution.{u, v} R a ha).extEquivCohomologyClass
        ((Ext.mk₀ (principalQuotientMap R a b r s h)).comp e (zero_add n)) :=
  ProjectiveResolution.extEquivCohomologyClass_precomp
    (principalProjectivePresentationHom R a b r s h ha hb) e

/-- **Homotopy to the projective lift of the principal base map.**

For left-regular $a,b\in R$ and $sa=br$, the specified two-term projective
map is homotopic to the projective lift of $q_{r,s}([x])=[sx]$ between the original
regular projective resolutions. Both maps use the original augmentation equation.

Source: derived here.
-/
def principalProjectivePresentationHom_liftHomotopy (a b r s : R) (h : s * a = b * r)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    Homotopy (principalProjectivePresentationHom.{u, v} R a b r s h ha hb).hom
      (ProjectiveResolution.lift (principalQuotientMap R a b r s h)
        (projectiveResolution.{u, v} R a ha) (projectiveResolution.{u, v} R b hb)) :=
  ProjectiveResolution.liftHomotopy (principalQuotientMap R a b r s h) _ _
    (ProjectiveResolution.Hom.hom_comp_π _)
    (ProjectiveResolution.lift_commutes (principalQuotientMap R a b r s h)
      (projectiveResolution.{u, v} R a ha) (projectiveResolution.{u, v} R b hb))

end ModuleCat.RegularElement
