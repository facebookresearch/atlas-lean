/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalProjectivePresentationMaps
public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionPrincipalResolution

/-!
**Full-model naturality of scalar extension in a principal presentation square.**

For $f:R\to S$ and $sa=br$, the full-lift quotient coordinates carry
$E_f(q_{r,s})$ to $q_{f(r),f(s)}$ on the original principal cokernels.
The full presentation isomorphisms commute with the two component maps
$\lambda_r,\lambda_s$ and their quotient map.

When $a,b,f(a),f(b)$ are left regular, this is a commuting square between
the mapped explicit projective-resolution morphism over $R$ and
the explicit projective-resolution morphism over $S$.
No flatness or supplied comparison square is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)

/-- **Naturality of full-lift principal quotient coordinates.**

For $f:R\to S$, $sa=br$ and $h=\max(u_R,u_S,v)$, the full coordinates
$E_f((R/aR)^h)\simeq(S/f(a)S)^h$ intertwine the quotient maps
$q_{r,s}([x])=[sx]$ and $q_{f(r),f(s)}([y])=[f(s)y]$.
The statement does not require regularity or flatness.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionFullQuotientIso_naturality (a b r s : R)
    (h : s * a = b * r) :
    (principalScalarExtension.{uR, uS, v} R S f).map
        (principalQuotientMap.{uR, max uR uS v} R a b r s h) ≫
      (principalScalarExtensionFullQuotientIso R S f b).hom =
    (principalScalarExtensionFullQuotientIso R S f a).hom ≫
      principalQuotientMap.{uS, max uR uS v} S (f a) (f b) (f r) (f s)
        (scalarExtensionPresentation_condition R S f a b r s h) := by
  letI := scalarExtensionLeftModule.{uR, uS, v} R S f
  letI := scalarExtensionActionsComm.{uR, uS, v} R S f
  haveI : Epi ((principalScalarExtension.{uR, uS, v} R S f).map
      (cokernel.π (leftMultiplication.{uR, max uR uS v} R a))) :=
    rightTensorPrincipalProjection_epi.{uR, uS, max uR uS v} R S
      (rightRegular.{uS, max uR v} S) a
  apply (cancel_epi ((principalScalarExtension R S f).map
    (cokernel.π (leftMultiplication.{uR, max uR uS v} R a)))).1
  calc
    _ = (principalScalarExtension R S f).map
        (cokernel.π (leftMultiplication.{uR, max uR uS v} R a) ≫
          principalQuotientMap R a b r s h) ≫
        (principalScalarExtensionFullQuotientIso R S f b).hom := by
      rw [Functor.map_comp, Category.assoc]
    _ = (principalScalarExtension R S f).map (leftMultiplication.{uR, max uR uS v} R s) ≫
        (principalScalarExtension R S f).map
          (cokernel.π (leftMultiplication.{uR, max uR uS v} R b)) ≫
        (principalScalarExtensionFullQuotientIso R S f b).hom := by
      rw [principalQuotientMap_π, Functor.map_comp, Category.assoc]
    _ = (principalScalarExtensionFullRegularIso R S f).hom ≫
        leftMultiplication.{uS, max uR uS v} S (f s) ≫
        cokernel.π (leftMultiplication.{uS, max uR uS v} S (f b)) := by
      rw [principalScalarExtensionFullQuotientIso_π,
        ← Category.assoc, principalScalarExtensionFullRegularIso_leftMultiplication,
        Category.assoc]
    _ = _ := by
      rw [← Category.assoc, principalScalarExtensionFullQuotientIso_π,
        Category.assoc, principalQuotientMap_π]

/-- **Naturality of the full principal presentation isomorphism.**

For $f:R\to S$ and $sa=br$, the full presentation isomorphisms commute
with the short-complex maps $(\lambda_r,\lambda_s,q_{r,s})$ over $R$ and
$(\lambda_{f(r)},\lambda_{f(s)},q_{f(r),f(s)})$ over $S$.
The first two squares are the full regular unit law and the third is quotient naturality.

Source: derived here.
-/
theorem principalScalarExtensionFullSequenceIso_naturality (a b r s : R)
    (h : s * a = b * r) :
    ((principalScalarExtension.{uR, uS, v} R S f).mapShortComplex).map
        (principalPresentationMorphism.{uR, max uR uS v} R a b r s h) ≫
      (principalScalarExtensionFullSequenceIso R S f b).hom =
    (principalScalarExtensionFullSequenceIso R S f a).hom ≫
      principalPresentationMorphism.{uS, max uR uS v} S (f a) (f b) (f r) (f s)
        (scalarExtensionPresentation_condition R S f a b r s h) := by
  apply ShortComplex.hom_ext
  · change (principalScalarExtension R S f).map
        (leftMultiplication.{uR, max uR uS v} R r) ≫
      (principalScalarExtensionFullRegularIso R S f).hom =
      (principalScalarExtensionFullRegularIso R S f).hom ≫
        leftMultiplication.{uS, max uR uS v} S (f r)
    exact principalScalarExtensionFullRegularIso_leftMultiplication R S f r
  · change (principalScalarExtension R S f).map
        (leftMultiplication.{uR, max uR uS v} R s) ≫
      (principalScalarExtensionFullRegularIso R S f).hom =
      (principalScalarExtensionFullRegularIso R S f).hom ≫
        leftMultiplication.{uS, max uR uS v} S (f s)
    exact principalScalarExtensionFullRegularIso_leftMultiplication R S f s
  · exact principalScalarExtensionFullQuotientIso_naturality R S f a b r s h

/-- **Scalar naturality of the specified regular projective-resolution maps.**

For $f:R\to S$, $sa=br$ and left-regular $a,b,f(a),f(b)$, the full-lift
scalar model comparisons intertwine the mapped explicit resolution morphism
with components $\lambda_s,\lambda_r$ and the explicit target resolution
morphism with components $\lambda_{f(s)},\lambda_{f(r)}$.
Both base maps are the original principal cokernel maps at the full lift.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionResolutionComplexIso_naturality (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b)) :
    ((principalScalarExtension.{uR, uS, v} R S f).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (principalProjectivePresentationHom.{uR, max uR uS v} R a b r s h ha hb).hom ≫
      (principalScalarExtensionResolutionComplexIso R S f b hb hfb).hom =
    (principalScalarExtensionResolutionComplexIso R S f a ha hfa).hom ≫
      (principalProjectivePresentationHom.{uS, max uR uS v} S (f a) (f b) (f r) (f s)
        (scalarExtensionPresentation_condition R S f a b r s h) hfa hfb).hom := by
  simp only [principalProjectivePresentationHom_hom,
    principalScalarExtensionResolutionComplexIso, Iso.trans_hom]
  rw [← Category.assoc, presentationComplexMapIso_naturality, Category.assoc,
    presentationComplexOfIso_naturality _ _ _ _
      (principalScalarExtensionFullSequenceIso_naturality R S f a b r s h),
    ← Category.assoc]

end ModuleCat.RegularElement
