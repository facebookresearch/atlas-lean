/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientRetractionNativeModelInverse
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Actual native injective models under coefficient retractions

Native heterogeneous injective-resolution maps supply the original augmentation
square. For maps over the identity, two-out-of-three earns the original native
quasi-isomorphism. An exact containing coefficient maps it, and the actual natural
retraction transfers it to the other coefficient. The inverse of the resulting
existing native homology isomorphism has the concrete retraction characteristic,
without asserting that mapped resolutions are injective or projective.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (ι : F ⟶ G) (π : G ⟶ F) (h : ι ≫ π = 𝟙 F)

local instance : G.PreservesHomology := exactCoefficientPreservesHomology G

/-- **The actual native injective comparison is a quasi-isomorphism before coefficients.**
Fix abelian $C$ with independent object/Hom worlds, $X\in C$, actual native
injective resolutions $I,J$ of $X$ and a heterogeneous native map
$v:\operatorname{InjectiveResolution.Hom}(I,J,\mathrm{id}_X)$.
Its integer extension $v.\mathrm{hom}'$ is a native quasi-isomorphism.
The native augmentation equation and two-out-of-three earn this conclusion;
no model comparison is supplied as an additional premise.

Source: derived here. -/
lemma nativeInjectiveHom_quasiIso {X : C} (I J : InjectiveResolution X)
    (v : InjectiveResolution.Hom I J (𝟙 X)) : _root_.QuasiIso v.hom' := by
  have hv : I.ι' ≫ v.hom' = J.ι' := by
    simpa only [Functor.map_id, Category.id_comp] using v.ι'_comp_hom'
  letI : _root_.QuasiIso (I.ι' ≫ v.hom') := by rw [hv]; infer_instance
  exact _root_.quasiIso_of_comp_left I.ι' v.hom'

/-- **The exact containing coefficient maps the actual original native comparison.**
For abelian $C,D$ with independent worlds, exact additive $G:C\to D$, native
injective resolutions $I,J$ of the same $X$ and actual heterogeneous native
$v:I\to J$ over $\mathrm{id}_X$, the actual mapped $G_{\mathrm{HC}}(v.\mathrm{hom}')$
is a native quasi-isomorphism. The original native comparison is earned above;
native homology preservation of exact $G$ maps it without an expected output isomorphism.

Source: derived here. -/
lemma coefficientContainingNativeInjectiveHom_quasiIso {X : C}
    (I J : InjectiveResolution X) (v : InjectiveResolution.Hom I J (𝟙 X)) :
    _root_.QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map v.hom') := by
  letI : _root_.QuasiIso v.hom' := nativeInjectiveHom_quasiIso I J v
  infer_instance

include h

/-- **The actual coefficient retract maps the native injective-model comparison.**
Fix abelian $C,D$ with independent worlds, additive $F,G$, exact $G$, actual
natural $\iota:F\to G$, $\pi:G\to F$ with $\iota;\pi=\mathrm{id}_F$, native
injective resolutions $I,J$ of $X$ and actual map $v$ over $\mathrm{id}_X$.
The actual $F_{\mathrm{HC}}(v.\mathrm{hom}')$ is a native quasi-isomorphism.
The containing coefficient and native arrow retraction earn it without exactness
of $F$ or injectivity of either mapped resolution.

Source: derived here. -/
lemma coefficientRetractNativeInjectiveHom_quasiIso {X : C}
    (I J : InjectiveResolution X) (v : InjectiveResolution.Hom I J (𝟙 X)) :
    _root_.QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map v.hom') := by
  letI : _root_.QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map v.hom') :=
    coefficientContainingNativeInjectiveHom_quasiIso G I J v
  exact coefficientMappedQuasiIso_of_retract F G ι π h v.hom'

section Inverse

variable {X : C} (I J : InjectiveResolution X)
  (v : InjectiveResolution.Hom I J (𝟙 X))

local instance : _root_.QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map v.hom') :=
  coefficientContainingNativeInjectiveHom_quasiIso G I J v

local instance : _root_.QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map v.hom') :=
  coefficientRetractNativeInjectiveHom_quasiIso F G ι π h I J v

/-- **The existing native mapped-model inverse has the actual
coefficient-retraction characteristic.**
For abelian $C,D$ with independent worlds, additive $F,G$, exact $G$, actual
natural retraction $\iota;\pi=\mathrm{id}_F$, native models $I,J$ of the same $X$,
actual heterogeneous $v$ over $\mathrm{id}_X$ and $n\in\mathbb Z$, let
$A=H^n(F(v.\mathrm{hom}'))$ and $B=H^n(G(v.\mathrm{hom}'))$.
The existing native inverse satisfies
$A^{-1}=H^n(\iota_J);B^{-1};H^n(\pi_I)$.
Every quasi-isomorphism hypothesis is earned from native augmentations, exactness
of the containing coefficient and its actual retraction; no new isomorphism factory is used.

Source: derived here. -/
lemma coefficientRetractNativeInjectiveHom_inverse (n : ℤ) :
    (_root_.isoOfQuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map v.hom') n).inv =
      HomologicalComplex.homologyMap
        ((ι.mapHomologicalComplex (.up ℤ)).app J.cochainComplex) n ≫
        (_root_.isoOfQuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map v.hom') n).inv ≫
        HomologicalComplex.homologyMap
          ((π.mapHomologicalComplex (.up ℤ)).app I.cochainComplex) n :=
  coefficientMappedModel_native_inverse F G ι π h v.hom' n

end Inverse

end CochainComplex.HomComplex
