/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionComposition
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalScalarExtensionExt

/-!
**Identity and composition of positive principal Ext scalar extension.**

For $f:R\to S$, $g:S\to T$ and left-regular $a,f(a),g(f(a))$, successive
positive principal Ext extension agrees with extension along $g\circ f$
after the constructed tensor composition comparison on coefficients.
The proof uses the unit normalization of the actual extension–restriction adjunctions.

Every first principal Ext class has a coefficient representative, so a class formula
determines the equality of the original additive Ext maps. Extension along the identity
has the identity effect after the canonical identity coefficient comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS uT v

/-- **Coefficient representatives of every first principal Ext class.**

For a ring $R$, left-regular $a\in R$ and a right $R$-module $M$,
every element of $\operatorname{Ext}^1_R(R/aR,M)$ is the positive principal
Yoneda class $\xi_m$ of some $m\in M$. This follows from the cokernel coordinate.

Source: derived here.
-/
theorem quotientExtOneClass_surjective (R : Type uR) [Ring R]
    (M : ModuleCat.{max uR v} Rᵐᵒᵖ) (a : R) (ha : IsLeftRegular a) :
    Function.Surjective (quotientExtOneClass.{uR, v} R M a ha) := by
  intro e
  obtain ⟨m, hm⟩ := (AddCommGrpCat.epi_iff_surjective
    (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1 inferInstance
      ((quotientExtOneIso.{uR, v} R M a ha).hom e)
  refine ⟨m, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective (quotientExtOneIso R M a ha).hom).1 inferInstance
  rw [quotientExtOneIso_class]
  exact hm

variable (R : Type uR) (S : Type uS) (T : Type uT) [Ring R] [Ring S] [Ring T]
  (f : R →+* S) (g : S →+* T)
  (M : ModuleCat.{max uR uS uT v} Rᵐᵒᵖ)

/-- **Ring composition of positive principal Ext maps.**

For $f:R\to S$, $g:S\to T$, a right $R$-module $M$ and
left-regular $a,f(a),g(f(a))$, let $\beta_f$ and $\beta_g$ be the positive
first Ext scalar-extension maps. Their composite, followed by coefficient
postcomposition along $\mu_M:E_gE_f(M)\simeq E_{gf}(M)$, equals $\beta_{gf}$.
Every principal quotient in this formula uses the full common lift.

Source: derived here.
-/
theorem principalScalarExtensionExtOneMap_ring_comp (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (hgfa : IsLeftRegular (g (f a))) :
    principalScalarExtensionExtOneMap.{uR, uS, max uT v} R S f M a ha hfa ≫
        principalScalarExtensionExtOneMap.{uS, uT, max uR v} S T g
          ((principalScalarExtension.{uR, uS, max uT v} R S f).obj M) (f a) hfa hgfa ≫
        quotientExtOneCoefficientMap.{uT, max uR uS uT v} T
          ((principalScalarExtension.{uS, uT, max uR v} S T g).obj
            ((principalScalarExtension.{uR, uS, max uT v} R S f).obj M)) (g (f a))
          ((principalScalarExtensionCompIso.{uR, uS, uT, v} R S T f g).hom.app M) =
      principalScalarExtensionExtOneMap.{uR, uT, max uS v} R T (g.comp f) M a ha hgfa := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro e
  obtain ⟨m, rfl⟩ := quotientExtOneClass_surjective.{uR, max uR uS uT v} R M a ha e
  change quotientExtOneCoefficientMap T _ _ _
      (principalScalarExtensionExtOneMap S T g _ _ hfa hgfa
        (principalScalarExtensionExtOneMap R S f M a ha hfa
          (quotientExtOneClass R M a ha m))) =
    principalScalarExtensionExtOneMap R T (g.comp f) M a ha hgfa
      (quotientExtOneClass R M a ha m)
  rw [principalScalarExtensionExtOneMap_class, principalScalarExtensionExtOneMap_class,
    quotientExtOneClass_coefficient, principalScalarExtensionExtOneMap_class,
    principalScalarExtensionCompIso_unit_apply]

/-- **Identity ring effect on positive principal Ext.**

For a ring $R$, left-regular $a\in R$ and a right $R$-module $M$,
extension along $\mathrm{id}_R$, followed by the canonical coefficient
comparison $E_{\mathrm{id}}(M)\simeq M$, is the identity additive map on
$\operatorname{Ext}^1_R(R/aR,M)$ with its full-lift principal model.

Source: derived here.
-/
theorem principalScalarExtensionExtOneMap_ring_id
    (R : Type uR) [Ring R] (M : ModuleCat.{max uR v} Rᵐᵒᵖ)
    (a : R) (ha : IsLeftRegular a) :
    principalScalarExtensionExtOneMap.{uR, uR, v} R R (RingHom.id R) M a ha ha ≫
        quotientExtOneCoefficientMap.{uR, max uR v} R
          ((principalScalarExtension.{uR, uR, v} R R (RingHom.id R)).obj M) a
          ((principalScalarExtensionIdentityIso.{uR, v} R).hom.app M) =
      𝟙 (AddCommGrpCat.of
        (Ext.{max uR v} (quotient.{uR, max uR v} R a) M 1)) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro e
  obtain ⟨m, rfl⟩ := quotientExtOneClass_surjective.{uR, max uR v} R M a ha e
  change quotientExtOneCoefficientMap R _ a _
      (principalScalarExtensionExtOneMap R R (RingHom.id R) M a ha ha
        (quotientExtOneClass R M a ha m)) = quotientExtOneClass R M a ha m
  rw [principalScalarExtensionExtOneMap_class, quotientExtOneClass_coefficient,
    principalScalarExtensionIdentityIso_unit_apply]

end ModuleCat.RegularElement
