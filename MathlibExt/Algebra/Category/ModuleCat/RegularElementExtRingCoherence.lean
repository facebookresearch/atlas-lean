/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtRingMap

/-!
# Identity and composition of actual principal Ext restrictions

The native restriction-composition isomorphism keeps the original
coefficient element. Successive actual ring restrictions and quotient
pullbacks therefore give the composite ring comparison after this
coefficient transport. The proof uses the positive original class
generators and the existing cokernel reader, not a projectivity assertion
for the restriction functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS uT v w t

variable {R : Type uR} [Ring R]

/-- The identity ring comparison becomes the identity after native coefficient restriction. -/
@[reassoc]
theorem quotientExtOneChangeOfRings_id (M : ModuleCat.{max uR v} Rᵐᵒᵖ)
    (a : R) (ha : IsLeftRegular a) :
    quotientExtOneChangeOfRings.{uR, uR, v} (RingHom.id R) M a ≫
        quotientExtOneCoefficientMap R
          ((ModuleCat.restrictScalars (RingHom.id R).op).obj M) a
          ((ModuleCat.restrictScalarsId Rᵐᵒᵖ).hom.app M) = 𝟙 _ := by
  apply (cancel_epi (quotientExtOneIso.{uR, v} R M a ha).inv).1
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1
  apply AddCommGrpCat.ext
  intro m
  change quotientExtOneCoefficientMap R
      ((ModuleCat.restrictScalars (RingHom.id R).op).obj M) a
        ((ModuleCat.restrictScalarsId Rᵐᵒᵖ).hom.app M)
      (quotientExtOneChangeOfRings.{uR, uR, v} (RingHom.id R) M a
        ((quotientExtOneIso.{uR, v} R M a ha).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) m))) =
    (quotientExtOneIso.{uR, v} R M a ha).inv
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) m)
  simp only [quotientExtOneIso_inv_mk,
    quotientExtOneChangeOfRings_class (RingHom.id R) M a ha ha,
    quotientExtOneClass_coefficient]
  rfl

variable {S : Type uS} {T : Type uT} [Ring S] [Ring T]
  (f : R →+* S) (g : S →+* T) (N : ModuleCat.{max uR uS uT v} Tᵐᵒᵖ)

/-- Native restriction composition transports the same coefficient in the contravariant route. -/
@[reassoc]
theorem quotientExtOneChangeOfRings_comp (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (hgfa : IsLeftRegular (g (f a))) :
    quotientExtOneChangeOfRings.{uS, uT, max uR uS uT v} g N (f a) ≫
      quotientExtOneChangeOfRings.{uR, uS, max uR uS uT v} f
        ((ModuleCat.restrictScalars g.op).obj N) a =
    quotientExtOneChangeOfRings.{uR, uT, max uR uS uT v} (g.comp f) N a ≫
      quotientExtOneCoefficientMap R
        ((ModuleCat.restrictScalars (g.comp f).op).obj N) a
        ((ModuleCat.restrictScalarsComp' f.op g.op (g.comp f).op rfl).hom.app N) := by
  apply (cancel_epi
    (quotientExtOneIso.{uT, max uR uS uT v} T N (g (f a)) hgfa).inv).1
  apply (cancel_epi
    (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction T (g (f a)) N)))).1
  apply AddCommGrpCat.ext
  intro n
  change quotientExtOneChangeOfRings.{uR, uS, max uR uS uT v} f
      ((ModuleCat.restrictScalars g.op).obj N) a
      (quotientExtOneChangeOfRings.{uS, uT, max uR uS uT v} g N (f a)
        ((quotientExtOneIso.{uT, max uR uS uT v} T N (g (f a)) hgfa).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction T (g (f a)) N)) n))) =
    quotientExtOneCoefficientMap R ((ModuleCat.restrictScalars (g.comp f).op).obj N) a
      ((ModuleCat.restrictScalarsComp' f.op g.op (g.comp f).op rfl).hom.app N)
      (quotientExtOneChangeOfRings.{uR, uT, max uR uS uT v} (g.comp f) N a
        ((quotientExtOneIso.{uT, max uR uS uT v} T N (g (f a)) hgfa).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction T (g (f a)) N)) n)))
  simp only [quotientExtOneIso_inv_mk,
    quotientExtOneChangeOfRings_class g N (f a) hfa hgfa,
    quotientExtOneChangeOfRings_class f ((ModuleCat.restrictScalars g.op).obj N) a ha hfa,
    quotientExtOneChangeOfRings_class (g.comp f) N a ha hgfa, quotientExtOneClass_coefficient]
  rfl

/-- Original coefficient heights use the same native composite-restriction coherence. -/
@[reassoc]
theorem quotientExtOneChangeOfRingsAt_comp (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (hgfa : IsLeftRegular (g (f a)))
    (M : ModuleCat.{w} Tᵐᵒᵖ) :
    let L := ModuleCat.uliftFunctor.{max uR uS uT w t, w} Tᵐᵒᵖ
    quotientExtOneChangeOfRings.{uS, uT, max uR uS uT w t} g (L.obj M) (f a) ≫
      quotientExtOneChangeOfRings.{uR, uS, max uR uS uT w t} f
        ((ModuleCat.restrictScalars g.op).obj (L.obj M)) a =
    quotientExtOneChangeOfRings.{uR, uT, max uR uS uT w t} (g.comp f) (L.obj M) a ≫
      quotientExtOneCoefficientMap R
        ((ModuleCat.restrictScalars (g.comp f).op).obj (L.obj M)) a
        ((ModuleCat.restrictScalarsComp' f.op g.op (g.comp f).op rfl).hom.app (L.obj M)) :=
  quotientExtOneChangeOfRings_comp.{uR, uS, uT, max w t} f g
    ((ModuleCat.uliftFunctor.{max uR uS uT w t, w} Tᵐᵒᵖ).obj M) a ha hfa hgfa

end ModuleCat.RegularElement
