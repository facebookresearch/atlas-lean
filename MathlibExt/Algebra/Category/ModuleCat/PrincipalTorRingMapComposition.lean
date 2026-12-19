/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorChangeOfRings

/-!
# Composition of the actual principal Tor ring comparisons

Successive ring maps give the same comparison as their composite. The
source coefficient is transported by the native restriction-composition
isomorphism. The proof uses the already established actual scalar-
annihilator readers, whose inclusion determines the normalized comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS uT v

variable {R : Type uR} {S : Type uS} {T : Type uT} [Ring R] [Ring S] [Ring T]
  (f : R →+* S) (g : S →+* T) (N : ModuleCat.{max uR uS uT v} T) (a : R)

/-- Native restriction composition retains the original coefficient in both annihilator routes. -/
@[reassoc]
theorem principalAnnihilatorRingIso_comp :
    (principalAnnihilatorRingIso.{uR, uS, max uR uS uT v} f
        ((ModuleCat.restrictScalars g).obj N) a).hom ≫
      (principalAnnihilatorRingIso.{uS, uT, max uR uS uT v} g N (f a)).hom =
    annihilatorMap R a
        ((ModuleCat.restrictScalarsComp' f g (g.comp f) rfl).hom.app N) ≫
      (principalAnnihilatorRingIso.{uR, uT, max uR uS uT v} (g.comp f) N a).hom := by
  ext x
  rfl

/-- Actual successive free-model comparisons agree after the native source coefficient transport. -/
@[reassoc]
theorem principalRightTorChangeOfRings_comp (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (hgfa : IsLeftRegular (g (f a))) :
    principalRightTorChangeOfRings.{uR, uS, max uR uS uT v} f
        ((ModuleCat.restrictScalars g).obj N) a ha hfa ≫
      principalRightTorChangeOfRings.{uS, uT, max uR uS uT v} g N (f a) hfa hgfa =
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map
        ((ModuleCat.restrictScalarsComp' f g (g.comp f) rfl).hom.app N)) 1).app
      (quotient.{uR, max uR uS uT v} R a) ≫
        principalRightTorChangeOfRings.{uR, uT, max uR uS uT v}
          (g.comp f) N a ha hgfa := by
  apply (cancel_mono
    (principalRightTorOneIso.{uT, max uR uS uT v} T N (g (f a)) hgfa).hom).1
  simp only [Category.assoc, principalRightTorChangeOfRings_annihilator,
    principalRightTorChangeOfRings_annihilator_assoc,
    principalRightTorOneIso_coefficient_assoc, principalAnnihilatorRingIso_comp]

end ModuleCat.RegularElement
