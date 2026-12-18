/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExtRingMap

/-!
# Coherence and class vanishing for principal left Ext

The original left connecting class vanishes exactly when its coefficient
is in the image of the scalar action. Identity and composite native
restrictions retain the same coefficient. Presentation pullback commutes
with ring restriction in its contravariant order. Original coefficient
universes use the existing native module lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS uT v w t

variable (R : Type uR) [Ring R] (M : ModuleCat.{max uR v} R)

/-- The original left class vanishes exactly in the image of the left scalar action. -/
theorem leftQuotientExtOneClass_eq_zero_iff (a : R) (ha : IsRightRegular a) (m : M) :
    leftQuotientExtOneClass R M a ha m = 0 ↔ ∃ n : M, a • n = m := by
  have hi := (AddCommGrpCat.mono_iff_injective (leftExtTransport R M a)).1 (by infer_instance)
  have h : leftQuotientExtOneClass R M a ha m = 0 ↔
      quotientExtOneClass Rᵐᵒᵖ (leftCoefficientModel R M)
        (MulOpposite.op a) (isLeftRegular_op.2 ha) m = 0 := by
    constructor
    · intro hm
      apply hi
      rw [leftExtTransport_class R M a ha m, hm, map_zero]
    · intro hm
      rw [← leftExtTransport_class R M a ha m, hm, map_zero]
  rw [h, quotientExtOneClass_eq_zero_iff]
  rfl

/-- A zero left scalar action gives a nonzero actual class for every nonzero coefficient. -/
theorem leftQuotientExtOneClass_ne_zero_of_action_zero (a : R) (ha : IsRightRegular a)
    (hzero : coefficientAction R a M = 0) (m : M) (hm : m ≠ 0) :
    leftQuotientExtOneClass R M a ha m ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (leftQuotientExtOneClass_eq_zero_iff R M a ha m).1 h
  change coefficientAction R a M n = m at hn
  rw [hzero] at hn
  exact hm hn.symm

/-- Zero has the zero original positive left connecting class. -/
@[simp]
theorem leftQuotientExtOneClass_zero (a : R) (ha : IsRightRegular a) :
    leftQuotientExtOneClass R M a ha 0 = 0 :=
  (leftQuotientExtOneClass_eq_zero_iff R M a ha 0).2 ⟨0, smul_zero _⟩

/-- Identity left presentations give the identity actual Ext map. -/
@[simp]
theorem leftQuotientExtOnePullback_id (a : R) :
    leftQuotientExtOnePullback R M a a 1 1 (by simp) = 𝟙 _ := by
  simp only [leftQuotientExtOnePullback, leftQuotientMap, principalQuotientMap_id,
    Functor.map_id, op_id, NatTrans.id_app]

/-- Native identity restriction becomes the identity after its original coefficient counit. -/
@[reassoc]
theorem leftQuotientExtOneChangeOfRings_id (a : R) (ha : IsRightRegular a) :
    leftQuotientExtOneChangeOfRings.{uR, uR, v} (RingHom.id R) M a ≫
      leftQuotientExtOneCoefficientMap R
        ((ModuleCat.restrictScalars (RingHom.id R)).obj M) a
        ((ModuleCat.restrictScalarsId R).hom.app M) = 𝟙 _ := by
  apply (cancel_epi (leftQuotientExtOneIso R M a ha).inv).1
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)))).1
  apply AddCommGrpCat.ext
  intro m
  change leftQuotientExtOneCoefficientMap R
      ((ModuleCat.restrictScalars (RingHom.id R)).obj M) a
        ((ModuleCat.restrictScalarsId R).hom.app M)
      (leftQuotientExtOneChangeOfRings.{uR, uR, v} (RingHom.id R) M a
        ((leftQuotientExtOneIso R M a ha).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) m))) =
    (leftQuotientExtOneIso R M a ha).inv
      (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) m)
  simp only [leftQuotientExtOneIso_inv_mk,
    leftQuotientExtOneChangeOfRings_class (RingHom.id R) M a ha ha,
    leftQuotientExtOneClass_coefficient]
  rfl

section Ring

variable {S : Type uS} {T : Type uT} [Ring S] [Ring T]
  (f : R →+* S) (g : S →+* T) (N : ModuleCat.{max uR uS uT v} T)

/-- Successive actual left restrictions agree after native coefficient composition transport. -/
@[reassoc]
theorem leftQuotientExtOneChangeOfRings_comp (a : R) (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) (hgfa : IsRightRegular (g (f a))) :
    leftQuotientExtOneChangeOfRings.{uS, uT, max uR uS uT v} g N (f a) ≫
      leftQuotientExtOneChangeOfRings.{uR, uS, max uR uS uT v} f
        ((ModuleCat.restrictScalars g).obj N) a =
    leftQuotientExtOneChangeOfRings.{uR, uT, max uR uS uT v} (g.comp f) N a ≫
      leftQuotientExtOneCoefficientMap R ((ModuleCat.restrictScalars (g.comp f)).obj N) a
        ((ModuleCat.restrictScalarsComp' f g (g.comp f) rfl).hom.app N) := by
  apply (cancel_epi (leftQuotientExtOneIso T N (g (f a)) hgfa).inv).1
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientAction T (g (f a)) N)))).1
  apply AddCommGrpCat.ext
  intro n
  change leftQuotientExtOneChangeOfRings.{uR, uS, max uR uS uT v} f
      ((ModuleCat.restrictScalars g).obj N) a
      (leftQuotientExtOneChangeOfRings.{uS, uT, max uR uS uT v} g N (f a)
        ((leftQuotientExtOneIso T N (g (f a)) hgfa).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientAction T (g (f a)) N)) n))) =
    leftQuotientExtOneCoefficientMap R ((ModuleCat.restrictScalars (g.comp f)).obj N) a
      ((ModuleCat.restrictScalarsComp' f g (g.comp f) rfl).hom.app N)
      (leftQuotientExtOneChangeOfRings.{uR, uT, max uR uS uT v} (g.comp f) N a
        ((leftQuotientExtOneIso T N (g (f a)) hgfa).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientAction T (g (f a)) N)) n)))
  simp only [leftQuotientExtOneIso_inv_mk,
    leftQuotientExtOneChangeOfRings_class g N (f a) hfa hgfa,
    leftQuotientExtOneChangeOfRings_class f ((ModuleCat.restrictScalars g).obj N) a ha hfa,
    leftQuotientExtOneChangeOfRings_class (g.comp f) N a ha hgfa,
    leftQuotientExtOneClass_coefficient]
  rfl

end Ring

section Presentation

variable {S : Type uS} [Ring S] (f : R →+* S) (N : ModuleCat.{max uR uS v} S)

/-- A ring map preserves the actual left presentation relation in its original order. -/
theorem leftPresentation_ring_condition (a b r s : R) (h : r * b = a * s) :
    f r * f b = f a * f s := by rw [← f.map_mul, h, f.map_mul]

/-- Actual contravariant left presentation maps commute with ring restriction. -/
@[reassoc]
theorem leftQuotientExtOneChangeOfRings_presentation (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (hfa : IsRightRegular (f a)) (hfb : IsRightRegular (f b)) :
    leftQuotientExtOnePullback S N (f a) (f b) (f r) (f s)
        (leftPresentation_ring_condition R f a b r s h) ≫ leftQuotientExtOneChangeOfRings f N a =
      leftQuotientExtOneChangeOfRings f N b ≫
        leftQuotientExtOnePullback R ((ModuleCat.restrictScalars f).obj N) a b r s h := by
  apply (cancel_mono (leftQuotientExtOneIso R ((ModuleCat.restrictScalars f).obj N) a ha).hom).1
  simp only [Category.assoc, leftQuotientExtOneChangeOfRings_cokernel,
    leftQuotientExtOneChangeOfRings_cokernel_assoc, leftQuotientExtOnePullback_cokernel,
    leftQuotientExtOnePullback_cokernel_assoc, coefficientLeftCokernelRestrictionIso,
    Iso.refl_hom, comp_id, id_comp]
  rfl

end Presentation

/-- Original left coefficients use a native lift before their actual ring restriction map. -/
abbrev leftQuotientExtOneChangeOfRingsAt {S : Type uS} [Ring S] (f : R →+* S)
    (a : R) (N : ModuleCat.{w} S) :
    let L := ModuleCat.uliftFunctor.{max uR uS w t, w} S
    AddCommGrpCat.of (Ext.{max uR uS w t} (leftQuotient.{uS, max uR uS w t} S (f a)) (L.obj N) 1) ⟶
      AddCommGrpCat.of (Ext.{max uR uS w t} (leftQuotient.{uR, max uR uS w t} R a)
        ((ModuleCat.restrictScalars f).obj (L.obj N)) 1) :=
  leftQuotientExtOneChangeOfRings.{uR, uS, max w t} f
    ((ModuleCat.uliftFunctor.{max uR uS w t, w} S).obj N) a

end ModuleCat.RegularElement
