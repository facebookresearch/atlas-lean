/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Transport.IsoWords

@[expose] public section

/-!
# Cancelling a whole chosen isomorphism from a transported word

The first or final region is removed only by composing with that same
chosen isomorphism's inverse. An outside equality loop is a proof of an
equality proposition, so proof irrelevance identifies it with reflexivity.
No isomorphism, inverse, or adjunction cap is identified by proof irrelevance.
-/

section

noncomputable section

namespace CategoryTheory

open Category

universe u v

variable {C : Type u} [Category.{v} C]

/-- Cancel the whole chosen final region through its actual inverse, preserving every earlier region. -/
theorem isTransportedIsoWord_cancel_final {a b x : C} (R : a ≅ b) (E : x ≅ b)
    («prefix» : List (IsoWordRegion C))
    (hE : IsTransportedIsoWord E («prefix» ++ [isoWordRegionOf R])) :
    IsTransportedIsoWord (E ≪≫ R.symm) «prefix» := by
  induction «prefix» generalizing x with
  | nil =>
      rcases hE with ⟨p, tail, hE, hTail⟩
      dsimp only [isoWordRegionOf] at p tail hE hTail
      rcases hTail with ⟨q, hTail⟩
      have hq : q = rfl := Subsingleton.elim _ _
      rw [hq] at hTail
      refine ⟨p, ?_⟩
      rw [hE, hTail]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Category.id_comp, Category.comp_id]
  | cons Q «prefix» ih =>
      rcases hE with ⟨p, tail, hE, hTail⟩
      refine ⟨p, tail ≪≫ R.symm, ?_, ih tail hTail⟩
      rw [hE]
      simp only [Iso.trans_assoc]

/-- Cancel the whole chosen first region through its actual inverse, preserving the entire remaining word. -/
theorem isTransportedIsoWord_cancel_initial {a b c : C} (R : a ≅ b) (E : a ≅ c)
    (suffix : List (IsoWordRegion C))
    (hE : IsTransportedIsoWord E (isoWordRegionOf R :: suffix)) :
    IsTransportedIsoWord (R.symm ≪≫ E) suffix := by
  rcases hE with ⟨p, tail, hE, hTail⟩
  dsimp only [isoWordRegionOf] at p tail hE hTail
  have hp : p = rfl := Subsingleton.elim _ _
  rw [hp] at hE
  have hCancel : R.symm ≪≫ E = tail := by
    rw [hE]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom,
      Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  rw [hCancel]
  exact hTail

/-- Cancel a complete represented prefix through that same whole
Iso's inverse, retaining every actual region of the remaining suffix. -/
theorem isTransportedIsoWord_cancel_prefix {a b c : C} (P : a ≅ b) (E : a ≅ c)
    («prefix» suffix : List (IsoWordRegion C))
    (hP : IsTransportedIsoWord P «prefix»)
    (hE : IsTransportedIsoWord E («prefix» ++ suffix)) :
    IsTransportedIsoWord (P.symm ≪≫ E) suffix := by
  induction «prefix» generalizing a b c with
  | nil =>
      simpa only [List.nil_append] using
        isTransportedIsoWord_trans P.symm E
          (isTransportedIsoWord_empty _ (isEqualityTransport_symm hP)) hE
  | cons Q «prefix» ih =>
      rcases hP with ⟨pP, tailP, eP, hTailP⟩
      rcases hE with ⟨pE, tailE, eE, hTailE⟩
      have hp : pE = pP := Subsingleton.elim _ _
      rw [hp] at eE
      have hCancel : P.symm ≪≫ E = tailP.symm ≪≫ tailE := by
        rw [eP, eE]
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Category.assoc, Iso.inv_hom_id_assoc]
      rw [hCancel]
      exact ih tailP tailE hTailP hTailE

end CategoryTheory
