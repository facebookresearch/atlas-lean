/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityOfStrongTransComponents
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrictTargetBicategory

/-!
# Equality of the complete chosen weak pseudofunctor identity equivalence

The actual equality components and naturalities retain both transformations.
Both selected caps retain the entire chosen identity adjoint equivalence.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]

/-- Both actual transformations and both selected caps identify
the complete identity equivalence. -/
theorem equivalence_heq_id_of_equality {F G : A ⥤ᵖ B}
    (E : Bicategory.Equivalence F G) (hFG : F = G)
    (hHomApp : ∀ a, HEq (E.hom.app a) (𝟙 (F.obj a)))
    (hHomNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (E.hom.naturality f))
    (hInvApp : ∀ a, HEq (E.inv.app a) (𝟙 (G.obj a)))
    (hInvNat : ∀ {a b : A} (f : a ⟶ b), IsEqualityTransport (E.inv.naturality f))
    (hUnit : IsEqualityTransport E.unit) (hCounit : IsEqualityTransport E.counit) :
    HEq E (Bicategory.Equivalence.id F) := by
  cases hFG
  have hHom : E.hom = StrongTrans.id F := eq_of_heq
    (StrongTrans.heq_id_of_equality_components E.hom rfl hHomApp hHomNat)
  have hInv : E.inv = StrongTrans.id F := eq_of_heq
    (StrongTrans.heq_id_of_equality_components E.inv rfl hInvApp hInvNat)
  obtain ⟨hom, inv, unit, counit, _⟩ := E
  dsimp only at hHom hInv hUnit hCounit ⊢
  cases hHom
  cases hInv
  have hUnitId : unit = (Bicategory.Equivalence.id F).unit := by
    rcases hUnit with ⟨p, hp⟩
    have hId : IsEqualityTransport (Bicategory.Equivalence.id F).unit :=
      isEqualityTransport_symm (StrongTrans.rightUnitor_equalityTransport (StrongTrans.id F))
    rcases hId with ⟨q, hq⟩
    exact hp.trans hq.symm
  have hCounitId : counit = (Bicategory.Equivalence.id F).counit := by
    rcases hCounit with ⟨p, hp⟩
    have hId : IsEqualityTransport (Bicategory.Equivalence.id F).counit :=
      StrongTrans.rightUnitor_equalityTransport (StrongTrans.id F)
    rcases hId with ⟨q, hq⟩
    exact hp.trans hq.symm
  cases hUnitId
  cases hCounitId
  rfl

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.equivalence_heq_id_of_equality
