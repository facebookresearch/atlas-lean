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

public import MathlibExt.CategoryTheory.Transport.TwoIsoPastings
public import MathlibExt.CategoryTheory.Iso.CappedSquares

@[expose] public section

/-! # Refinement and reversal of complete isomorphism words with all actual equality corridors -/

noncomputable section

namespace CategoryTheory

open Category

universe uC vC u v

/-- Replacing one complete region keeps its actual whole word and both original equality corridors. -/
theorem isTransportedIsoWord_refine_region {C : Type uC} [Category.{vC} C]
    {a b : C} (E : a ≅ b) (R : IsoWordRegion C) {Rs : List (IsoWordRegion C)}
    (hE : IsTransportedIsoWord E [R]) (hR : IsTransportedIsoWord R.2.2 Rs) :
    IsTransportedIsoWord E Rs := by
  rcases hE with ⟨p, tail, hE, hTail⟩
  rw [hE]
  exact isTransportedIsoWord_sandwich _ _ _ (isEqualityTransport_eqToIso p) hR hTail


variable {C : Type uC} [Category.{vC} C]

/-- Reversing a region retains its two actual endpoints and the whole chosen inverse Iso. -/
def isoWordRegionSymm (R : IsoWordRegion C) : IsoWordRegion C :=
  ⟨R.2.1, R.1, R.2.2.symm⟩

/-- The reversed region is precisely the region of the same whole inverse Iso. -/
theorem isoWordRegionSymm_ofIso {a b : C} (E : a ≅ b) :
    isoWordRegionSymm (isoWordRegionOf E) = isoWordRegionOf E.symm := rfl

/-- Inverting a whole word reverses all actual regions and keeps each original inverse. -/
theorem isTransportedIsoWord_symm {a b : C} (E : a ≅ b)
    {Rs : List (IsoWordRegion C)} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord E.symm (Rs.reverse.map isoWordRegionSymm) := by
  induction Rs generalizing a b with
  | nil => exact isEqualityTransport_symm hE
  | cons R Rs ih =>
      rcases hE with ⟨p, tail, hE, hTail⟩
      have hRegion : IsTransportedIsoWord (R.2.2.symm ≪≫ (eqToIso p).symm)
          [isoWordRegionSymm R] := by
        simpa only [isoWordRegionSymm, isoWordRegionOf, List.append_nil] using
          isTransportedIsoWord_trans R.2.2.symm (eqToIso p).symm
            (isTransportedIsoWord_single R.2.2.symm)
            (isTransportedIsoWord_empty _
              (isEqualityTransport_symm (isEqualityTransport_eqToIso p)))
      have h := isTransportedIsoWord_trans tail.symm
        (R.2.2.symm ≪≫ (eqToIso p).symm) (ih tail hTail) hRegion
      rw [hE]
      simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        Iso.trans_symm, Iso.trans_assoc] using h

/-- The inverse of an actual two-Iso pasting retains all three original corridor inverses. -/
theorem isTransportedIsoPasting_reverse {a b p q r s : C}
    (E : a ≅ b) (U : p ≅ q) (V : r ≅ s) (hE : IsTransportedIsoPasting E U V) :
    IsTransportedIsoPasting E.symm V.symm U.symm := by
  rcases hE with ⟨h₀, h₁, h₂, hE⟩
  refine ⟨h₂.symm, h₁.symm, h₀.symm, ?_⟩
  cases h₀
  cases h₁
  cases h₂
  rw [hE]
  simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl,
    Iso.trans_symm, Iso.trans_assoc]

/-- Both entire words expand inside an actual pasting through its unchanged three corridors. -/
theorem isTransportedIsoPasting_expand_words {a b p q r s : C}
    (E : a ≅ b) (U : p ≅ q) (V : r ≅ s) (hE : IsTransportedIsoPasting E U V)
    {Rs Ss : List (IsoWordRegion C)} (hU : IsTransportedIsoWord U Rs)
    (hV : IsTransportedIsoWord V Ss) : IsTransportedIsoWord E (Rs ++ Ss) := by
  rcases hE with ⟨h₀, h₁, h₂, hE⟩
  rw [hE]
  simpa only [Iso.trans_assoc] using CategoryTheory.isTransportedIsoWord_sandwich
    (eqToIso h₀) (U ≪≫ eqToIso h₁ ≪≫ V) (eqToIso h₂)
    (isEqualityTransport_eqToIso h₀)
    (CategoryTheory.isTransportedIsoWord_padded U (eqToIso h₁) V hU
      (isEqualityTransport_eqToIso h₁) hV) (isEqualityTransport_eqToIso h₂)

/-- An actual Iso square retains the opposite exchange direction on both whole vertical sides. -/
private theorem isoSquare_inverse_exchange {a₀ a₁ b₀ b₁ : C}
    (Top : a₀ ≅ a₁) (Bottom : b₀ ≅ b₁) (E₀ : a₀ ≅ b₀) (E₁ : a₁ ≅ b₁)
    (h : Top ≪≫ E₁ = E₀ ≪≫ Bottom) :
    E₀.symm ≪≫ Top = Bottom ≪≫ E₁.symm := by
  apply Iso.ext
  have hh := congrArg Iso.hom h
  change Top.hom ≫ E₁.hom = E₀.hom ≫ Bottom.hom at hh
  change E₀.inv ≫ Top.hom = Bottom.hom ≫ E₁.inv
  apply (Iso.inv_comp_eq E₀).mpr
  rw [← Category.assoc, ← hh, Category.assoc, E₁.hom_inv_id, Category.comp_id]


end CategoryTheory
