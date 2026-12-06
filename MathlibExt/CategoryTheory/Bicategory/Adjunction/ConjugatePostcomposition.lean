/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations

/-!
# Native conjugation through full adjunction postcomposition

Both source adjunctions are postcomposed with the same independently
given adjunction. Their native conjugate comparison is the original
conjugate left-whiskered by that adjunction's right arrow. The original
composite units and counits remain the caps of both whole words.

The forward equation reuses Mathlib's actual
`Bicategory.conjugateEquiv_whiskerRight`: its proof is derived from native
horizontal mate composition and the full adjunction triangle, retaining
the bicategory associators and unitors. The inverse Hom equation follows
from the same genuine equivalence. Arbitrary two-cells need no
invertibility premise.
-/

public section

noncomputable section

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B]
  {a b c : B} {f g : a ⟶ b} {rf rg : b ⟶ a}
  {e : b ⟶ c} {re : c ⟶ b}

/-- The whole postcomposition comparison retains the actual
composite unit of `Jf,Je` and composite counit of `Jg,Je`, including
every original structural factor in the native conjugate cap word. -/
theorem conjugateEquiv_postcomp_caps_native
    (Jg : g ⊣ rg) (Jf : f ⊣ rf) (Je : e ⊣ re) (η : f ⟶ g) :
    conjugateEquiv (Jg.comp Je) (Jf.comp Je) (η ▷ e) =
      (ρ_ (re ≫ rg)).inv ≫
        (re ≫ rg) ◁ (Jf.comp Je).unit ≫
        (α_ (re ≫ rg) (f ≫ e) (re ≫ rf)).inv ≫
        ((re ≫ rg) ◁ (η ▷ e)) ▷ (re ≫ rf) ≫
        (Jg.comp Je).counit ▷ (re ≫ rf) ≫
        (λ_ (re ≫ rf)).hom := by
  rw [conjugateEquiv_apply', associator_inv_naturality_middle_assoc]

/-- The inverse native conjugate map preserves the same whole
postcomposition boundary. The actual Hom equivalence's injectivity
retains the source inverse map and both original composite cap pairs. -/
theorem conjugateEquiv_postcomp_symm_native
    (Jg : g ⊣ rg) (Jf : f ⊣ rf) (Je : e ⊣ re) (β : rg ⟶ rf) :
    (conjugateEquiv (Jg.comp Je) (Jf.comp Je)).symm (re ◁ β) =
      ((conjugateEquiv Jg Jf).symm β) ▷ e := by
  apply (conjugateEquiv (Jg.comp Je) (Jf.comp Je)).injective
  rw [Equiv.apply_symm_apply, CategoryTheory.Bicategory.conjugateEquiv_whiskerRight,
    Equiv.apply_symm_apply]

/-- Native conjugate isomorphisms keep both original Hom arrows
under full postcomposition and the prescribed right-adjoint whisker. -/
theorem conjugateIsoEquiv_postcomp_native
    (Jg : g ⊣ rg) (Jf : f ⊣ rf) (Je : e ⊣ re) (i : f ≅ g) :
    conjugateIsoEquiv (Jg.comp Je) (Jf.comp Je) (whiskerRightIso i e) =
      whiskerLeftIso re (conjugateIsoEquiv Jg Jf i) := by
  apply Iso.ext
  exact CategoryTheory.Bicategory.conjugateEquiv_whiskerRight Jg Jf Je i.hom

end CategoryTheory.Bicategory.Adjunction
