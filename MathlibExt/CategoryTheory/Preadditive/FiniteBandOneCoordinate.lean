/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand
import Mathlib.Tactic

/-! # The original coordinate of a one-column finite band -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Limits.Pi

/-- The original coordinate of `[p,p+1)`. -/
def finiteBandOneIndex (p : ℕ) : finiteBandIndex p (p + 1) :=
  ⟨⟨p, Nat.lt_succ_self p⟩, le_rfl⟩

/-- Every one-band coordinate is its original coordinate. -/
theorem finiteBandOneIndex_eq (p : ℕ) (r : finiteBandIndex p (p + 1)) :
    r = finiteBandOneIndex p := by
  apply Subtype.ext
  apply Fin.ext
  have := r.1.isLt
  have := r.2
  change r.1.val = p
  omega

variable {C : Type*} [Category* C] [Preadditive C]
  (X : ℕ → C) (p : ℕ)
  [HasProduct (fun r : finiteBandIndex p (p + 1) => X r.1.val)]

/-- The one-band product is its original degree object. -/
def finiteBandOneCoordinateIso :
    (∏ᶜ (fun r : finiteBandIndex p (p + 1) => X r.1.val)) ≅ X p where
  hom := Pi.π _ (finiteBandOneIndex p)
  inv := Pi.lift (fun r => eqToHom (by rw [finiteBandOneIndex_eq p r]; rfl))
  hom_inv_id := by
    apply Pi.hom_ext
    intro r
    rw [finiteBandOneIndex_eq p r]
    simp
  inv_hom_id := by simp

/-- Its forward map is exactly the original product projection. -/
theorem finiteBandOneCoordinateIso_hom :
    (finiteBandOneCoordinateIso X p).hom = Pi.π _ (finiteBandOneIndex p) := rfl

end CategoryTheory.Limits.Pi
