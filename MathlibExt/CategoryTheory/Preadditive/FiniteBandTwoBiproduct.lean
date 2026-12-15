/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic

/-!
# The original two-coordinate finite band

The product over the half-open interval `[p,p+2)` is the binary biproduct
of its original two coordinates. The comparison retains the two native
product projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Limits.Pi

/-- The original left coordinate of an adjacent two-coordinate band. -/
def finiteBandTwoLeft (p : ℕ) : finiteBandIndex p (p + 2) :=
  ⟨⟨p, by omega⟩, le_rfl⟩

/-- The original right coordinate of an adjacent two-coordinate band. -/
def finiteBandTwoRight (p : ℕ) : finiteBandIndex p (p + 2) :=
  ⟨⟨p + 1, by omega⟩, by omega⟩

/-- Every coordinate of the band is one of its two original coordinates. -/
theorem finiteBandTwo_cases (p : ℕ) (r : finiteBandIndex p (p + 2)) :
    r = finiteBandTwoLeft p ∨ r = finiteBandTwoRight p := by
  have h : r.1.val = p ∨ r.1.val = p + 1 := by
    have := r.1.isLt
    have := r.2
    omega
  rcases h with h | h
  · left
    apply Subtype.ext
    apply Fin.ext
    exact h
  · right
    apply Subtype.ext
    apply Fin.ext
    exact h

/-- The two original coordinates are distinct. -/
theorem finiteBandTwoLeft_ne_right (p : ℕ) : finiteBandTwoLeft p ≠ finiteBandTwoRight p := by
  intro h
  have h' := congrArg (fun r => r.1.val) h
  change p = p + 1 at h'
  omega

variable {C : Type*} [Category* C] [Preadditive C]
  (X : ℕ → C) (p : ℕ)
  [HasProduct (fun r : finiteBandIndex p (p + 2) => X r.1.val)]
  [HasBinaryBiproduct (X p) (X (p + 1))]

/-- The explicit two-coordinate product-to-biproduct comparison and inverse. -/
def finiteBandTwoBiproductIso :
    (∏ᶜ (fun r : finiteBandIndex p (p + 2) => X r.1.val)) ≅ X p ⊞ X (p + 1) := by
  let a := biprod.lift (Pi.π _ (finiteBandTwoLeft p)) (Pi.π _ (finiteBandTwoRight p))
  let b := Pi.lift (fun r : finiteBandIndex p (p + 2) =>
    if h : r = finiteBandTwoLeft p then
      biprod.fst ≫ eqToHom (by rw [h]; rfl)
    else
      biprod.snd ≫ eqToHom (by rw [(finiteBandTwo_cases p r).resolve_left h]; rfl))
  refine ⟨a, b, ?_, ?_⟩
  · apply Pi.hom_ext
    intro r
    rcases finiteBandTwo_cases p r with h | h <;> subst r
    · simp [a, b, Category.assoc]
    · simp [a, b, Category.assoc, (finiteBandTwoLeft_ne_right p).symm]
  · apply biprod.hom_ext
    · simp [a, b, Category.assoc]
    · simp [a, b, Category.assoc, (finiteBandTwoLeft_ne_right p).symm]

/-- The comparison has the original left product projection. -/
@[reassoc (attr := simp)]
theorem finiteBandTwoBiproductIso_hom_fst :
    (finiteBandTwoBiproductIso X p).hom ≫ biprod.fst = Pi.π _ (finiteBandTwoLeft p) := by
  simp [finiteBandTwoBiproductIso]

/-- The comparison has the original right product projection. -/
@[reassoc (attr := simp)]
theorem finiteBandTwoBiproductIso_hom_snd :
    (finiteBandTwoBiproductIso X p).hom ≫ biprod.snd = Pi.π _ (finiteBandTwoRight p) := by
  simp [finiteBandTwoBiproductIso]

end CategoryTheory.Limits.Pi
