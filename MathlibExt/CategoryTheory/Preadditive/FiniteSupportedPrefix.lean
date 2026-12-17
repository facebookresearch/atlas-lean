/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.CountablePrefixQuotient

/-!
# Finite prefixes of product families with zero tails

Let $X_r$ be a family in an additive category. If $X_r=0$ for $r\ge N$,
the original projection from its product to the first $N$ factors is an
isomorphism. Its inverse is the original zero-extension map. The proof uses
only the actual products and their projections; no exactness of products
or preservation by a coefficient functor is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits.Pi

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (X : ℕ → C) (N : ℕ) [HasProduct X] [HasProduct (fun k : Fin N => X k.val)]

/-- **The original projection followed by zero extension.** When the
actual tail factors vanish, the composite is the identity of the original
product, including every original coordinate.

Source: derived here.
-/
@[reassoc]
lemma finitePrefixProjection_section_of_isZero_tail
    (hX : ∀ r : ℕ, N ≤ r → IsZero (X r)) :
    finitePrefixProjection N X ≫ finitePrefixSection N X = 𝟙 (∏ᶜ X) := by
  apply Pi.hom_ext
  intro r
  by_cases hr : r < N
  · rw [Category.assoc, finitePrefixSection_π N X r hr]
    simp [finitePrefixProjection]
  · exact (hX r (Nat.le_of_not_gt hr)).eq_of_tgt _ _

/-- **The finite-support product chart.** The hom is the original prefix
projection, and the inverse is its original zero extension.

Source: derived here.
-/
def finiteSupportedPrefixIso (hX : ∀ r : ℕ, N ≤ r → IsZero (X r)) :
    (∏ᶜ X) ≅ ∏ᶜ (fun k : Fin N => X k.val) where
  hom := finitePrefixProjection N X
  inv := finitePrefixSection N X
  hom_inv_id := finitePrefixProjection_section_of_isZero_tail X N hX
  inv_hom_id := finitePrefixSection_projection N X

@[simp] lemma finiteSupportedPrefixIso_hom (hX : ∀ r : ℕ, N ≤ r → IsZero (X r)) :
    (finiteSupportedPrefixIso X N hX).hom = finitePrefixProjection N X := rfl

@[simp] lemma finiteSupportedPrefixIso_inv (hX : ∀ r : ℕ, N ≤ r → IsZero (X r)) :
    (finiteSupportedPrefixIso X N hX).inv = finitePrefixSection N X := rfl

/-- **Original coordinate readout.** Within the finite prefix, the chart
retains the original $r$th projection of the full product.

Source: derived here.
-/
@[reassoc]
lemma finiteSupportedPrefixIso_hom_π (hX : ∀ r : ℕ, N ≤ r → IsZero (X r))
    (r : Fin N) :
    (finiteSupportedPrefixIso X N hX).hom ≫ Pi.π (fun k : Fin N => X k.val) r =
      Pi.π X r.val := by
  simp [finiteSupportedPrefixIso, finitePrefixProjection]

/-- **The zero-family product.** If every original factor is zero, the
actual product is a zero object.

Source: derived here.
-/
omit [HasProduct (fun k : Fin N => X k.val)] in
lemma isZero_product_of_isZero_factors (hX : ∀ r : ℕ, IsZero (X r)) : IsZero (∏ᶜ X) := by
  rw [IsZero.iff_id_eq_zero]
  apply Pi.hom_ext
  intro r
  exact (hX r).eq_of_tgt _ _

end CategoryTheory.Limits.Pi
