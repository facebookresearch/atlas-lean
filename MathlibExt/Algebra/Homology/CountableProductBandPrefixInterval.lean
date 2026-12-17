/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CountableProductBandPrefix
public import MathlibExt.Algebra.Homology.CountableProductBandNaturality

/-!
# Original zero-band interval maps and native prefix cutoffs

The existing zero-band/prefix Iso intertwines the native interval map
with the original prefix restriction. The epic original tail projection
and its characteristic equations prove the square, without a supplied
compatibility map or a new tower construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uI

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type uI} {c : ComplexShape I}
    (K : HomologicalComplex C c) (X : I → ℕ → C) [∀ i, HasProduct (X i)]
    (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
    (b : ∀ i j n, X i n ⟶ X j n)
    (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
    (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
      (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
        ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))

local notation "P" N => countableProductBandProjection K X χ b a hrow 0 N
local notation "p" N => countableProductPrefixProjection K X χ b a hrow N
local notation "ι" => kernel.ι (p 0)
local notation "ε" N => countableProductZeroBandPrefixIso K X χ b a hrow N
local notation "t" => countableProductTailMap K X χ b a hrow 0 0 (le_refl 0)

/-- The original band interval map is the canonical prefix cutoff in the earned chart. -/
theorem countableProductZeroBandPrefixIso_intervalMap
    (M N : ℕ) (hMN : M ≤ N) :
    (ε N).hom ≫ countableProductPrefixRestriction K X χ b a hrow M N hMN =
      countableProductBandIntervalMap K X χ b a hrow
        0 N (Nat.zero_le N) 0 M (Nat.zero_le M) (le_refl 0) hMN ≫ (ε M).hom := by
  let f := countableProductPrefixRestriction K X χ b a hrow M N hMN
  let g := countableProductBandIntervalMap K X χ b a hrow
    0 N (Nat.zero_le N) 0 M (Nat.zero_le M) (le_refl 0) hMN
  apply (cancel_epi (P N)).1
  calc
    P N ≫ ((ε N).hom ≫ f) = (ι ≫ p N) ≫ f := by
      rw [← Category.assoc, countableProductZeroBandPrefixIso_projection]
    _ = ι ≫ p M := by
      rw [Category.assoc, countableProductPrefixProjection_restriction]
    _ = t ≫ (ι ≫ p M) := by
      rw [← Category.assoc, countableProductTailMap_ι]
    _ = t ≫ (P M ≫ (ε M).hom) := by
      rw [countableProductZeroBandPrefixIso_projection]
    _ = (P N ≫ g) ≫ (ε M).hom := by
      rw [countableProductBandIntervalMap_projection, Category.assoc]
    _ = P N ≫ (g ≫ (ε M).hom) := Category.assoc _ _ _

end HomologicalComplex
