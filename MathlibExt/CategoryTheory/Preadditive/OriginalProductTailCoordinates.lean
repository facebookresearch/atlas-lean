/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.OriginalProductTailCoordinateExistence
public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The original prefix kernel as its absolute tail coordinates

For an actual product family $X_i$, the kernel of its original prefix projection
at cutoff $p$ is canonically the product of the original factors indexed by
$i\ge p$. The forward map is the original kernel inclusion followed by the
original coordinate projections. The inverse inserts zero at each original
coordinate $i<p$ and retains every tail coordinate. No homology or limit/image
exchange is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.Pi

variable {C : Type*} [Category* C] [Preadditive C] [HasKernels C]
  (X : ℕ → C) [HasProduct X] (p : ℕ)
  [HasProduct (fun i : Fin p => X i.val)]

local instance originalTailCoordinatesProduct :
    HasProduct (fun i : {i : ℕ // p ≤ i} => X i.val) :=
  originalProductTailCoordinatesHasProduct X p

local notation "pr" => finitePrefixProjection p X
local notation "Tail" => ∏ᶜ (fun i : {i : ℕ // p ≤ i} => X i.val)

/-- **The original absolute tail-coordinate map.** Project the original kernel
inclusion to each original factor $X_i$ with $i\ge p$.

Source: derived here. -/
def originalProductTailToCoordinates : kernel pr ⟶ Tail :=
  Pi.lift (fun i => kernel.ι pr ≫ Pi.π X i.val)

/-- **Original zero extension of tail coordinates.** Insert zero at each
original index $i<p$ and the same actual tail projection at indices $i\ge p$.

Source: derived here. -/
def originalTailCoordinateZeroExtension : Tail ⟶ ∏ᶜ X :=
  Pi.lift (fun i => if hi : p ≤ i then Pi.π _ ⟨i, hi⟩ else 0)

/-- **The original prefix of the zero extension vanishes.** Every coordinate
of the original finite prefix lies below $p$, where the extension is zero.

Source: derived here. -/
lemma originalTailCoordinateZeroExtension_prefix :
    originalTailCoordinateZeroExtension X p ≫ pr = 0 := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, finitePrefixProjection, Pi.map'_comp_π,
    Category.comp_id, originalTailCoordinateZeroExtension, Pi.lift_comp_π]
  rw [dif_neg (by omega)]
  simp

/-- **Actual tail coordinates lift to the original prefix kernel.** The native
kernel lift uses the original zero extension and its proved zero prefix.

Source: derived here. -/
def originalProductTailFromCoordinates : Tail ⟶ kernel pr :=
  kernel.lift pr (originalTailCoordinateZeroExtension X p)
    (originalTailCoordinateZeroExtension_prefix X p)

/-- **Original coordinate projection of the forward map.** The actual tail
coordinate at $i$ remains the original product projection after kernel inclusion.

Source: derived here. -/
@[reassoc]
lemma originalProductTailToCoordinates_π (i : {i : ℕ // p ≤ i}) :
    originalProductTailToCoordinates X p ≫ Pi.π _ i = kernel.ι pr ≫ Pi.π X i.val :=
  Pi.lift_comp_π _ _

/-- **Original kernel inclusion of the inverse map.** The inverse retains the
same original zero extension into the full product.

Source: derived here. -/
@[reassoc]
lemma originalProductTailFromCoordinates_ι :
    originalProductTailFromCoordinates X p ≫ kernel.ι pr = originalTailCoordinateZeroExtension X p
      :=
  kernel.lift_ι _ _ _

/-- **Forward then inverse retains the original kernel.** Below-cut original
coordinates vanish by the original kernel equation; at and above the cut they
are retained by the actual tail projections.

Source: derived here. -/
lemma originalProductTailToFrom :
    originalProductTailToCoordinates X p ≫ originalProductTailFromCoordinates X p = 𝟙 _ := by
  apply (cancel_mono (kernel.ι pr)).1
  rw [Category.assoc, originalProductTailFromCoordinates_ι, Category.id_comp]
  apply Pi.hom_ext
  intro i
  by_cases hi : p ≤ i
  · simp only [Category.assoc, originalTailCoordinateZeroExtension, Pi.lift_comp_π, dif_pos hi,
      originalProductTailToCoordinates_π]
  · have hik : i < p := Nat.lt_of_not_ge hi
    have h := congrArg (fun f => f ≫ Pi.π (fun k : Fin p => X k.val) ⟨i, hik⟩)
      (kernel.condition pr)
    simp only [Category.assoc, finitePrefixProjection, Pi.map'_comp_π,
      Category.comp_id, zero_comp] at h
    simp only [Category.assoc, originalTailCoordinateZeroExtension, Pi.lift_comp_π, dif_neg hi,
      comp_zero]
    exact h

/-- **Inverse then forward retains every actual tail coordinate.** The same
original zero-extension map evaluates to its specified tail coordinate.

Source: derived here. -/
lemma originalProductTailFromTo :
    originalProductTailFromCoordinates X p ≫ originalProductTailToCoordinates X p = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, originalProductTailToCoordinates_π,
    ← Category.assoc, originalProductTailFromCoordinates_ι]
  simp only [originalTailCoordinateZeroExtension, Pi.lift_comp_π, dif_pos i.property,
    Category.id_comp]

/-- **Computed original-tail coordinate isomorphism.** The actual prefix
kernel is the product on original absolute indices $i\ge p$, with the original
coordinate and zero-extension characteristics above.

Source: derived here. -/
def originalProductTailCoordinateIso : kernel pr ≅ Tail where
  hom := originalProductTailToCoordinates X p
  inv := originalProductTailFromCoordinates X p
  hom_inv_id := originalProductTailToFrom X p
  inv_hom_id := originalProductTailFromTo X p

end CategoryTheory.Limits.Pi
