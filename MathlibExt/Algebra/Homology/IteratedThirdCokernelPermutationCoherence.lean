/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointCoefficientMaps

/-!
# Adjacent order changes of three actual annihilated original images

The original total projection descends through the three images in their
new order. Uniqueness earns the two actual involutions and the braid law.
Four original image coefficients retain those order-change squares.
No chart isomorphism, operator commutation or group-action factory is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z T X' Y' Z' T' : C}

/-- The first actual adjacent image swap retains all three original annihilation equations. -/
def iteratedThirdCokernelSwapFirst (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel b c e ⟶ iteratedThirdCokernel c b e :=
  iteratedThirdCokernelDesc b c e (iteratedThirdCokernelπ c b e)
    (second_iteratedThirdCokernelπ c b e) (first_iteratedThirdCokernelπ c b e)
    (third_iteratedThirdCokernelπ c b e)

/-- The second actual adjacent image swap uses the same original common-target projection. -/
def iteratedThirdCokernelSwapLast (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel b c e ⟶ iteratedThirdCokernel b e c :=
  iteratedThirdCokernelDesc b c e (iteratedThirdCokernelπ b e c)
    (first_iteratedThirdCokernelπ b e c) (third_iteratedThirdCokernelπ b e c)
    (second_iteratedThirdCokernelπ b e c)

/-- The first actual image swap retains the original total-projection characteristic. -/
@[reassoc (attr := simp)]
theorem iteratedThirdCokernelπ_swapFirst (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelπ b c e ≫ iteratedThirdCokernelSwapFirst b c e =
      iteratedThirdCokernelπ c b e := iteratedThirdCokernelπ_desc _ _ _ _ _ _ _

/-- The second actual image swap retains that same original common target. -/
@[reassoc (attr := simp)]
theorem iteratedThirdCokernelπ_swapLast (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelπ b c e ≫ iteratedThirdCokernelSwapLast b c e =
      iteratedThirdCokernelπ b e c := iteratedThirdCokernelπ_desc _ _ _ _ _ _ _

/-- The first actual image swap is involutive by original total-projection uniqueness. -/
theorem iteratedThirdCokernelSwapFirst_involutive (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelSwapFirst b c e ≫ iteratedThirdCokernelSwapFirst c b e =
      𝟙 (iteratedThirdCokernel b c e) := by
  apply iteratedThirdCokernel_hom_ext b c e
  rw [← Category.assoc, iteratedThirdCokernelπ_swapFirst,
    iteratedThirdCokernelπ_swapFirst, Category.comp_id]

/-- The last actual image swap is involutive on the same original third-cokernel object. -/
theorem iteratedThirdCokernelSwapLast_involutive (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelSwapLast b c e ≫ iteratedThirdCokernelSwapLast b e c =
      𝟙 (iteratedThirdCokernel b c e) := by
  apply iteratedThirdCokernel_hom_ext b c e
  rw [← Category.assoc, iteratedThirdCokernelπ_swapLast,
    iteratedThirdCokernelπ_swapLast, Category.comp_id]

/-- The original three-image descents earn the actual adjacent-swap braid equality. -/
theorem iteratedThirdCokernelSwap_braid (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelSwapFirst b c e ≫ iteratedThirdCokernelSwapLast c b e ≫
        iteratedThirdCokernelSwapFirst c e b =
      iteratedThirdCokernelSwapLast b c e ≫ iteratedThirdCokernelSwapFirst b e c ≫
        iteratedThirdCokernelSwapLast e b c := by
  apply iteratedThirdCokernel_hom_ext b c e
  simp only [Category.assoc, iteratedThirdCokernelπ_swapFirst_assoc,
    iteratedThirdCokernelπ_swapLast_assoc, iteratedThirdCokernelπ_swapFirst,
    iteratedThirdCokernelπ_swapLast]

/-- The first actual image order change is an earned isomorphism of original third cokernels. -/
def iteratedThirdCokernelSwapFirstIso (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel b c e ≅ iteratedThirdCokernel c b e where
  hom := iteratedThirdCokernelSwapFirst b c e
  inv := iteratedThirdCokernelSwapFirst c b e
  hom_inv_id := iteratedThirdCokernelSwapFirst_involutive b c e
  inv_hom_id := iteratedThirdCokernelSwapFirst_involutive c b e

/-- The second actual image order change is an earned Iso with the same original common target. -/
def iteratedThirdCokernelSwapLastIso (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel b c e ≅ iteratedThirdCokernel b e c where
  hom := iteratedThirdCokernelSwapLast b c e
  inv := iteratedThirdCokernelSwapLast b e c
  hom_inv_id := iteratedThirdCokernelSwapLast_involutive b c e
  inv_hom_id := iteratedThirdCokernelSwapLast_involutive b e c

/-- Four original image coefficients retain the first adjacent order-change square. -/
theorem iteratedThirdCokernelSwapFirst_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he ≫
        iteratedThirdCokernelSwapFirst b' c' e' =
      iteratedThirdCokernelSwapFirst b c e ≫
        iteratedThirdCokernelMap c b e c' b' e' u w v t hc hb he := by
  apply iteratedThirdCokernel_hom_ext b c e
  simp only [Category.assoc, iteratedThirdCokernelπ_map_assoc,
    iteratedThirdCokernelπ_swapFirst_assoc, iteratedThirdCokernelπ_swapFirst,
    iteratedThirdCokernelπ_map]

/-- Four original image coefficients retain the last adjacent order-change square. -/
theorem iteratedThirdCokernelSwapLast_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he ≫
        iteratedThirdCokernelSwapLast b' c' e' =
      iteratedThirdCokernelSwapLast b c e ≫
        iteratedThirdCokernelMap b e c b' e' c' u v t w hb he hc := by
  apply iteratedThirdCokernel_hom_ext b c e
  simp only [Category.assoc, iteratedThirdCokernelπ_map_assoc,
    iteratedThirdCokernelπ_swapLast_assoc, iteratedThirdCokernelπ_swapLast,
    iteratedThirdCokernelπ_map]

end CategoryTheory.Limits.JointEquations
