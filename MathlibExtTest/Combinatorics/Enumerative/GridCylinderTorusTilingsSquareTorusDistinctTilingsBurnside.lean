/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilingsSquareTorusDistinctTilingsBurnside
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the square-torus Burnside count

The full dihedral group acts faithfully on four tile designs. On the square torus of side two,
we compute the shift sums for all rotations and reflections and derive the count of sixteen
classes. The fixed-tiling sums are computed independently of the Burnside theorem.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 41.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace GridCylinderTorusTilingsSquareTorusDistinctTilingsBurnside

open MetaMathlibExt

private def vertexMove : DihedralGroup 4 → ZMod 4 → ZMod 4
  | .r i, d => d + i
  | .sr i, d => -d - i

private instance : DecidablePred (fun g : DihedralGroup 4 =>
    g ∈ (⊤ : Subgroup (DihedralGroup 4))) := fun g => isTrue (Subgroup.mem_top g)

private instance : MulAction (⊤ : Subgroup (DihedralGroup 4)) (ZMod 4) where
  smul g d := vertexMove g d
  one_smul d := by
    change d + 0 = d
    exact add_zero d
  mul_smul g h d := by
    change vertexMove ((g : DihedralGroup 4) * h) d =
      vertexMove g (vertexMove h d)
    rcases g with ⟨g, _⟩
    rcases h with ⟨h, _⟩
    rcases g with i | i <;> rcases h with j | j
    · change d + (i + j) = (d + j) + i
      ring
    · change -d - (j - i) = (-d - j) + i
      ring
    · change -d - (i + j) = -(d + j) - i
      ring
    · change d + (j - i) = -(-d - j) - i
      ring

private noncomputable def shiftCount (g : DihedralGroup 4) : ℕ :=
  torusShiftSum 2 2 (squareCellAction 2 g)
    (MulAction.toPerm (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup (DihedralGroup 4))) :
      Equiv.Perm (ZMod 4))

private theorem rotationShiftCounts :
    (shiftCount (.r 0), shiftCount (.r 1), shiftCount (.r 2), shiftCount (.r 3)) =
      (304, 8, 48, 8) := by
  decide +kernel

private theorem reflectionShiftCounts :
    (shiftCount (.sr 0), shiftCount (.sr 1), shiftCount (.sr 2), shiftCount (.sr 3)) =
      (64, 8, 64, 8) := by
  decide +kernel

private theorem designAction_faithful :
    Function.Injective vertexMove := by
  decide +kernel

private theorem designs_do_not_commute :
    vertexMove (.r 1) (vertexMove (.sr 0) 0) ≠
      vertexMove (.sr 0) (vertexMove (.r 1) 0) := by
  decide +kernel

private theorem totalShiftCount :
    (∑ g : (⊤ : Subgroup (DihedralGroup 4)),
      torusShiftSum 2 2 (squareCellAction 2 g)
        (MulAction.toPerm g : Equiv.Perm (ZMod 4))) = 512 := by
  decide +kernel

private theorem sixteenClasses :
    (Nat.card (Quot fun F F' : ZMod 2 × ZMod 2 → ZMod 4 =>
      ∃ v : ZMod 2 × ZMod 2, ∃ g : (⊤ : Subgroup (DihedralGroup 4)),
        ∀ c, F' c = g⁻¹ • F (squareCellAction 2 g (c + v))) : ℚ) = 16 := by
  rw [squareTorus_distinctTilings_burnside]
  have hcard : Nat.card (⊤ : Subgroup (DihedralGroup 4)) = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.card]
  have htotal := congrArg (fun k : ℕ => (k : ℚ)) totalShiftCount
  push_cast at htotal
  rw [htotal, hcard]
  norm_num

end GridCylinderTorusTilingsSquareTorusDistinctTilingsBurnside
end MathlibExtTest.Combinatorics.Enumerative
