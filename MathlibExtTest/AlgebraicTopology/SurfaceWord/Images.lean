/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SurfaceWord.Images

/-! # Tests for the marked boundary word of an orientable surface -/

noncomputable section

open AlgebraicTopology.SurfaceWord Matrix
open MathlibExt.GroupTheory.CommutatorWidthRatioKourovka16Problem8Wanted (IsProductOfCommutators)
open scoped commutatorElement

namespace SurfaceWordTest

private def labels (a : Bool) : Bool → ℚ := Pi.single a 1
private def x := FreeGroup.of false
private def y := FreeGroup.of true

-- The ordered-pair coordinate distinguishes xy from yx on the (false,true) entry.
-- It reads +1 and -1 at the two opposite off-diagonal positions of their commutator.
example : area labels (x * y) false true = 1 ∧ area labels (y * x) false true = 0 ∧
    area labels ⁅x, y⁆ false true = 1 ∧ area labels ⁅x, y⁆ true false = -1 := by
  have e := (commutator_coordinates labels x y).2.1
  rw [area_mul, area_mul, e]; simp [x, y, labels, vecMulVec_apply]

-- Allowing arbitrarily many unused generators does not shorten the genus-three word.
-- Taking a nonzero negative power still rules out two factors, unlike the zeroth power.
example : let e : Labels 3 ↪ Option (Labels 3) := ⟨some, Option.some_injective _⟩
    ¬IsProductOfCommutators 2 (FreeGroup.map e (boundary 3)) ∧
      IsProductOfCommutators 3 (FreeGroup.map e (boundary 3)) ∧
      ¬IsProductOfCommutators 2 (boundary 3 ^ (-7 : ℤ)) ∧
      IsProductOfCommutators 0 (boundary 3 ^ (0 : ℤ)) := by
  intro e; refine ⟨fun h => (by decide : ¬3 ≤ 2) ((relabel_iff 3 2 e).1 h),
    (relabel_iff 3 3 e).2 le_rfl, fun h => (by decide : ¬3 ≤ 2) (genus_le_of_power (by decide) h),
    [], le_rfl, by simp⟩

-- Identifying the two labels of each handle kills the word. This map hits all surviving
-- generators; a noninjective relabeling is not a valid basis-length comparison.
example (g : ℕ) : let f := FreeGroup.map (Prod.fst : Labels g → Fin g)
    Function.Surjective f ∧ f (boundary g) = 1 := by
  intro f; constructor
  · intro w; refine ⟨FreeGroup.map (fun i : Fin g => (i, false)) w, ?_⟩
    have k : f.comp (FreeGroup.map (fun i : Fin g => (i, false))) = MonoidHom.id _ := by
      ext i; rfl
    exact DFunLike.congr_fun k w
  · simp [f, boundary, map_list_prod, List.map_ofFn, Function.comp_def]

-- The obstruction concerns the distinguished word, not simply the existence of a
-- free-group map. Reversing the direction of this marked map is impossible.
example : (∃ f : FreeGroup (Labels 5) →* FreeGroup (Labels 2), f (boundary 5) = boundary 2) ∧
    ¬ (∃ f : FreeGroup (Labels 2) →* FreeGroup (Labels 5), f (boundary 2) = boundary 5) :=
  ⟨(boundary_map_iff 5 2).2 (by decide), fun h => (by decide : ¬5 ≤ 2) ((boundary_map_iff 2 5).1 h)⟩

end SurfaceWordTest
