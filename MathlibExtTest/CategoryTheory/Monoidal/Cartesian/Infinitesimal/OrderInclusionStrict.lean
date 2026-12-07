/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.OrderInclusionStrict

/-!
At orders zero and three, the lower-order point with coordinate `4` retains that
coordinate under the actual inclusion. The upper-order point with coordinate `2`
has no preimage, as witnessed by the respective powers in `ZMod 4` and `ZMod 32`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace OrderInclusionStrictTests

open higherInfinitesimals

private abbrev A (r : ℕ) := ZMod (2 ^ (r + 2))

private abbrev readback (r : ℕ) :=
  letI := adjacentOrderRing r
  ∃ a : higherInfinitesimals (A r) r, ∃ b : higherInfinitesimals (A r) (r + 1),
    ι (A r) (r + 1) (orderInclusion (A r) (Nat.le_succ r) a) = 4 ∧
    ι (A r) (r + 1) b = 2 ∧
    ¬ ∃ a' : higherInfinitesimals (A r) r, orderInclusion (A r) (Nat.le_succ r) a' = b

private theorem readback_of_powers (r : ℕ) (h4 : (4 : A r) ^ (r + 1) = 0)
    (h2 : (2 : A r) ^ (r + 2) = 0) (hne : (2 : A r) ^ (r + 1) ≠ 0) : readback r := by
  let := adjacentOrderRing r
  let four : 𝟙_ Type ⟶ A r := ↾fun _ ↦ 4
  let two : 𝟙_ Type ⟶ A r := ↾fun _ ↦ 2
  have hf : four ^ (r + 1) = 0 := by
    apply evalUnit_injective r
    rw [map_pow, map_zero]
    exact h4
  have ht : two ^ (r + 2) = 0 := by
    apply evalUnit_injective r
    rw [map_pow, map_zero]
    exact h2
  let a := lift (A r) r four hf
  let b := lift (A r) (r + 1) two ht
  have ha : (a ≫ orderInclusion (A r) (Nat.le_succ r)) ≫ ι (A r) (r + 1) = four := by
    rw [Category.assoc, orderInclusion_ι]
    exact lift_ι _ _ _ _
  have hb : b ≫ ι (A r) (r + 1) = two := lift_ι _ _ _ _
  refine ⟨a PUnit.unit, b PUnit.unit, ConcreteCategory.congr_hom ha PUnit.unit,
    ConcreteCategory.congr_hom hb PUnit.unit, ?_⟩
  rintro ⟨x, hx⟩
  let p : 𝟙_ Type ⟶ higherInfinitesimals (A r) r := ↾fun _ ↦ x
  have hcomp : p ≫ orderInclusion (A r) (Nat.le_succ r) = b := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact hx
  have hcoord : p ≫ ι (A r) r = two := by
    rw [← orderInclusion_ι (A r) (Nat.le_succ r), ← Category.assoc, hcomp, hb]
  have h := comp_ι_pow (A r) r p
  rw [hcoord] at h
  have he := congrArg (evalUnit r) h
  rw [map_pow, map_zero] at he
  exact hne he

example : readback 0 := readback_of_powers 0
  (by decide : (4 : ZMod 4) ^ 1 = 0)
  (by decide : (2 : ZMod 4) ^ 2 = 0)
  (by decide : (2 : ZMod 4) ^ 1 ≠ 0)

example : readback 3 := readback_of_powers 3
  (by decide : (4 : ZMod 32) ^ 4 = 0)
  (by decide : (2 : ZMod 32) ^ 5 = 0)
  (by decide : (2 : ZMod 32) ^ 4 ≠ 0)

end OrderInclusionStrictTests
