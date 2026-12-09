/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.OrderInclusion

/-! Two strict order raises preserve a nonzero repeated mixed product of a tuple of exact
order three. -/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace OrderInclusionCompositionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 81
private abbrev T := 𝟙_ Type
private abbrev D (k : ℕ) := higherInfinitesimalsTuple R k 3
private def coeff : Fin 3 → R := ![3, 6, 12]
private def entry (i : Fin 3) : T ⟶ R := ↾fun _ ↦ coeff i

private theorem words (w : Fin 4 → Fin 3) : (∏ j, entry (w j)) = 0 := by
  rw [Fin.prod_univ_four]
  apply ConcreteCategory.hom_ext
  intro t
  change coeff (w 0) * coeff (w 1) * coeff (w 2) * coeff (w 3) = 0
  exact (by decide : ∀ a b c d, coeff a * coeff b * coeff c * coeff d = 0)
    (w 0) (w 1) (w 2) (w 3)

private def point : T ⟶ D 3 := lift R 3 3 entry words
private abbrev raise34 : D 3 ⟶ D 4 := orderInclusion R 3 (by decide : 3 ≤ 4)
private abbrev raise46 : D 4 ⟶ D 6 := orderInclusion R 3 (by decide : 4 ≤ 6)
private abbrev raise36 : D 3 ⟶ D 6 := orderInclusion R 3 (by decide : 3 ≤ 6)
private def successive : T ⟶ D 6 := point ≫ raise34 ≫ raise46
private def direct : T ⟶ D 6 := point ≫ raise36

private def readAt {k : ℕ} (p : T ⟶ D k) (i : Fin 3) : R := (p ≫ coord R k 3 i) PUnit.unit

private theorem read_point (i : Fin 3) : readAt point i = coeff i :=
  ConcreteCategory.congr_hom (lift_coord R 3 3 entry words i) PUnit.unit

private theorem read_successive (i : Fin 3) : readAt successive i = coeff i := by
  unfold readAt successive
  rw [Category.assoc, Category.assoc, orderInclusion_coord, orderInclusion_coord]
  exact read_point i

private theorem read_direct (i : Fin 3) : readAt direct i = coeff i := by
  unfold readAt direct
  rw [Category.assoc, orderInclusion_coord]
  exact read_point i

private def mixed {k : ℕ} (p : T ⟶ D k) : R := readAt p 0 * readAt p 2 * readAt p 0

example : (readAt successive 0, readAt successive 1, readAt successive 2) = (3, 6, 12) ∧
    mixed successive = 27 := by
  simp only [mixed, read_successive]
  decide

example : (readAt direct 0, readAt direct 1, readAt direct 2) = (3, 6, 12) ∧
    mixed direct = 27 := by
  simp only [mixed, read_direct]
  decide

private theorem orderTwo_mixed (p : T ⟶ D 2) : mixed p = 0 := by
  let w : Fin 3 → Fin 3 := ![0, 2, 0]
  have h := prod_coord R 2 3 p w
  rw [Fin.prod_univ_three] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

example : ¬ ∃ p : T ⟶ D 2, p ≫ orderInclusion R 3 (by decide : 2 ≤ 3) = point := by
  rintro ⟨p, hp⟩
  have read (i : Fin 3) : readAt p i = coeff i := by
    have h := congrArg (fun q : T ⟶ D 3 ↦ readAt q i) hp
    unfold readAt at h
    rw [Category.assoc, orderInclusion_coord] at h
    exact h.trans (read_point i)
  have h := orderTwo_mixed p
  simp only [mixed, read] at h
  exact (by decide : coeff 0 * coeff 2 * coeff 0 ≠ 0) h

example : successive = direct :=
  congrArg (point ≫ ·) (orderInclusion_comp R 3 (by decide : 3 ≤ 4) (by decide : 4 ≤ 6))

end OrderInclusionCompositionTest
