/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleOrbitFixed
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# A three-cycle and a separate orbit

Permutations fixing label `3` act on four coordinates. The two orbit coordinates are `3` and
`6` in `ZMod 27`: their mixed product is `18`, but every length-three word vanishes.
A tuple with different entries at labels `0` and `2` is moved by the cycle `(0 1 2)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleOrbitFixedTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev G := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)
private abbrev Orbit := MulAction.orbitRel.Quotient G (Fin 4)
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private abbrev T := PUnit.{1}

private def tag (i : Fin 4) : Fin 2 := if i = 3 then 1 else 0

private theorem tag_smul (g : G) (i : Fin 4) : tag (g • i) = tag i := by
  have hg : (g.val : Equiv.Perm (Fin 4)) 3 = 3 := g.property
  have he : g • i = 3 ↔ i = 3 := by
    change g.val i = 3 ↔ i = 3
    constructor
    · intro h
      exact g.val.injective (h.trans hg.symm)
    · rintro rfl
      exact hg
  simp only [tag, he]

private theorem tag_eq_of_orbit {i j : Fin 4} (h : MulAction.orbitRel G (Fin 4) i j) :
    tag i = tag j := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  exact tag_smul g j

private theorem orbit_of_tag_eq (i j : Fin 4) (h : tag i = tag j) :
    MulAction.orbitRel G (Fin 4) i j := by
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨⟨Equiv.swap i j, ?_⟩, ?_⟩
  · change Equiv.swap i j 3 = 3
    by_cases hi : i = 3
    · subst i
      have hj : j = 3 := by
        by_contra hn
        simp [tag, hn] at h
      subst j
      simp
    · have hj : j ≠ 3 := by
        rintro rfl
        simp [tag, hi] at h
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)
  · exact Equiv.swap_apply_right i j

private def number : Orbit → Fin 2 := Quotient.lift tag (fun _ _ ↦ tag_eq_of_orbit)

private def numbering : Orbit ≃ Fin 2 := Equiv.ofBijective number ⟨by
  intro a b
  induction a using Quotient.inductionOn with
  | _ i =>
    induction b using Quotient.inductionOn with
    | _ j => exact fun h ↦ Quotient.sound (orbit_of_tag_eq i j h), by
  intro i
  refine ⟨Quotient.mk _ (if i = 0 then (0 : Fin 4) else 3), ?_⟩
  exact ((by decide : ∀ j : Fin 2, tag (if j = 0 then 0 else 3) = j) i)⟩

private def cycle : G :=
  ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2, by
    change (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2) 3 = 3
    decide⟩

example : cycle • (0 : Fin 4) = 1 ∧ cycle • (1 : Fin 4) = 2 ∧
    cycle • (2 : Fin 4) = 0 := by
  change cycle.val 0 = 1 ∧ cycle.val 1 = 2 ∧ cycle.val 2 = 0
  decide

private def data (j : Fin 2) : R := if j = 0 then 3 else 6
private def fixedData (i : Fin 4) : R := data (tag i)
private def badData (i : Fin 4) : R := if i = 0 then 3 else 6

private def tuple {n : ℕ} (f : Fin n → R) (h : ∀ w : Fin 3 → Fin n, ∏ j, f (w j) = 0) :
    T ⟶ D n :=
  lift R 2 n (fun i ↦ ↾fun _ ↦ f i) (fun w ↦ by
    rw [Fin.prod_univ_three]
    apply ConcreteCategory.ext_apply
    intro _
    change f (w 0) * f (w 1) * f (w 2) = 0
    simpa only [Fin.prod_univ_three] using h w)

private theorem tuple_coord {n : ℕ} (f : Fin n → R) (h : ∀ w : Fin 3 → Fin n, ∏ j, f (w j) = 0)
    (i : Fin n) : (tuple f h ≫ coord R 2 n i) PUnit.unit = f i := by
  unfold tuple
  rw [lift_coord]
  rfl

private def smaller : T ⟶ D 2 := tuple data (by decide)
private def original : T ⟶ D 4 := tuple fixedData (by decide)
private def mismatch : T ⟶ D 4 := tuple badData (by decide)

private theorem original_fixed (g : G) :
    (permutationAction R 2 4 T).smul (MulAction.toPerm g) original = original := by
  apply higherInfinitesimalsTuple.hom_ext R 2 4
  intro i
  rw [permutationAction_coord]
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  unfold original
  rw [tuple_coord, tuple_coord]
  change data (tag (g⁻¹ • i)) = data (tag i)
  rw [tag_smul]

private abbrev comparison := orbitFixedTupleEquiv (T := T) R 2 numbering
private def up : T ⟶ D 4 := (comparison smaller).val
private def down : T ⟶ D 2 := comparison.symm ⟨original, original_fixed⟩

private theorem readUp (i : Fin 4) : (up ≫ coord R 2 4 i) PUnit.unit = fixedData i := by
  change ((smaller ≫ select R 2 (fun j ↦ numbering (Quotient.mk _ j))) ≫
    coord R 2 4 i) PUnit.unit = _
  rw [Category.assoc, select_coord]
  unfold smaller
  exact tuple_coord data _ (tag i)

private theorem readDown (j : Fin 2) : (down ≫ coord R 2 2 j) PUnit.unit = data j := by
  let i := (numbering.symm j).out
  have h : tag i = j := calc
    tag i = numbering (Quotient.mk _ i) := rfl
    _ = numbering (numbering.symm j) := congrArg numbering (Quotient.out_eq _)
    _ = j := numbering.apply_symm_apply j
  change ((original ≫ select R 2 (fun j ↦ (numbering.symm j).out)) ≫
    coord R 2 2 j) PUnit.unit = _
  rw [Category.assoc, select_coord]
  unfold original
  exact (tuple_coord fixedData _ i).trans (congrArg data h)

example : (up ≫ coord R 2 4 0) PUnit.unit = 3 ∧ (up ≫ coord R 2 4 3) PUnit.unit = 6 :=
  ⟨(readUp 0).trans (by decide), (readUp 3).trans (by decide)⟩

example : (down ≫ coord R 2 2 0) PUnit.unit = 3 ∧ (down ≫ coord R 2 2 1) PUnit.unit = 6 :=
  ⟨(readDown 0).trans (by decide), (readDown 1).trans (by decide)⟩

example : (down ≫ coord R 2 2 0) PUnit.unit * (down ≫ coord R 2 2 1) PUnit.unit = 18 := by
  rw [readDown, readDown]
  decide

example : (∏ j : Fin 3, up ≫ coord R 2 4 (![0, 3, 0] j)) = 0 :=
  prod_coord R 2 4 up ![0, 3, 0]

example : (permutationAction R 2 4 T).smul (MulAction.toPerm cycle) mismatch ≠ mismatch := by
  intro h
  have h' := congrArg (fun z : T ⟶ D 4 ↦ (z ≫ coord R 2 4 0) PUnit.unit) h
  change ((_ ≫ coord R 2 4 0) _ : R) = (mismatch ≫ coord R 2 4 0) PUnit.unit at h'
  rw [show ((permutationAction R 2 4 T).smul (MulAction.toPerm cycle) mismatch ≫
      coord R 2 4 0) = mismatch ≫ coord R 2 4 2 from by
    have hinv : (MulAction.toPerm cycle : Equiv.Perm (Fin 4))⁻¹ 0 = 2 := by
      change cycle.val.symm 0 = 2
      decide
    rw [permutationAction_coord, hinv]] at h'
  unfold mismatch at h'
  rw [tuple_coord, tuple_coord] at h'
  exact (by decide : badData 2 ≠ badData 0) h'

end HigherTupleOrbitFixedTest
