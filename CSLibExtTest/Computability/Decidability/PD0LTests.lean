/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.PD0L

/-! # Tests for periodically iterated morphisms -/

open Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability.PD0L

private def grow : Language.Hom Bool Bool :=
  Language.Hom.lift fun a => if a then [true] else [false, true]

private def growSystem : PD0L Bool 1 where
  morphism := fun _ => grow
  seed := [false]
  seed_prefix := by
    rw [cyclicSubst_cons, cyclicSubst_nil]
    exact ⟨[true], by simp [grow, Language.Hom.lift_eq_flatMap]⟩

private theorem grow_ones (n : ℕ) :
    MetaMathlibExt.morphExtend (fun a => grow [a])
      (List.replicate n true) = List.replicate n true := by
  induction n with
  | zero => rw [List.replicate_zero, MetaMathlibExt.morphExtend_nil]
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, MetaMathlibExt.morphExtend_append,
      MetaMathlibExt.morphExtend_singleton, ih]
    simp [grow, Language.Hom.lift_eq_flatMap]

-- Independently, a grows to ab, and every old b remains unchanged.
private theorem grow_iterates (n : ℕ) : growSystem.iterate n = false :: List.replicate n true := by
  induction n with
  | zero => rw [PD0L.iterate_zero]; rfl
  | succ n ih =>
    rw [PD0L.iterate_succ, ih, PD0L.cyclicSubst_one, ← List.singleton_append,
      MetaMathlibExt.morphExtend_append, MetaMathlibExt.morphExtend_singleton]
    change grow [false] ++
      MetaMathlibExt.morphExtend (fun a => grow [a])
        (List.replicate n true) = _
    rw [grow_ones]
    simp [grow, Language.Hom.lift_eq_flatMap, List.replicate_succ]

example : growSystem.Productive := by
  apply growSystem.productive_iff.mpr
  intro i
  exact ⟨i, by simp [grow_iterates]⟩

example : growSystem.word 2 = some true := by
  have hi : 2 < (growSystem.iterate 2).length := by simp [grow_iterates]
  rw [growSystem.word_eq_getElem hi]
  simp [grow_iterates]

private def eraseFalse : Language.Hom Bool Bool :=
  Language.Hom.lift fun a => if a then [true] else []

private theorem erase_true : cyclicSubst (fun _ : Fin 1 => eraseFalse) [true] = [true] := by
  rw [cyclicSubst_cons, cyclicSubst_nil]
  simp [eraseFalse, Language.Hom.lift_eq_flatMap]

private def stationary : PD0L Bool 1 where
  morphism := fun _ => eraseFalse
  seed := [true]
  seed_prefix := erase_true.symm ▸ List.prefix_rfl

private theorem stationary_iterates (n : ℕ) : stationary.iterate n = [true] := by
  induction n with
  | zero => rw [PD0L.iterate_zero]; rfl
  | succ n ih => rw [PD0L.iterate_succ, ih]; exact erase_true

example : stationary.Erasing := by
  apply stationary.erasing_iff.mpr
  refine ⟨0, false, ?_⟩
  rw [cyclicSubst_cons, cyclicSubst_nil]
  simp [stationary, eraseFalse, Language.Hom.lift_eq_flatMap]

example : stationary.word 1 = none :=
  (stationary.word_eq_none_iff 1).mpr (fun k => by simp [stationary_iterates])

-- A letter-to-letter coding changes a present symbol, but does not fill absent positions.
example : (stationary.word 0).map (fun b => if b then (7 : ℕ) else 2) = some 7 := by
  have hi : 0 < (stationary.iterate 0).length := by simp only [stationary_iterates]; decide
  rw [stationary.word_eq_getElem hi]
  simp only [stationary_iterates]
  rfl

example : (stationary.word 1).map (fun _ => 7) = none := by
  have h := (stationary.word_eq_none_iff 1).mpr (fun k => by simp [stationary_iterates])
  rw [h]
  rfl

private def alternate (i : Fin 2) : Language.Hom Bool Bool :=
  if i = 0 then Language.Hom.lift (fun a => [a]) else grow

-- The two occurrences of a have different images because they occur at different phases.
private theorem alternate_first : cyclicSubst alternate [false, false] = [false, false, true] := by
  rw [cyclicSubst_cons, cyclicSubst_cons, cyclicSubst_nil]
  have hzero : (⟨0 % 2, by decide⟩ : Fin 2) = 0 := rfl
  simp [hzero, alternate, grow, Language.Hom.lift_eq_flatMap]

private theorem alternate_odd :
    cyclicSubst alternate [false, false, true] = [false, false, true, true] := by
  rw [cyclicSubst_cons, cyclicSubst_cons, cyclicSubst_cons, cyclicSubst_nil]
  simp [alternate, grow, Language.Hom.lift_eq_flatMap]

private theorem alternate_even :
    cyclicSubst alternate [false, false, true, true] = [false, false, true, true, true] := by
  rw [cyclicSubst_cons, cyclicSubst_cons, cyclicSubst_cons, cyclicSubst_cons, cyclicSubst_nil]
  simp [alternate, grow, Language.Hom.lift_eq_flatMap]

private def alternating : PD0L Bool 2 where
  morphism := alternate
  seed := [false, false, true]
  seed_prefix := by rw [alternate_odd]; exact ⟨[true], rfl⟩

example : cyclicSubst alternate [false, false] = [false, false, true] := alternate_first

-- The odd-length seed does not advance the initial phase of the next substitution.
example : alternating.iterate 2 = [false, false, true, true, true] := by
  rw [PD0L.iterate_succ, PD0L.iterate_succ, PD0L.iterate_zero]
  change cyclicSubst alternate (cyclicSubst alternate [false, false, true]) = _
  rw [alternate_odd, alternate_even]

end CSLibExtTest.Computability.Decidability.PD0L
