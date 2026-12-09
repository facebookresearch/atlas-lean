/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.HorizontalBandDraft
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for draft lookup in a table of horizontal bands

The heights `(0, 2, 5)` and areas `(3, 2)` give cumulative volumes `(0, 6, 12)`.
The specification supplies rejection on both sides, interpolation inside both bands,
first-band selection at the shared knot, zero and full-volume endpoints, and scan brackets.

Sources: G. Strang and E. Herman, *Calculus Volume 2*, §2.2, “Determining Volumes by Slicing,”
the constant-cross-section cylinder,
https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing;
T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, §5.2, “Piecewise linear
interpolation,” Eq. (5.2.1), https://fncbook.com/pwlin/.
-/

namespace MathlibExtTest.Physics.HorizontalBandDraft

open WantedExt.Physics

private def heights : Fin 3 → ℚ := ![0, 2, 5]

private def areas : Fin 2 → ℚ := ![3, 2]

private theorem heights_strictMono : StrictMono heights := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide

private theorem areas_pos : ∀ i, 0 < areas i := by
  decide

private theorem table_volume_values : horizontalBandVolume heights areas 0 = 0 ∧
    horizontalBandVolume heights areas 1 = 6 ∧ horizontalBandVolume heights areas 2 = 12 := by
  have spec := horizontalBandDraft_spec 2 (by decide) heights rfl heights_strictMono areas areas_pos
  have hfirst := spec.2.1 0
  change horizontalBandVolume heights areas 1 = horizontalBandVolume heights areas 0 + 3 * (2 - 0)
    at hfirst
  rw [spec.1] at hfirst
  norm_num at hfirst
  have hsecond := spec.2.1 1
  change horizontalBandVolume heights areas 2 = horizontalBandVolume heights areas 1 + 2 * (5 - 2)
    at hsecond
  rw [hfirst] at hsecond
  norm_num at hsecond
  exact ⟨spec.1, hfirst, hsecond⟩

example : horizontalBandVolume heights areas 0 = 0 ∧
    (∀ i : Fin 2, horizontalBandVolume heights areas i.succ =
      horizontalBandVolume heights areas i.castSucc +
        areas i * (heights i.succ - heights i.castSucc)) ∧
    StrictMono (horizontalBandVolume heights areas) ∧
    (∀ i : Fin 2, 0 < heights i.succ - heights i.castSucc ∧ areas i ≠ 0) := by
  have spec := horizontalBandDraft_spec 2 (by decide) heights rfl heights_strictMono areas areas_pos
  exact ⟨spec.1, spec.2.1, spec.2.2.1, spec.2.2.2.1⟩

example : horizontalBandDraft heights areas (-1) = none ∧
    horizontalBandDraft heights areas 13 = none := by
  have spec := horizontalBandDraft_spec 2 (by decide) heights rfl heights_strictMono areas areas_pos
  have rejects := spec.2.2.2.2.1
  refine ⟨(rejects (-1)).mpr (Or.inl (by decide)), (rejects 13).mpr (Or.inr ?_)⟩
  change horizontalBandVolume heights areas 2 < 13
  rw [table_volume_values.2.2]
  decide

example : horizontalBandDraft heights areas 0 = some 0 ∧
    horizontalBandDraft heights areas 12 = some 5 := by
  have spec := horizontalBandDraft_spec 2 (by decide) heights rfl heights_strictMono areas areas_pos
  refine ⟨spec.2.2.2.2.2.2.1, ?_⟩
  have hfull := spec.2.2.2.2.2.2.2.1
  change horizontalBandDraft heights areas (horizontalBandVolume heights areas 2) = some 5 at hfull
  simpa only [table_volume_values.2.2] using hfull

example : horizontalBandIndex heights areas 6 = some 0 ∧
    horizontalBandDraft heights areas 6 = some 2 := by
  have spec := horizontalBandDraft_spec 2 (by decide) heights rfl heights_strictMono areas areas_pos
  have hknot := spec.2.2.2.2.2.2.2.2 0
  change horizontalBandIndex heights areas (horizontalBandVolume heights areas 1) = some 0 ∧
    horizontalBandDraft heights areas (horizontalBandVolume heights areas 1) = some 2 at hknot
  simpa only [table_volume_values.2.1] using hknot

example : ∃ i : Fin 2, horizontalBandIndex heights areas 3 = some i ∧ i = 0 ∧
    horizontalBandVolume heights areas i.castSucc ≤ 3 ∧
    3 ≤ horizontalBandVolume heights areas i.succ ∧
    horizontalBandDraft heights areas 3 = some 1 := by
  have spec := horizontalBandDraft_spec 2 (by decide) heights rfl heights_strictMono areas areas_pos
  have hmax : (3 : ℚ) ≤ horizontalBandVolume heights areas (Fin.last 2) := by
    change (3 : ℚ) ≤ horizontalBandVolume heights areas 2
    rw [table_volume_values.2.2]
    decide
  obtain ⟨i, hi, _, hl, hu, _, hd⟩ := spec.2.2.2.2.2.1 3 (by decide) hmax
  have hi0 : i = 0 := by
    by_contra hne
    have hi1 : i = 1 := by
      apply Fin.ext
      have : i.val ≠ 0 := fun e => hne (Fin.ext e)
      omega
    rw [hi1] at hl
    change horizontalBandVolume heights areas 1 ≤ 3 at hl
    rw [table_volume_values.2.1] at hl
    norm_num at hl
  subst i
  refine ⟨0, hi, rfl, hl, hu, ?_⟩
  change horizontalBandDraft heights areas 3 =
    some (0 + (3 - horizontalBandVolume heights areas 0) / 3) at hd
  simpa only [table_volume_values.1, sub_zero, zero_add,
    div_self (by decide : (3 : ℚ) ≠ 0)] using hd

example : ∃ i : Fin 2, horizontalBandIndex heights areas 9 = some i ∧ i = 1 ∧
    (∀ j : Fin 2, j < i → horizontalBandVolume heights areas j.succ < 9) ∧
    horizontalBandVolume heights areas i.castSucc < 9 ∧
    9 ≤ horizontalBandVolume heights areas i.succ ∧
    horizontalBandDraft heights areas 9 = some (7 / 2) := by
  have spec := horizontalBandDraft_spec 2 (by decide) heights rfl heights_strictMono areas areas_pos
  have hmax : (9 : ℚ) ≤ horizontalBandVolume heights areas (Fin.last 2) := by
    change (9 : ℚ) ≤ horizontalBandVolume heights areas 2
    rw [table_volume_values.2.2]
    decide
  obtain ⟨i, hi, hearlier, _, hu, hstrict, hd⟩ := spec.2.2.2.2.2.1 9 (by decide) hmax
  have hi1 : i = 1 := by
    by_contra hne
    have hi0 : i = 0 := by
      apply Fin.ext
      have : i.val ≠ 1 := fun e => hne (Fin.ext e)
      omega
    rw [hi0] at hu
    change (9 : ℚ) ≤ horizontalBandVolume heights areas 1 at hu
    rw [table_volume_values.2.1] at hu
    norm_num at hu
  subst i
  refine ⟨1, hi, rfl, hearlier, hstrict (by decide), hu, ?_⟩
  change horizontalBandDraft heights areas 9 =
    some (2 + (9 - horizontalBandVolume heights areas 1) / 2) at hd
  rw [table_volume_values.2.1] at hd
  convert hd using 1; norm_num

end MathlibExtTest.Physics.HorizontalBandDraft
