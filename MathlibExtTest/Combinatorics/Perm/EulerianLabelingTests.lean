/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.EulerianLabelings
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Labelings of the three-letter reversal

The reversal `[2,1,0]` forces two strict rises in a descent labeling. Over `Fin 3` the only
descent labeling is `[0,1,2]` and the only stable-sort input is `[2,1,0]`. Over `Fin 2` both
fibers are empty. The forward and inverse fiber maps are checked on these actual tuples.
-/

noncomputable section

namespace ReversalLabelingTests

open Equiv.Perm

private def reversal : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem strict_rises {m : ℕ} (g : DescentLabeling reversal m) :
    (g.val 0).val < (g.val 1).val ∧ (g.val 1).val < (g.val 2).val := by
  constructor
  · exact g.property.2 0 (by decide) (by unfold descentPositions; decide)
  · exact g.property.2 1 (by decide) (by unfold descentPositions; decide)

private theorem ascent_value (g : DescentLabeling reversal 3) : g.val = ![0, 1, 2] := by
  obtain ⟨h01, h12⟩ := strict_rises g
  have h2 := (g.val 2).isLt
  funext i
  fin_cases i
  · apply Fin.ext
    change (g.val 0).val = 0
    omega
  · apply Fin.ext
    change (g.val 1).val = 1
    omega
  · apply Fin.ext
    change (g.val 2).val = 2
    omega

private theorem no_binary_labeling (g : DescentLabeling reversal 2) : False := by
  obtain ⟨h01, h12⟩ := strict_rises g
  have h2 := (g.val 2).isLt
  omega

private def ascent : DescentLabeling reversal 3 := ⟨![0, 1, 2], by
  constructor
  · decide
  · intro j hj _
    fin_cases j
    · change (0 : Fin 3) < 1
      decide
    · change (1 : Fin 3) < 2
      decide
    · change (2 : ℕ) + 1 < 3 at hj
      omega⟩

private theorem sort_reversal : Tuple.sort (![2, 1, 0] : Fin 3 → Fin 3) = reversal := by
  apply Eq.symm
  apply Tuple.eq_sort_iff.mpr
  refine ⟨by decide, ?_⟩
  unfold IsStable
  decide

private def sortInput : {f : Fin 3 → Fin 3 // Tuple.sort f = reversal} :=
  ⟨![2, 1, 0], sort_reversal⟩

example (g : DescentLabeling reversal 3) : g.val = ![0, 1, 2] := ascent_value g

example (f : Fin 3 → Fin 3) : Tuple.sort f = reversal ↔ f = ![2, 1, 0] := by
  constructor
  · intro hf
    have hg : f ∘ reversal = ![0, 1, 2] :=
      ascent_value ((sortFiberEquivDescentLabeling reversal) ⟨f, hf⟩)
    funext i
    fin_cases i
    · have h := congrFun hg (2 : Fin 3)
      change f 0 = 2 at h
      exact h
    · have h := congrFun hg (1 : Fin 3)
      change f 1 = 1 at h
      exact h
    · have h := congrFun hg (0 : Fin 3)
      change f 2 = 0 at h
      exact h
  · rintro rfl
    exact sort_reversal

example : ((sortFiberEquivDescentLabeling reversal) sortInput).val = ![0, 1, 2] := by
  change (![2, 1, 0] : Fin 3 → Fin 3) ∘ reversal = ![0, 1, 2]
  decide

example : ((sortFiberEquivDescentLabeling reversal).symm ascent).val = ![2, 1, 0] := by
  change (![0, 1, 2] : Fin 3 → Fin 3) ∘ reversal.symm = ![2, 1, 0]
  decide

example (f : Fin 3 → Fin 2) : Tuple.sort f ≠ reversal := by
  intro hf
  exact no_binary_labeling ((sortFiberEquivDescentLabeling reversal) ⟨f, hf⟩)

example : Fintype.card (DescentLabeling reversal 3) = 1 := by
  rw [card_descentLabeling]
  decide

example : Fintype.card (DescentLabeling reversal 2) = 0 := by
  rw [card_descentLabeling]
  decide

example : Fintype.card {f : Fin 3 → Fin 3 // Tuple.sort f = reversal} = 1 := by
  rw [card_sortFiber]
  decide

example : Fintype.card {f : Fin 3 → Fin 2 // Tuple.sort f = reversal} = 0 := by
  rw [card_sortFiber]
  decide

end ReversalLabelingTests
