/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.OOZDuality

open MetaMathlibExt

private abbrev AdmissibleWords : Set (List ℕ) :=
  {w | (∀ a ∈ w, 1 ≤ a) ∧ ∀ a ∈ w.head?, 2 ≤ a}

private noncomputable abbrev word (w : List ℕ) : List ℕ →₀ ℚ := Finsupp.single w 1

-- The head weights at 2 and 3 are both 1; the tail weights at 1 and 2 are both 1.
-- In particular the (2, 1) term must be added back when both proper drops are subtracted.
private lemma small_images :
    oozToBZ [3, 2] = word [2, 1] + word [2, 2] + word [3, 1] + word [3, 2] ∧
    oozToBZ [3, 1] = word [2, 1] + word [3, 1] ∧
    oozToBZ [2, 2] = word [2, 1] + word [2, 2] ∧
    oozToBZ [2, 1] = word [2, 1] := by
  have h23 : Finset.Icc 2 3 = {2, 3} := by decide
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;>
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    norm_num [oozToBZ_cons_apply, oozToBZTail_apply, h23, h12, Finsupp.single_apply, Nat.choose]
  all_goals
    by_cases ha2 : a = 2 <;> by_cases ha3 : a = 3 <;>
      by_cases hb1 : b = 1 <;> by_cases hb2 : b = 2 <;>
      norm_num [ha2, ha3, hb1, hb2, eq_comm] at *

private noncomputable def preimage : List ℕ →₀ ℚ :=
  word [3, 2] - word [3, 1] - word [2, 2] + word [2, 1]

private lemma image_preimage : Finsupp.linearCombination ℚ oozToBZ preimage = word [3, 2] := by
  simp only [preimage, map_add, map_sub, Finsupp.linearCombination_single, one_smul,
    small_images.1, small_images.2.1, small_images.2.2.1, small_images.2.2.2]
  abel

example : Finsupp.linearCombination ℚ oozToBZ (word []) = word [] := by
  simp [oozToBZ_nil]

example : Finsupp.linearCombination ℚ oozToBZ (word [3, 2]) ∈
    Finsupp.supported ℚ ℚ AdmissibleWords := by
  rw [Finsupp.linearCombination_single, one_smul, small_images.1]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Finsupp.single_mem_supported ℚ 1 (by decide)

example : ∃ x ∈ Finsupp.supported ℚ ℚ AdmissibleWords,
    Finsupp.linearCombination ℚ oozToBZ x = word [3, 2] := by
  refine ⟨preimage, ?_, image_preimage⟩
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
    exact Finsupp.single_mem_supported ℚ 1 (by decide)

-- On the line through the signed preimage, the coefficient at (3, 2) recovers the input scalar.
example (a b : ℚ) :
    Finsupp.linearCombination ℚ oozToBZ (a • preimage) =
      Finsupp.linearCombination ℚ oozToBZ (b • preimage) ↔ a = b := by
  simp only [map_smul, image_preimage]
  constructor
  · intro h
    simpa [Finsupp.smul_apply] using congrArg (fun f : List ℕ →₀ ℚ => f [3, 2]) h
  · rintro rfl
    rfl

example : Set.BijOn (Finsupp.linearCombination ℚ oozToBZ)
    (Finsupp.supported ℚ ℚ AdmissibleWords) (Finsupp.supported ℚ ℚ AdmissibleWords) :=
  bijOn_linearCombination_oozToBZ
