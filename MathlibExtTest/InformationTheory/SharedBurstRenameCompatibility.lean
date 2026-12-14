/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedBurstRenameCompatibility
import Mathlib.Tactic

open InformationTheory

-- Any one of four suspicions can be omitted to restore a common start; testing all four
-- is inconsistent. Each archive label has multiplicity at most two.
example :
    let ok := fun (w : ℕ → ℕ) s => ∀ i < 9,∀ j < 9,(i < s ∨ s+4 ≤ i) →
      (j < s ∨ s+4 ≤ j) → (w i=w j ↔ i=j)
    ∃ w : Fin 4 → ℕ → ℕ,(∀ j i l t,w j i=w j l → w j l=w j t → i=l ∨ l=t ∨ i=t) ∧
      (¬∃ s,1 ≤ s ∧ s ≤ 4 ∧ ∀ j,ok (w j) s) ∧
      ∀ omitJ : Fin 4,∃ s,1 ≤ s ∧ s ≤ 4 ∧ ∀ j,j≠omitJ → ok (w j) s := by
  simpa using (shared_burst_rename_compatibility 4 (by decide) (fun _ : Unit => ∅)
    (by simp)).2
