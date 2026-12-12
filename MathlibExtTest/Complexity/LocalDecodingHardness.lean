/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Complexity.LocalDecodingHardness
import Mathlib.Tactic

/-! # A one-query repetition decoder and an adaptive substitution test -/

namespace MathlibExt.Complexity.LocalDecodingHardnessTest
open LocalDecodingHardness Finset
local notation "Bits" n:max => Fin n → Bool

-- Two message positions, four repetitions of each. The query consists of the sought
-- position followed by two independent random index bits.
private def enc (f : Bits 1 → Bool) (j : Bits 3) := f (fun i ↦ j (i.castAdd 2))
private def decoder : Net 3 true (1 + 2) 1 := .ask rfl

private theorem local_ok (f : Bits 1 → Bool) (g : Bits 3 → Bool) (h : error (enc f) g < 1/4)
    (x : Bits 1) : 2/3 ≤ success decoder g f x := by
  let bad := univ.filter fun j ↦ enc f j ≠ g j
  have hc : bad.card < 2 := by
    change (bad.card : ℝ) / 2^3 < 1/4 at h
    exact_mod_cast (show (bad.card : ℝ) < 2 by linarith)
  let localBad := univ.filter fun z : Bits 2 ↦ ¬g (Fin.append x z) = f x
  have inj : localBad.card ≤ bad.card := by
    apply card_le_card_of_injOn (Fin.append x)
    · intro z hz; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      have he : enc f (Fin.append x z) = f x := by simp [enc, Fin.append_left]
      rw [he]; exact Ne.symm (mem_filter.mp hz).2
    · intro z _ z' _ he; funext i; simpa only [Fin.append_right] using congrFun he (i.natAdd 1)
  have split := card_filter_add_card_filter_not (s := univ) (p := fun z : Bits 2 ↦
    g (Fin.append x z) = f x)
  change _ + localBad.card = _ at split; norm_num at split
  have count : 3 ≤ (univ.filter fun z : Bits 2 ↦ g (Fin.append x z) = f x).card := by omega
  change 2/3 ≤ ((_ : ℕ) : ℝ) / 2^2
  exact (show (2/3 : ℝ) ≤ 3 / 2^2 by norm_num).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by norm_num))

example : ListDecodes enc (1/4) (fun _ (_ : Bits 0) ↦ {()}) (fun _ ↦ decoder) :=
  singleton_decodes enc _ decoder local_ok

-- Exactly two flips can be concentrated in one repetition block, at distance precisely 1/4.
-- Decoding that position then succeeds only half the time. This checks the strict boundary.
private def received (j : Bits 3) := j 0 && j 1
example : error (enc (fun _ ↦ false)) received = 1/4 ∧
    success decoder received (fun _ ↦ false) (fun _ ↦ true) = 1/2 := by
  have h1 : (univ.filter fun j : Bits 3 ↦ enc (fun _ ↦ false) j ≠ received j).card = 2 := by decide
  have h2 : (univ.filter fun z : Bits 2 ↦ decoder.eval received (Fin.append (fun _ : Fin 1 ↦ true) z)
    0 = false).card = 2 := by decide
  unfold error success; rw [h1, h2]; norm_num

-- The second oracle gate queries the first gate's answer, not the original address.
private def twoQueries : Net 1 true 1 1 := .seq (.ask rfl) (.ask rfl)
private def invert : Net 1 false 1 1 := .seq (.route fun _ ↦ Sum.inr 0) .nand
example : twoQueries.charge 1 0 = 0 ∧ twoQueries.charge 0 1 = 2 ∧
    (Net.compile invert twoQueries).charge 1 0 = 2 ∧
    ∀ x, (Net.compile invert twoQueries).eval (fun _ ↦ false) x 0 = x 0 := by decide

-- A list of two constant outputs can cover every queried bit separately but has no
-- member computing the identity truth table. Advice must be fixed before seeing x.
example : (∀ x : Bits 1, ∃ a : Bool, a = x 0) ∧ ¬∃ a : Bool, ∀ x : Bits 1, a = x 0 := by decide

end MathlibExt.Complexity.LocalDecodingHardnessTest
