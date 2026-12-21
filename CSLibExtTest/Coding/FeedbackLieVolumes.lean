/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FeedbackLieVolumes
import Mathlib.Tactic

/-! # Tests for feedback list volumes

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §5.1, Proposition 5.5(2), p. 134, treats a fixed code. The feedback transcripts and finite first-reply obstruction below are independent examples. -/

open Cslib.CodingTheory.FeedbackLieVolumes
namespace FeedbackLieVolumesTest

-- With three secrets and one lie, the sphere bound allows four questions (15 ≤ 16),
-- but the first binary partition sends at least two truthful candidates to the same side.
example : 3 * volume 4 1 0 ≤ 2^4 ∧
    ¬ ∃ t : Plan (Fin 3) 4, ∀ w, (feasible t (fun _ ↦ 0) 1 w).card ≤ 1 := by
  refine ⟨by decide, ?_⟩; rintro ⟨t, ht⟩
  have H := odd_penalty (r := 1) (n := 3) (by decide : Fintype.card (Fin 3) = 2*1+1) t 1 1 ht
  norm_num [volume, Nat.choose] at H

private def repeatBit : (n : ℕ) → Plan Bool n
  | 0 => .done
  | n+1 => .ask id fun _ ↦ repeatBit n

-- Two secrets can be separated with three replies even with one lie; the leaf lists
-- all have size exactly one, so the basic volume bound is attained here.
example : ∀ w, (feasible (repeatBit 3) (fun _ ↦ 0) 1 w).card = 1 := by decide +kernel

-- The truthful path is false,false. A lie on the first round changes the second question:
-- true,true (ordinary distance two) is feasible, while true,false (distance one) is not.
private def follow : Plan Unit 2 := .ask (fun _ ↦ false) fun b ↦ .ask (fun _ ↦ b) fun _ ↦ .done
example : lies follow () ![true,true] = 1 ∧ lies follow () ![true,false] = 2 := by decide

end FeedbackLieVolumesTest
