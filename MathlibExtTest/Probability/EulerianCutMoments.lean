/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EulerianCutMoments
import Mathlib.Tactic

/-! # A triangle, parallel edge labels, and a loop

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3.4, Algorithm 2.39, p. 31, samples a loopless cut. These finite diagnostics check the joint edge law, including extensions outside that setting. -/

namespace EulerianCutMomentsTest
open Finset ProbabilityTheory.EulerianCutMoments
private def next : Fin 3 → Fin 3 := ![1, 2, 0]

-- Every pair of triangle edges is independent, but their three indicators have even parity.
-- Below the full edge set the iid count holds for every choice of target bits.
example (U : Finset (Fin 3)) (h : U.card ≤ 2) (b : Fin 3 → Bool) :
    2 ^ U.card * (univ.filter fun x : Fin 3 → Bool ↦ ∀ e ∈ U, cut id next x e = b e).card = 8 := by
  revert b h U; decide +kernel

example : let S := (univ : Finset (Fin 3))
    (univ.filter fun x : Fin 3 → Bool ↦ ∀ e ∈ S, cut id next x e = true).card = 0 ∧
      (univ.filter fun x : Fin 3 → Bool ↦ (S.filter fun e ↦ cut id next x e).card = 2).card = 6 ∧
      (∑ x : Fin 3 → Bool, (2:ℤ)^(S.filter fun e ↦ cut id next x e).card) = 26 := by decide +kernel

-- Two parallel edges have identical indicators. A loop is never cut, even on a one-vertex graph.
example : (univ.filter fun x : Bool → Bool ↦
    ∀ e : Bool, cut (fun _ ↦ false) (fun _ ↦ true) x e = e).card = 0 ∧
    EvenSet (fun _ : Bool ↦ false) (fun _ ↦ true) univ ∧
    EvenSet (fun _ : Unit ↦ ()) (fun _ ↦ ()) univ := by
  unfold EvenSet; decide +kernel

end EulerianCutMomentsTest
