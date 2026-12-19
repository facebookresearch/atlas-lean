/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PrivateParityQueryMasks
import Mathlib.Tactic

/-! # Parity-query masks on two and three entries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.6, pp. 272–273, motivates the individual-server privacy
requirement. The mask supports, exact probabilities and joint distinguishers here are local tests.
-/

open PrivateParityQueryMasks Finset
open scoped ENNReal

private theorem two (a b : ZMod 2) : (∑ j : Fin (1 + 1), ![a, b] j) = a + b := by
  revert a b; decide

private theorem three : (∑ j : Fin (2 + 1), (![1, 1, 1] : Fin 3 → ZMod 2) j) = 1 := by decide

-- Two entries: the first server sees 00 or 11, and the second sees 01 or 10. Both masks in
-- each support have probability 1/2 regardless of which entry is requested.
example (i : Fin 2) : (optimal 1).queryLaw false i ![1, 1] = (2 : ℝ≥0∞)⁻¹ ∧
    (optimal 1).queryLaw false i ![1, 0] = 0 ∧ (optimal 1).queryLaw true i ![0, 1] = (2 : ℝ≥0∞)⁻¹ ∧
    (optimal 1).queryLaw true i ![0, 0] = 0 := by
  have h (s : Bool) := ((attainment 1).2.2 s i).2
  norm_num [h, two]; intro hn; exact (hn (by decide)).elim

-- Three entries: each of the two servers needs at least four masks. The witnesses are the
-- four even/odd masks respectively, including the fully populated odd mask, each with mass 1/4.
example (s : Bool) (i : Fin 3) : (masks ((optimal 2).queryLaw s i)).card = 4 ∧
    (optimal 2).queryLaw true i ![1, 1, 1] = (4 : ℝ≥0∞)⁻¹ ∧
    (optimal 2).queryLaw false i ![1, 1, 1] = 0 := by
  refine ⟨((attainment 2).2.2 s i).1, ?_⟩
  have h (t : Bool) := ((attainment 2).2.2 t i).2
  norm_num [h, three]

-- Each server separately has the same law, yet colluding servers recover the index by adding
-- their two queries. This concrete event has positive mass at request 0 and none at request 1.
example : (optimal 1).PerfectlyPrivate ∧ coins 1 (![0, 0] : Fin 2 → ZMod 2) ≠ 0 ∧
    (∀ (r : Fin 2 → ZMod 2), (r, r + Pi.single (1 : Fin 2) 1) ≠ (0, Pi.single (0 : Fin 2) 1)) := by
  refine ⟨(attainment 1).2.1, ?_, ?_⟩
  · simp [coins, Cslib.Probability.PMF.uniformOfFinset_apply]
  · intro r; simpa only [zero_add] using joint (coins 1) (fun _ x => x)
      (fun i x => x + Pi.single i 1) (attainment 1).1 (by decide : (1 : Fin 2) ≠ 0) r 0

-- One database bit: the first server always receives the mask `0` and the second the mask `1`.
example : (optimal 0).queryLaw false 0 ![0] = 1 ∧ (optimal 0).queryLaw true 0 ![1] = 1 ∧
    (masks ((optimal 0).queryLaw false 0)).card = 1 := by
  have h (s : Bool) := ((attainment 0).2.2 s 0).2
  refine ⟨?_, ?_, ((attainment 0).2.2 false 0).1⟩ <;> simp [h]


-- A null coin: the coin `true` has probability zero, and on it both servers get the mask `0`.
-- The one-server laws are those of `optimal 0`, yet correctness fails at that coin.
private noncomputable def nullCoin :=
  scheme (PMF.pure false) (fun (_ : Fin 1) (_ : Bool) => (0 : Fin 1 → ZMod 2))
    (fun (i : Fin 1) (r : Bool) => if r then (0 : Fin 1 → ZMod 2) else Pi.single i 1)

example : (∀ s i, nullCoin.queryLaw s i = (optimal 0).queryLaw s i) ∧
    ¬ nullCoin.PerfectlyCorrect := by
  refine ⟨fun s i => PMF.ext fun a => ?_, fun hc => ?_⟩
  · rw [((attainment 0).2.2 s i).2]
    have ha : a = ![a 0] := by funext j; fin_cases j; rfl
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    change (PMF.pure false).map _ a = _
    rw [PMF.pure_map]
    cases s <;> rw [ha] <;> generalize a 0 = x <;> fin_cases x <;>
      simp (config := { decide := true }) [nullCoin, scheme, PMF.pure_apply]
  · have h := congrFun ((correct_iff _ _ _).1 hc 0 true) 0
    simp at h
