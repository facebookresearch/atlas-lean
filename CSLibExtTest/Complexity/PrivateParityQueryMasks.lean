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
    (∀ (r : Fin 2 → ZMod 2), (r, r + unit (1 : Fin 2)) ≠ (0, unit (0 : Fin 2))) := by
  refine ⟨(attainment 1).2.1, ?_, ?_⟩
  · norm_num [coins, PMF.ofFintype_apply, two]
  · intro r; simpa only [zero_add] using joint (coins 1) (fun _ x => x) (fun i x => x + unit i)
      (attainment 1).1 (by decide : (1 : Fin 2) ≠ 0) r 0
