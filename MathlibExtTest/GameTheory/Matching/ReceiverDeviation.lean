/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ReceiverDeviation

namespace MathlibExtTest.GameTheory.Matching.ReceiverDeviation

open MathlibExt.GameTheory.Matching.ReceiverDeviation

-- Check which of two simultaneous offers is rejected. In the changed run the proposer
-- initially displaced from receiver zero then displaces somebody at a different receiver.
example : let p := market.1; let r := market.2; let s := Function.update r 0 (Equiv.swap 0 2)
    (∀ i, state p r 1 i = ![0, 1, 0] i) ∧ (∀ i, state p s 1 i = ![1, 0, 0] i) ∧
    (∀ i, state p s 2 i = ![1, 0, 1] i) ∧ (∀ i, state p s 3 i = ![1, 1, 1] i) := by decide

-- All three possible partners are actually reached by reports in the single fixed market.
-- Promoting the eventual favorite is not, on its own, the mechanism: truth already ranks it first.
example : Partner market.1 (Function.update market.2 0 (Equiv.refl _)) 0 0 ∧
    Partner market.1 (Function.update market.2 0 (Equiv.swap 0 1)) 0 1 ∧
    Partner market.1 (Function.update market.2 0 (Equiv.swap 0 2)) 0 2 := by
  simp only [report_outcome]; decide

-- True stability need not be lost in this example: no proposer and receiver would both
-- strictly prefer one another to their partners in the changed terminal assignment.
example : let μ : Fin 3 → Fin 3 := ![1, 2, 0]; let inv : Fin 3 → Fin 3 := ![2, 0, 1]
    (∀ i, offer market.1 (state market.1 (Function.update market.2 0 (Equiv.swap 0 2)) 3) i =
      some (μ i)) ∧ (∀ j, μ (inv j) = j) ∧ ∀ i j,
      ¬ ((market.1 i).symm j < (market.1 i).symm (μ i) ∧ market.2 j i < market.2 j (inv j)) := by
  decide

-- At size two, both offer first to receiver zero. Even if that receiver reverses its list,
-- truthful reporting keeps its favorite, and the changed completed state cannot improve on it.
example : let p : Fin 2 → Equiv.Perm (Fin 2) := fun _ => Equiv.refl _
    let r : Fin 2 → Equiv.Perm (Fin 2) := fun _ => Equiv.refl _
    Finished p (state p r 1) ∧ offer p (state p r 1) 0 = some 0 ∧
      offer p (state p (Function.update r 0 (Equiv.swap 0 1)) 1) 1 = some 0 ∧ r 0 0 < r 0 1 := by
  unfold Finished ExistsUnique; decide

open MathlibExt.GameTheory.Matching.RuralHospitals in
-- The bridge in the truthful run: the proposal matching sends proposer zero to receiver zero.
example : proposalMatching (proposerPrefs market.1) (receiverPrefs market.2) 0 = some 0 := by
  have fin : Finished market.1 (state market.1 market.2 1) := swap_trace.2.2.2.1
  rw [← partner_iff_proposalMatching _ _ fin, partner_iff_of_finished _ _ fin]; decide

open MathlibExt.GameTheory.Matching.RuralHospitals in
-- The bridge in the changed run: receiver zero is now matched with proposer two, no longer
-- with proposer zero.
example : let r' := Function.update market.2 0 (Equiv.swap 0 2)
    proposalMatching (proposerPrefs market.1) (receiverPrefs r') 2 = some 0 ∧
      proposalMatching (proposerPrefs market.1) (receiverPrefs r') 0 ≠ some 0 := by
  intro r'
  have fin : Finished market.1 (state market.1 r' 3) := swap_trace.2.2.2.2.2.1
  simp only [ne_eq, ← partner_iff_proposalMatching _ _ fin, partner_iff_of_finished _ _ fin]
  decide

end MathlibExtTest.GameTheory.Matching.ReceiverDeviation
