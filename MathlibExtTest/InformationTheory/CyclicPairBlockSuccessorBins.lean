/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicPairBlockSuccessorBins
import Mathlib.Tactic

open InformationTheory

-- Asking for two marked predecessors in the original two-element marked set traps a
-- proper subtour. If counts are reported only by parity bin, another set has the same bins.
example :
    let A := ({0,1} : Finset (Fin 4))
    let ok := fun C : Finset (Fin 4) => ∃ l : List (Fin 4),(∀ i,l.count i=1) ∧ ∃ b : Bool,
      pairTagLap (fun i => decide (i∈C)) (fun i => decide (i∈A)) l b b
    ¬ok A ∧ ∃ C,ok C ∧ ∀ k : ℕ,(C.filter fun i => i.val%2=k).card=
      (A.filter fun i => i.val%2=k).card := by
  let A := ({0,1} : Finset (Fin 4)); have h := cyclic_pair_block_successor_bins A A
  refine ⟨fun e => ?_,(h.2 Nat (fun i => i.val%2) rfl).mpr (Or.inr (Or.inr (Or.inr ?_)))⟩
  · have v := (h.1.mp e).2; rcases v with h|h|h
    · exact h rfl
    · exact (by decide : A≠∅) h
    · exact (by decide : A≠Finset.univ) h
  · exact ⟨0,by decide,2,by decide,by decide⟩
