/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.NA.OneStartCost

/-! # Initial ambiguity, empty words, and a strict lower bound -/

namespace OneStartCostTest

private def colored : NFA Bool Bool where
  step q b := {r | r = q ∧ q = b}
  start := Set.univ
  accept := {true}

-- Both old states are initial, of which just one is final. The new start accepts epsilon.
example : [] ∈ colored.withOneStart.accepts := by
  rw [NFA.withOneStart_accepts, NFA.mem_accepts]
  exact ⟨true, rfl, Set.mem_univ _⟩

-- The new start can follow either original state's first transition, but is never reentered.
example : colored.withOneStart.step none false = {some false} := by
  ext u
  change (∃ q, q ∈ colored.stepSet colored.start false ∧ some q = u) ↔ u = some false
  simp [NFA.mem_stepSet, colored]
  exact eq_comm

example : [false,true] ∉ colored.withOneStart.accepts := by
  rw [NFA.withOneStart_accepts]
  simp [NFA.mem_accepts, NFA.mem_stepSet, colored]

private def noStarts : NFA Bool Empty := ⟨fun q => q.elim, ∅, ∅⟩
example : [] ∉ noStarts.withOneStart.accepts := by
  rw [NFA.withOneStart_accepts, NFA.mem_accepts]
  rintro ⟨q, _, _⟩; exact q.elim

-- Three states really can be necessary over a two-letter alphabet.
example : ∃ M : NFA Bool Bool, ∀ {Q : Type} [Fintype Q] (D : NFA Bool Q) (s : Q),
    D.accepts = M.accepts → D.start = {s} → 3 ≤ Fintype.card Q := by
  obtain ⟨M, _, _, _, _, low⟩ := NFA.oneStart_sharp Bool
  exact ⟨M, fun D s h hs => by simpa using (low D h).2 s hs⟩

end OneStartCostTest
