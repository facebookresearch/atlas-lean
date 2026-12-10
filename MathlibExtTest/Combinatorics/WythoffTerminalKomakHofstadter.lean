/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffTerminalKomakHofstadter

/-! First values of the Komak sequence from its Hofstadter recursion. -/

namespace MetaMathlibExt.WythoffTerminalKomakHofstadterTest

private theorem hofstadterF_two_values :
    hofstadterF 2 0 = 0 ∧ hofstadterF 2 1 = 1 ∧ hofstadterF 2 2 = 1 ∧ hofstadterF 2 3 = 2 ∧
      hofstadterF 2 4 = 3 := by
  decide

private theorem komakG_two : komakG 2 = 1 := by
  obtain ⟨-, h1, hrec⟩ := komakG_hofstadter
  obtain ⟨g0, g1, -, -, -⟩ := hofstadterF_two_values
  rw [hrec 2 le_rfl]
  simp [g0, g1, h1]

private theorem komakG_three : komakG 3 = 1 := by
  obtain ⟨-, -, hrec⟩ := komakG_hofstadter
  obtain ⟨-, g1, g2, -, -⟩ := hofstadterF_two_values
  rw [hrec 3 (by decide)]
  simp [g1, g2]

-- `G(2) < G(3)`, so `g(4) = 1 - g(G(3)) = 1 - g(2)`; `G(1) = G(2)` gave `g(3) = 1`.
example : komakG 4 = 0 := by
  obtain ⟨-, -, hrec⟩ := komakG_hofstadter
  obtain ⟨-, -, g2, g3, -⟩ := hofstadterF_two_values
  rw [hrec 4 (by decide)]
  simp [g2, g3, komakG_two]

example : komakG 5 = 0 := by
  obtain ⟨-, -, hrec⟩ := komakG_hofstadter
  obtain ⟨-, -, -, g3, g4⟩ := hofstadterF_two_values
  rw [hrec 5 (by decide)]
  simp [g3, g4, komakG_three]

end MetaMathlibExt.WythoffTerminalKomakHofstadterTest
