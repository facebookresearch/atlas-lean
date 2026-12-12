/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FDProjectionCoverLowerBound

/-! # Small instances of the projected FD cover lower bound -/

namespace Cslib.Databases.FDProjectionCoverTests

open FDProjectionCover

-- At zero indices, the sole original rule is the empty determinant for the goal.
example : premises 0 = {⟨∅, {Sum.inl none}⟩} := by decide

example (G : Finset (FD (Attr 0))) (hG : IsCover (premises 0) (retained 0) G) : 1 ≤ G.card :=
  card_cover_ge hG

-- At two indices the source has five dependencies; at least four must survive in any cover.
example : (premises 2).card = 5 := by decide

example : (retained 2).card = 5 := by decide

example : (Sum.inl (some (0 : Fin 2)) : Attr 2) ∉ retained 2 := by decide

example (G : Finset (FD (Attr 2))) (hG : IsCover (premises 2) (retained 2) G) : 4 ≤ G.card :=
  card_cover_ge hG

end Cslib.Databases.FDProjectionCoverTests
