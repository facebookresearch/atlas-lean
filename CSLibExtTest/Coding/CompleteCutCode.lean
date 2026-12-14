/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CompleteCutCode

/-! # Cut sizes and complement symmetry on four vertices -/

namespace Cslib.CodingTheory.CompleteCutTests

open CompleteCut LinearCode

private abbrev F := ZMod 2
private def balanced : Fin 4 → F := ![1, 1, 0, 0]
private def singleton : Fin 4 → F := ![1, 0, 0, 0]

-- Two vertices on each side give four undirected crossings, hence eight active coordinates.
example : hammingNorm (cutEncoder 4 balanced) = 8 ∧
    cutEncoder 4 balanced ⟨(0, 3), by decide⟩ = 1 ∧
    cutEncoder 4 balanced ⟨(3, 0), by decide⟩ = 1 ∧
    cutEncoder 4 balanced ⟨(0, 1), by decide⟩ = 0 := by decide

-- Complementary labellings really are different messages even though their encodings agree.
example : balanced + 1 ≠ balanced ∧ cutEncoder 4 (balanced + 1) = cutEncoder 4 balanced :=
  ⟨by decide, (cutEncoder_weight balanced).2.1⟩

-- A singleton cut, unlike the balanced cut, attains the minimum weight on four vertices.
example : Fintype.card {p : Fin 4 × Fin 4 // p.1 ≠ p.2} = 12 ∧
    Module.finrank F (cutEncoder 4).range = 3 ∧ minDist (cutEncoder 4).range = 6 ∧
    hammingNorm (cutEncoder 4 singleton) = 6 := by
  obtain ⟨hn, hk, hd⟩ := cutCode_parameters 4 (by decide)
  exact ⟨hn, hk, hd, by decide⟩

-- For two vertices the code has just the two repeated-bit words and distance two.
example : Module.finrank F (cutEncoder 2).range = 1 ∧ minDist (cutEncoder 2).range = 2 :=
  (cutCode_parameters 2 (by decide)).2

end Cslib.CodingTheory.CompleteCutTests
