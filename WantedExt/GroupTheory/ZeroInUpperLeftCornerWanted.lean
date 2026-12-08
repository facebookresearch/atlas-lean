/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.GeneratedSemigroup
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace WantedExt.GroupTheory.ZeroInUpperLeftCornerWanted

/-- **Zero in the upper left corner.** For a finite family `M` of square integer matrices,
specify the proposition that holds exactly when a nonempty product of generators has
upper-left entry zero. The dimension hypothesis `hn` ensures that the first row and column
exist; with zero-based indexing, the source's entry `N₁₁` is `N ⟨0, hn⟩ ⟨0, hn⟩`.

Source: V. Halava, T. Harju and M. Hirvensalo, *Undecidability bounds for integer matrices
using Claus instances*, International Journal of Foundations of Computer Science 18(5)
(2007), 931–948, §1, Problem 6 and the preceding remark (authors' copy numbering),
doi:10.1142/S0129054107005066. -/
def_wanted zeroInUpperLeftCornerProblem (n k : ℕ) (hn : 0 < n)
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ) :
    {P : Prop // P ↔ ∃ N ∈ Matrix.generatedSemigroup M, N ⟨0, hn⟩ ⟨0, hn⟩ = 0}

end WantedExt.GroupTheory.ZeroInUpperLeftCornerWanted
