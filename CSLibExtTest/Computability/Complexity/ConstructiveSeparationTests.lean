/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.ConstructiveSeparation

namespace Cslib.Complexity.Refuters

open MetaMathlibExt.ComplexityTheory

/-- `unary n` is the string of `n` ones. -/
example : unary 3 = [true, true, true] := rfl

/-- A `P`-constructive separation of `f ∉ C` is a separation: if `f ∈ C`, the refuter against
`f` itself would have to print infinitely many strings on which `f` differs from `f`. -/
example (f : DecisionProblem) (C : DecisionComplexityClass)
    (h : ConstructiveSeparation .P f C) : f ∉ C := fun hf => by
  obtain ⟨R, -, -, hinf⟩ := h f hf
  simp at hinf

/-- The same holds for `BPP`-refuters: no coin string makes `f` differ from `f`, so the success
count `0` is never at least two thirds of the `2 ^ q(n)` coin strings. -/
example (f : DecisionProblem) (C : DecisionComplexityClass)
    (h : ConstructiveSeparation .BPP f C) : f ∉ C := fun hf => by
  obtain ⟨q, R, -, -, hinf⟩ := h f hf
  simp at hinf

/-- A constructive separation with list-refuters is a separation: no list contains a string on
which `f` differs from `f`. -/
example (f : DecisionProblem) (C : DecisionComplexityClass)
    (h : ListConstructiveSeparation f C) : f ∉ C := fun hf => by
  obtain ⟨R, -, -, hinf⟩ := h f hf
  simp at hinf

end Cslib.Complexity.Refuters
