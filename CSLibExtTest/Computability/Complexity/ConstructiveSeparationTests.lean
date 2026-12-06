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

/-- The same holds for `ZPP`-refuters: no coin string may print a string, since `f` never
differs from `f`, so the count `0` of printing coin strings is never at least two thirds. -/
example (f : DecisionProblem) (C : DecisionComplexityClass)
    (h : ConstructiveSeparation .ZPP f C) : f ∉ C := fun hf => by
  obtain ⟨q, R, -, -, hinf⟩ := h f hf
  refine hinf (Set.Finite.subset Set.finite_empty fun n hn => ?_)
  obtain ⟨hr, hcount⟩ := hn
  have hempty : {r : Fin (q.eval n) → Bool | (R (unary n, List.ofFn r)).1 = true} = ∅ :=
    Set.eq_empty_of_forall_notMem fun r hr' => hr r hr' rfl
  rw [hempty, Set.ncard_empty] at hcount
  have : 0 < 2 ^ q.eval n := Nat.two_pow_pos _
  omega

/-- A constructive separation with list-refuters is a separation: no list contains a string on
which `f` differs from `f`. -/
example (f : DecisionProblem) (C : DecisionComplexityClass)
    (h : ListConstructiveSeparation f C) : f ∉ C := fun hf => by
  obtain ⟨R, -, -, hinf⟩ := h f hf
  simp at hinf

end Cslib.Complexity.Refuters
