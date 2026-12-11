/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.Color

/-! # Colours, edge permutations and traces -/

namespace MetaMathlibExt.FourColor

open Color EdgePerm

/-! ### Colour arithmetic -/

-- Colour sum is bitwise exclusive or on the two-bit expansions.
example : c1 + c2 = c3 := rfl
example : c3 + c1 = c2 := rfl
example : c2 + c2 = 0 := add_self c2

-- `ccons` builds a colour from its bits and `cbit1`, `cbit0` read them back.
example : ccons true false = c2 := rfl
example : (cbit1 c3, cbit0 c3) = (true, true) := rfl
example : cbit0 (c1 + c3) = (cbit0 c1 ^^ cbit0 c3) := cbit0_add c1 c3

-- Distinct colours have a nonzero sum.
example : c1 + c2 ≠ 0 := fun h => absurd ((add_eq_zero_iff_eq c1 c2).1 h) (by decide)

/-! ### Edge permutations -/

-- `e231` cycles the nonzero colours and fixes `c0`.
example : (e231 c1, e231 c2, e231 c3, e231 c0) = (c2, c3, c1, c0) := rfl

-- The inverse of the 3-cycle `e231` is `e312`, and it undoes `e231`.
example : e231.inv = e312 := rfl
example : e312 (e231 c3) = c3 := inv_permc e231 c3

-- Edge permutations commute with colour sums.
example : e213 (c1 + c3) = e213 c1 + e213 c3 := permc_add e213 c1 c3

-- The colours other than `c2` are `c0`, `e312 c2 = c1` and `e231 c2 = c3`.
example : (e312 c2, e231 c2) = (c1, c3) := rfl
example (d : Color) : d = c0 ∨ d = c2 ∨ d = e312 c2 ∨ d = e231 c2 :=
  other_colors c2 (by decide) d

-- `permt` applies an edge permutation to every colour of a sequence.
example : permt e132 [c1, c2, c3, c0] = [c1, c3, c2, c0] := rfl
example : permt e132 (permt e132 [c1, c2, c3]) = [c1, c2, c3] := etrace_id _

/-! ### Traces -/

-- The trace of a perimeter colouring sums cyclically consecutive colours.
example : trace [c1, c2, c3] = [c3, c1, c2] := by decide
example : trace [c1, c1, c2, c3] = [c0, c3, c1, c2] := by decide
example : ptrace [c1, c2, c3] = [c3, c1] := by decide
example : ctrace [c3, c1] = [c3, c1, c2] := by decide
example : urtrace [c1, c2, c3] = [c2, c3, c1] := by decide

-- `untrace` rebuilds a colouring from its first colour and its trace.
example : untrace c1 [c3, c1, c2] = [c1, c2, c3] := by decide
example : untrace c1 (trace [c1, c2, c3]) = [c1, c2, c3] := untrace_trace c1 [c2, c3]
example : trace (untrace c2 [c3, c1, c2]) = [c3, c1, c2] := trace_untrace c2 _ (by decide)

-- The round trip holds for every colouring of length three.
example : ∀ a b c : Color, untrace a (trace [a, b, c]) = [a, b, c] := by decide

-- Recolouring by a constant sum leaves the trace unchanged.
example : trace ([c1, c2, c3].map (c2 + ·)) = trace [c1, c2, c3] := trace_addc c2 _

-- Traces commute with rotation and reversal.
example : trace ([c1, c2, c2, c3].rotate 1) = [c0, c1, c2, c3] := by
  rw [trace_rot]
  decide
example : trace [c3, c2, c1] = ((trace [c1, c2, c3]).reverse).rotate 1 :=
  trace_rev [c1, c2, c3]

/-! ### Normalised tails -/

-- A trace is proper when it does not start with `c0`.
example : (properTrace [c2, c1], properTrace [c0, c1]) = (true, false) := rfl

-- The seminormalised tail of `[c2, c1, c3]` is the odd tail `[c3, c2]`; `etail` makes it even.
example : ttail [c2, c1, c3] = [c3, c2] := by decide
example : evenTrace [c2, c1, c3] = false := by decide
example : etail [c2, c1, c3] = [c2, c3] := by decide
example : evenTail (etail [c2, c1, c3]) = true := even_etail _

-- An improper trace has the failure tail `[c0]`.
example : etail [c0, c1] = [c0] := by decide

-- `etail` forgets edge permutations: `[c3, c2, c1]` is `[c2, c1, c3]` under `e231`.
example : permt e231 [c2, c1, c3] = [c3, c2, c1] := rfl
example : etail (permt e231 [c2, c1, c3]) = etail [c2, c1, c3] := etail_permt e231 _
example : etail [c3, c2, c1] = [c2, c3] := by decide

-- `etrace` swaps `c2` and `c3` in an odd trace.
example : etrace [c1, c3, c2] = [c1, c2, c3] := by decide

-- `eptrace` forgets injective recolourings of the perimeter.
example : eptrace [c1, c2, c1] = [c1] := by decide
example : eptrace ([c1, c2, c1].map e213) = [c1] :=
  (eptrace_inj _ _ (permc_injective e213)).trans (by decide)

end MetaMathlibExt.FourColor
