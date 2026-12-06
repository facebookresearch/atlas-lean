/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CircularArcColoringDefs

namespace MetaMathlibExt.Complexity.NPComplete.CircularArcColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : CircularArcColoringInstance) :
    circularArcColoringDec (bitEncode i) = true ↔
      WellFormed i ∧ CircularArcColoringFeasible i := by
  simp [circularArcColoringDec, bitDecode_bitEncode]

/-- An arc `(a, b)` with `a > b` wraps around: `(3, 0)` contains `3` and `0` but not `1`. -/
example : OnArc (3, 0) 3 ∧ OnArc (3, 0) 0 ∧ ¬ OnArc (3, 0) 1 ∧ OnArc (1, 2) 2 := by
  unfold OnArc; decide

/-- The arcs `(3, 0)` and `(1, 2)` on four points are disjoint, so one colour suffices. -/
private theorem apart_feasible :
    CircularArcColoringFeasible ((4, [(3, 0), (1, 2)], 1) : CircularArcColoringInstance) :=
  ⟨fun _ => 0, by unfold Meet OnArc; decide⟩

/-- The decision problem accepts the disjoint arcs with one colour. -/
example : circularArcColoringDec
    (bitEncode ((4, [(3, 0), (1, 2)], 1) : CircularArcColoringInstance)) = true := by
  have hw : WellFormed ((4, [(3, 0), (1, 2)], 1) : CircularArcColoringInstance) := by
    unfold WellFormed; decide
  simp [circularArcColoringDec, bitDecode_bitEncode, hw, apart_feasible]

/-- The wrapping arc `(3, 0)` meets `(0, 1)` at `0`, so one colour does not suffice. -/
private theorem wrap_infeasible :
    ¬ CircularArcColoringFeasible ((4, [(3, 0), (0, 1)], 1) : CircularArcColoringInstance) := by
  rintro ⟨f, h⟩
  have hm : Meet ((4, [(3, 0), (0, 1)], 1) : CircularArcColoringInstance) ⟨0, by decide⟩
      ⟨1, by decide⟩ := ⟨0, by decide, by unfold OnArc; decide, by unfold OnArc; decide⟩
  exact h _ _ (by decide) hm (Subsingleton.elim _ _)

/-- The decision problem rejects the well-formed meeting arcs with one colour. -/
example : WellFormed ((4, [(3, 0), (0, 1)], 1) : CircularArcColoringInstance) ∧
    circularArcColoringDec
      (bitEncode ((4, [(3, 0), (0, 1)], 1) : CircularArcColoringInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [circularArcColoringDec, bitDecode_bitEncode, wrap_infeasible]

/-- More colours than arcs are harmless for feasibility alone. -/
private theorem many_colours_feasible :
    CircularArcColoringFeasible ((4, [(0, 1)], 2) : CircularArcColoringInstance) :=
  ⟨fun _ => 0, by unfold Meet OnArc; decide⟩

/-- Well-formedness caps the colours at the number of arcs, so the decision problem rejects it. -/
example : ¬ WellFormed ((4, [(0, 1)], 2) : CircularArcColoringInstance) ∧
    circularArcColoringDec
      (bitEncode ((4, [(0, 1)], 2) : CircularArcColoringInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1)], 2) : CircularArcColoringInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [circularArcColoringDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an endpoint off the circle, and zero colours. -/
example : ¬ WellFormed ((4, [(0, 4)], 1) : CircularArcColoringInstance) ∧
    ¬ WellFormed ((4, [(0, 1)], 0) : CircularArcColoringInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : circularArcColoringDec [true] = false := by
  have h : bitDecode (α := CircularArcColoringInstance) [true] = none := rfl
  simp [circularArcColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.CircularArcColoring
