/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingForestPrecedenceDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingForestPrecedence

open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling (Task)
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance Prec PrecedenceWellFormed PrecedenceFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceResourceSchedulingInstance) :
    resourceConstrainedSchedulingForestPrecedenceDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceFeasible i := by
  simp [resourceConstrainedSchedulingForestPrecedenceDec, bitDecode_bitEncode]

open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
  (Task req bound running)
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance Prec PrecedenceWellFormed PrecedenceFeasible)

/-- Short name for the instance type. -/
private abbrev Inst : Type := PrecedenceResourceSchedulingInstance

/-- If every task ends by the deadline, the precedence pairs are respected, and the processor and
resource limits hold at each time before the deadline, the schedule is feasible. -/
private theorem feasible_of (i : Inst) (σ : Task i.1 → ℕ) (hD : ∀ t, σ t + 1 ≤ i.1.2.2.2.2)
    (hprec : ∀ t t', Prec i t t' → σ t + 1 ≤ σ t')
    (hsmall : ∀ u < i.1.2.2.2.2, (running i.1 σ u).card ≤ i.1.1 ∧
      ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k) :
    PrecedenceFeasible i := by
  have hempty : ∀ u, ¬ u < i.1.2.2.2.2 → running i.1 σ u = ∅ := fun u hu =>
    Finset.filter_eq_empty_iff.2 fun t _ h => by have := hD t; omega
  refine ⟨σ, hD, fun u => ?_, hprec, fun u k hk => ?_⟩
  · by_cases hu : u < i.1.2.2.2.2
    · exact (hsmall u hu).1
    · simp [hempty u hu]
  · by_cases hu : u < i.1.2.2.2.2
    · exact (hsmall u hu).2 k hk
    · simp [hempty u hu]

/-- Two processors, one resource of size `1`, task `0` needing `1` before task `1` needing `0`,
deadline `2`. -/
private abbrev yes : Inst := ((2, 1, [1], [[1], [0]], 2), [(0, 1)])

/-- The same with deadline `1`. -/
private abbrev no : Inst := ((2, 1, [1], [[1], [0]], 1), [(0, 1)])

/-- The single pair is a strict order. -/
private theorem yes_strict : IsStrictOrder (Task yes.1) (Prec yes) :=
  { irrefl := by unfold Prec; decide, trans := by unfold Prec; decide }

/-- `yes` is well formed with a partial order. -/
private theorem yes_prec : PrecedenceWellFormed yes :=
  ⟨by unfold ResourceConstrainedScheduling.WellFormed; decide, by decide, yes_strict⟩

/-- `no` is well formed with a partial order. -/
private theorem no_prec : PrecedenceWellFormed no :=
  ⟨by unfold ResourceConstrainedScheduling.WellFormed; decide, by decide, yes_strict⟩

/-- Task `0` at time `0`, task `1` at time `1`. -/
private theorem yes_feasible : PrecedenceFeasible yes :=
  feasible_of _ (fun t => t) (by decide) (by unfold Prec; decide) (by decide)

/-- Task `1` must start after task `0` ends, at `1` or later, and then misses the deadline `1`. -/
private theorem no_infeasible : ¬ PrecedenceFeasible no := by
  rintro ⟨σ, hD, -, hprec, -⟩
  have h := hprec 0 1 (by unfold Prec; decide)
  have h1 := hD 1
  have hd : no.1.2.2.2.2 = 1 := rfl
  omega

/-- The decision problem accepts `yes`. -/
example : resourceConstrainedSchedulingForestPrecedenceDec (bitEncode yes) = true := by
  have hw : WellFormed yes :=
    ⟨yes_prec, rfl, rfl, Or.inl (by unfold ImmediatePredecessor Prec; decide)⟩
  simp [resourceConstrainedSchedulingForestPrecedenceDec, bitDecode_bitEncode, hw, yes_feasible]

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧
    resourceConstrainedSchedulingForestPrecedenceDec (bitEncode no) = false := by
  refine ⟨?_, ?_⟩
  · exact ⟨no_prec, rfl, rfl, Or.inl (by unfold ImmediatePredecessor Prec; decide)⟩
  simp [resourceConstrainedSchedulingForestPrecedenceDec, bitDecode_bitEncode, no_infeasible]

/-- The order `0, 1 < 2, 3` (each of `0`, `1` below each of `2`, `3`), no resource use, deadline
`2`. -/
private abbrev grid : Inst :=
  ((2, 1, [1], [[0], [0], [0], [0]], 2), [(0, 2), (0, 3), (1, 2), (1, 3)])

/-- Task `0` has two immediate successors and task `2` two immediate predecessors, so the order is
neither an in-forest nor an out-forest: the instance is feasible (`0`, `1` at time `0`, `2`, `3`
at time `1`) but malformed. -/
example : PrecedenceFeasible grid ∧ ¬ WellFormed grid := by
  refine ⟨feasible_of _ (fun t => if (t : ℕ) < 2 then 0 else 1) (by decide)
    (by unfold Prec; decide) (by decide), ?_⟩
  rintro ⟨-, -, -, h | h⟩
  · exact absurd (h 0 2 3 (by unfold ImmediatePredecessor Prec; decide)
      (by unfold ImmediatePredecessor Prec; decide)) (by decide)
  · exact absurd (h 2 0 1 (by unfold ImmediatePredecessor Prec; decide)
      (by unfold ImmediatePredecessor Prec; decide)) (by decide)

/-- Three processors are not two. -/
example : ¬ WellFormed (((3, 1, [1], [[0]], 1), []) : Inst) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : resourceConstrainedSchedulingForestPrecedenceDec [true] = false := by
  have h : bitDecode (α := PrecedenceResourceSchedulingInstance) [true] = none := rfl
  simp [resourceConstrainedSchedulingForestPrecedenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingForestPrecedence
