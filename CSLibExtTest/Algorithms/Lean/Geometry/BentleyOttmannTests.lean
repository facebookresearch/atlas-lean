/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann
meta import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests of the Bentley–Ottmann sweep

Run exact-rational fixtures of the queue updates and the output stream. The closed evaluations
are executed tests, not assertions installed as axioms in the library.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

private meta def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private meta def interruption : Fin 3 → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (10, 10))
  | 1 => ((9, 0), (1, 8))
  | _ => ((2, 4), (3, 4))

private meta def stateAfter (k : ℕ) : Option (State ℚ 3) :=
  (List.range k).foldl (fun s _ => s.bind fun t => (step interruption t).map Prod.fst)
    (some initial)

private meta def crossingAB : Event ℚ 3 := .crossing (0, 1) (9 / 2, 9 / 2)

#eval check "schedule first adjacent crossing" <|
  decide ((stateAfter 2).map (fun s => s.queue.contains crossingAB) = some true)

-- The horizontal segment starts between the other two, then leaves before they cross.
#eval check "cancel broken adjacency" <|
  decide ((stateAfter 3).map (fun s => (s.status, s.queue.contains crossingAB)) =
    some ([0, 2, 1], false))

#eval check "reschedule after finish" <|
  decide ((stateAfter 4).map (fun s => (s.status, s.queue.contains crossingAB)) =
    some ([0, 1], true))

#eval check "swap the two segments without requeuing their crossing" <|
  decide ((stateAfter 5).map (fun s => (s.status, s.queue.contains crossingAB)) =
    some ([1, 0], false))

#eval check "rescheduled crossing is emitted exactly once" <|
  decide (reports interruption = some [(9 / 2, 9 / 2)])

private meta def threeCrossings : Fin 3 → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (8, 8))
  | 1 => ((1, 6), (7, 0))
  | _ => ((9, 2), (-1, 2))

-- All three crossings are discovered dynamically; reports arrive in abscissa order.
#eval check "three dynamically discovered crossings" <|
  decide (reports threeCrossings = some [(2, 2), (7 / 2, 7 / 2), (5, 2)])

#eval check "stream reports to a count without retaining the points" <|
  decide (sweep threeCrossings (fun count _ => count + 1) (0 : ℕ) = some 3)

#eval check "never schedule the current abscissa" <|
  decide (schedule threeCrossings (7 / 2) (0, 1) = none)

#eval check "never schedule behind the sweep" <|
  decide (schedule threeCrossings 4 (0, 1) = none)

#eval check "reject a crossing event for nonconsecutive segments" <|
  decide (statusPatch threeCrossings [0, 2, 1] (.crossing (0, 1) (7 / 2, 7 / 2)) = none)

#eval check "parallel segments do not cross" <|
  decide (crossingPoint (n := 2) (K := ℚ)
    (fun i => if i = 0 then ((0, 0), (4, 0)) else ((1, 1), (3, 1))) 0 1 = none)

#eval check "an endpoint contact is not a proper crossing" <|
  decide (crossingPoint (n := 2) (K := ℚ)
    (fun i => if i = 0 then ((0, 0), (4, 0)) else ((1, 0), (3, 1))) 0 1 = none)

#eval check "the empty sweep terminates with zero fuel" <|
  decide (sweep (n := 0) (K := ℚ) (fun i => Fin.elim0 i) (fun count _ => count + 1)
    (0 : ℕ) = some 0)

example (S : Fin 4 → (ℝ × ℝ) × (ℝ × ℝ)) {zs : List (ℝ × ℝ)} (h : reports S = some zs)
    {z : ℝ × ℝ} (hz : z ∈ zs) :
    ∃ i j, i ≠ j ∧ z ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 :=
  reports_sound S h z hz

example (state : State ℝ 3) (hn : state.status.Nodup)
    (he : (pendingEndpoints state.queue).length ≤ 6)
    (hk : (state.queue.filterMap Event.crossingKey).Nodup)
    (hs : state.queue.filterMap Event.crossingKey ⊆ adjacentKeys state.status) :
    state.status.length + state.queue.length ≤ 12 :=
  live_slots_le state hn he hk hs

/-! ## Execution-model controls -/

private def twoSegments : Fin 2 → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (4, 4))
  | _ => ((1, 3), (3, 1))

section

variable {n : ℕ} (S : Fin n → (ℚ × ℚ) × (ℚ × ℚ))

/-- Observe the extracted events and both lists of edits from the actual event transitions. -/
private def trace : ℕ → State ℚ n → Option (List (Event ℚ n) × ℕ)
  | 0, s => if s.queue = [] then some ([], 0) else none
  | fuel + 1, s =>
    if s.queue = [] then some ([], 0)
    else
      match extractNext S s.queue with
      | none => none
      | some (e, rest) =>
        match statusPatch S s.status e with
        | none => none
        | some p => (trace fuel ⟨p.status, updateQueue S (eventX S e) p rest⟩).map
            fun result => (e :: result.1, result.2 + p.removed.length + p.added.length)

private theorem execution_of_trace : ∀ (fuel : ℕ) (s : State ℚ n) (es : List (Event ℚ n)) (k : ℕ),
    trace S fuel s = some (es, k) → Execution S s es k := by
  intro fuel
  induction fuel with
  | zero =>
    intro s es k h
    unfold trace at h
    split at h
    · next hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact .done hq
    · contradiction
  | succ fuel ih =>
    intro s es k h
    unfold trace at h
    split at h
    · next hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact .done hq
    · split at h
      · contradiction
      · next e rest hex =>
        split at h
        · contradiction
        · next p hp =>
          cases hr : trace S fuel ⟨p.status, updateQueue S (eventX S e) p rest⟩ with
          | none => rw [hr] at h; contradiction
          | some result =>
            rw [hr] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
            exact .next hex hp (ih _ _ _ hr)

/-- The state after a specified number of successful reference steps. -/
private def iterateState : ℕ → State ℚ n → Option (State ℚ n)
  | 0, s => some s
  | fuel + 1, s => (step S s).bind fun r => iterateState fuel r.1

private theorem reachable_of_iterateState : ∀ (fuel : ℕ) (s t : State ℚ n), Reachable S s →
    iterateState S fuel s = some t → Reachable S t := by
  intro fuel
  induction fuel with
  | zero => intro s t hs h; cases h; exact hs
  | succ fuel ih =>
    intro s t hs h
    unfold iterateState at h
    cases hst : step S s with
    | none => rw [hst] at h; contradiction
    | some r =>
      rw [hst] at h
      exact ih r.1 t (.next hs hst) h

end

-- The five actual events create one adjacency at the second start and break it at a finish.
example : ∃ es, Execution twoSegments initial es 2 ∧ es.length = 5 := by
  have h : trace twoSegments 5 initial =
      some ([.start 0, .start 1, .crossing (0, 1) (2, 2), .finish 1, .finish 0], 2) := by
    decide +kernel
  exact ⟨_, execution_of_trace twoSegments 5 initial _ 2 h, rfl⟩

-- A step that reports a crossing still contributes its post-swap state to the space invariant.
example : Reachable twoSegments ⟨[1, 0], [.finish 0, .finish 1]⟩ :=
  reachable_of_iterateState twoSegments 3 initial _ .initial (by decide +kernel)

-- Two segments, five events and two edits: initialization, status/extraction and queue charges.
example : abstractWork 2 5 2 = (4 + 30 + 4) * 3 := by
  have h : Nat.clog 2 3 = 2 := by decide
  simp [abstractWork, h]

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
