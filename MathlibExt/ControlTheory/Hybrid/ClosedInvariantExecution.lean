/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Logic.Relation

/-!
# Closed-invariant hybrid automata

Time steps keep the location fixed and preserve its invariant on a closed interval.
Positive durations allow finite concatenations of continuous arcs that solve the flow
inclusion on their interiors. The joined curve need not be differentiable at a junction.
Jump labels are edge identifiers, so parallel edges may have different guards and resets.
Finite executions and finite paths in the timed transition system reach the same states.
The half-open ODE model uses a separate execution semantics.

The state space is the full product of locations and continuous coordinates.
An initial state need not satisfy its location invariant, and a jump need not start
inside its source invariant. A jump must still land in its target invariant, and each
time step stays inside the invariant, including its endpoints.

## References

* T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya,
  *What's Decidable About Hybrid Automata?*, §2 (multigraph and timed transitions).
  <https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf>
  Their rectangular model uses invariant-respecting states and admits a single smooth arc for each
  positive time transition. Here the sets need not be rectangular, and positive time steps may
  concatenate arcs without requiring a derivative at the join.
* S. Prajna and A. Jadbabaie, *Safety Verification of Hybrid Systems Using Barrier
  Certificates*, §2 (differential inclusion and relational jumps).
  <https://web.mit.edu/~jadbabai/www/papers/hscc04_2.pdf>
  Their well-posedness assumption requires initial states and both endpoints of jumps to satisfy
  their location invariants. Here only the target endpoint of a jump must do so.
-/

public section

namespace ControlTheory.Hybrid

open Set
open scoped NNReal

/-- A hybrid automaton with finite locations `L`, a finite type `E` of named edges, and
    continuous state in real Euclidean space of dimension `n`. Invariants are checked on
    closed time intervals; the invariant sets themselves need not be topologically closed. -/
structure ClosedInvariantAutomaton (L E : Type*) (n : ℕ) [Finite L] [Finite E] where
  /-- Initial states, given by a location and continuous coordinate. -/
  initial : Set (L × EuclideanSpace ℝ (Fin n))
  /-- Permitted continuous coordinates during a dwell at each location. -/
  invariant : L → Set (EuclideanSpace ℝ (Fin n))
  /-- Permitted velocities at each continuous coordinate and location. -/
  flow : L → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))
  /-- The source location of each edge. -/
  source : E → L
  /-- The target location of each edge. -/
  target : E → L
  /-- The source coordinates enabling an edge. -/
  guard : E → Set (EuclideanSpace ℝ (Fin n))
  /-- The possible post-jump coordinates for an edge at a given source coordinate. -/
  reset : E → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))

namespace ClosedInvariantAutomaton

variable {L E : Type*} {n : ℕ} [Finite L] [Finite E]
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "State" => (L × EuclideanSpace ℝ (Fin n))
variable (H : ClosedInvariantAutomaton L E n)

/-- A time step of duration `r` is stationary at duration zero, or follows a finite
    concatenation of positive-duration flow segments. Invariant membership includes both
    endpoints of every segment. -/
inductive TimeStep : ℝ≥0 → State → State → Prop where
  /-- A zero-duration step stays at an invariant state. -/
  | stay (s : State) (hs : s.2 ∈ H.invariant s.1) : TimeStep 0 s s
  /-- A continuous positive-duration arc with admissible interior derivatives and invariant
      membership at every time of its closed interval, including both endpoints. -/
  | segment (l : L) (r : ℝ≥0) (hr : 0 < r) (x : ℝ → Point)
      (continuous : ContinuousOn x (Icc 0 (r : ℝ)))
      (invariant : ∀ t ∈ Icc 0 (r : ℝ), x t ∈ H.invariant l)
      (solves : ∀ t ∈ Ioo 0 (r : ℝ), ∃ v ∈ H.flow l (x t),
        HasDerivWithinAt x v (Icc 0 (r : ℝ)) t) :
      TimeStep r (l, x 0) (l, x r)
  /-- Concatenate at a shared state and add the elapsed durations. -/
  | append {r q : ℝ≥0} {s t u : State} :
      TimeStep r s t → TimeStep q t u → TimeStep (r + q) s u

/-- Both endpoints of a time step satisfy their location invariant. -/
theorem TimeStep.endpoint_mem {r : ℝ≥0} {s t : State} (h : H.TimeStep r s t) :
    s.2 ∈ H.invariant s.1 ∧ t.2 ∈ H.invariant t.1 := by
  induction h with
  | stay _ hs => exact ⟨hs, hs⟩
  | segment _ r _ _ _ hInv _ =>
      exact ⟨hInv 0 ⟨le_rfl, r.property⟩, hInv r ⟨r.property, le_rfl⟩⟩
  | append _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- Time steps cannot change the location. -/
theorem TimeStep.location_eq {r : ℝ≥0} {s t : State} (h : H.TimeStep r s t) :
    s.1 = t.1 := by
  induction h with
  | stay => rfl
  | segment => rfl
  | append _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A jump follows a specified edge, checks its guard and reset, and enters a state
    satisfying the target invariant. The pre-jump coordinate need not satisfy the source
    invariant. -/
inductive JumpStep (e : E) : State → State → Prop where
  /-- An enabled reset into the invariant at the target of `e`. -/
  | step (x y : Point) (guard : x ∈ H.guard e) (reset : y ∈ H.reset e x)
      (invariant : y ∈ H.invariant (H.target e)) :
      JumpStep e (H.source e, x) (H.target e, y)

/-- The timed transition relation on `L × ℝⁿ`: left labels are durations, right labels
    are edge identifiers. -/
inductive Transition : ℝ≥0 ⊕ E → State → State → Prop where
  /-- A transition labelled by its duration. -/
  | time {r : ℝ≥0} {s t : State} : TimeStep H r s t → Transition (.inl r) s t
  /-- A transition labelled by the edge traversed. -/
  | jump {e : E} {s t : State} : JumpStep H e s t → Transition (.inr e) s t

-- An omitted dwell is not a claim that a zero-duration time step is enabled.
private abbrev Dwell := Relation.ReflGen (fun s t : State ↦ ∃ r, H.TimeStep r s t)
private abbrev Block (s t : State) := ∃ u e, Dwell H s u ∧ H.JumpStep e u t
private abbrev Step (s t : State) := ∃ label, H.Transition label s t

/-- A finite execution from `s` to `t`: zero or more blocks consisting of an optional
    time step and a jump, followed by an optional final time step. -/
def Executes (s t : State) : Prop :=
  ∃ u, Relation.ReflTransGen (Block H) s u ∧ Dwell H u t

/-- A state is reachable if it ends a finite execution from an initial state.
    Every initial state is reachable by the empty execution, even if it is outside its location
    invariant. An enabled jump from such an initial state also gives a reachable state. -/
def Reachable (t : State) : Prop := ∃ s ∈ H.initial, H.Executes s t

private theorem dwellThenTime {s t u : State} {r : ℝ≥0}
    (d : Dwell H s t) (h : H.TimeStep r t u) : Dwell H s u := by
  cases d with
  | refl => exact .single ⟨r, h⟩
  | single step =>
    obtain ⟨q, hq⟩ := step
    exact .single ⟨q + r, .append hq h⟩

private theorem dwellPath {s t : State} (d : Dwell H s t) : Relation.ReflTransGen (Step H) s t := by
  cases d with
  | refl => exact .refl
  | single step =>
    obtain ⟨r, h⟩ := step
    exact .single ⟨.inl r, .time h⟩

/-- A finite execution connects two states exactly when a finite sequence of labelled
    timed transitions connects them. -/
theorem executes_iff_timedPath (s t : State) :
    H.Executes s t ↔ Relation.ReflTransGen (fun a b ↦ ∃ label, H.Transition label a b) s t := by
  constructor
  · rintro ⟨u, jumps, tail⟩
    have core : Relation.ReflTransGen (Step H) s u := by
      clear tail
      induction jumps with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨_, e, dwell, jump⟩ := h
        exact (ih.trans (dwellPath H dwell)).tail ⟨.inr e, .jump jump⟩
    exact core.trans (dwellPath H tail)
  · intro path
    induction path with
    | refl => exact ⟨s, .refl, .refl⟩
    | tail _ step ih =>
      obtain ⟨u, jumps, tail⟩ := ih
      obtain ⟨_, h⟩ := step
      cases h with
      | time time => exact ⟨u, jumps, dwellThenTime H tail time⟩
      | jump jump => exact ⟨_, jumps.tail ⟨_, _, tail, jump⟩, .refl⟩

/-- Finite execution reachability agrees with reachability from the initial set in the
    timed transition system. -/
theorem reachable_iff_timedPath (t : State) :
    H.Reachable t ↔ ∃ s ∈ H.initial,
      Relation.ReflTransGen (fun a b ↦ ∃ label, H.Transition label a b) s t := by
  constructor <;> rintro ⟨s, hs, h⟩
  · exact ⟨s, hs, (H.executes_iff_timedPath s t).1 h⟩
  · exact ⟨s, hs, (H.executes_iff_timedPath s t).2 h⟩

/-- If the initial states satisfy their location invariants, then so do all reachable states. -/
theorem Reachable.mem_invariant {t : State} (h : H.Reachable t)
    (initial_mem : ∀ s ∈ H.initial, s.2 ∈ H.invariant s.1) :
    t.2 ∈ H.invariant t.1 := by
  obtain ⟨s, hs, path⟩ := (H.reachable_iff_timedPath t).1 h
  induction path with
  | refl => exact initial_mem s hs
  | tail _ step _ =>
    obtain ⟨_, step⟩ := step
    cases step with
    | time ht => exact ht.endpoint_mem.2
    | jump hj =>
      cases hj with
      | step _ _ _ _ hm => exact hm

end ClosedInvariantAutomaton

end ControlTheory.Hybrid
