/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Semantics.LTS.Execution
public import Mathlib.Basic.NNReal.Defs

open scoped NNReal

/-!
# Dense-choice counter machines

A table entry labels a transition by a vector of guards, integer factors and actions. Its
real parameter is a witness for a *single transition*, not part of the trace. Counter values
are nonnegative, but the update equation is in the signed reals, so underflow has no successor.

Source: F. Bouchy, A. Finkel and P. San Pietro, *Dense-choice Counter Machines revisited*,
[arXiv:0911.3405v1](https://arxiv.org/abs/0911.3405v1), §§2.2, 3.1, Definitions 2.4–2.5, 2.7.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.DenseChoice

/-- An atomic guard on one old counter value. Its admissible thresholds depend on the machine. -/
inductive Guard where
  | always
  | eq (threshold : ℕ)
  | lt (threshold : ℕ)
  | gt (threshold : ℕ)
  deriving DecidableEq

/-- Interpret an atomic guard without inspecting the proposed successor. -/
def Guard.Holds (g : Guard) (x : ℝ≥0) : Prop :=
  match g with
  | .always => True
  | .eq i => (x : ℝ) = i
  | .lt i => (x : ℝ) < i
  | .gt i => (i : ℝ) < x

/-- Basic guards consist of `true`, `x = 0` and `x > 0`. -/
def Guard.Basic : Guard → Prop
  | .always => True
  | .eq i | .gt i => i = 0
  | .lt _ => False

/-- A threshold test permits all three comparisons up to and including `k`. -/
def Guard.Testable (k : ℕ) : Guard → Prop
  | .always => True
  | .eq i | .lt i | .gt i => i ≤ k

/-- Basic guards embed into the zero-testable alphabet. The converse excludes `x < 0`. -/
theorem Guard.Basic.testable_zero {g : Guard} (h : g.Basic) : g.Testable 0 := by
  cases g <;> simp_all [Guard.Basic, Guard.Testable]

/-- A coordinate's multiplier is either one or the current transition's dense choice. -/
inductive Action where
  | unit
  | dense
  deriving DecidableEq

/-- Substitute the shared choice for the dense action. -/
def Action.scale : Action → ℝ → ℝ
  | .unit, _ => 1
  | .dense, δ => δ

/-- The instruction data for one coordinate. A zero factor does not erase the action tag. -/
structure Update where
  guard : Guard
  factor : ℤ
  action : Action
  deriving DecidableEq

/-- An observable label has one update per counter, with no chosen real in the label. -/
abbrev Label (n : ℕ) := Fin n → Update

/-- A configuration carries finite control and a nonnegative real valuation. -/
abbrev Config (q n : ℕ) := Fin q × (Fin n → ℝ≥0)

/-- A finite instruction table on a nonempty counter vector. `allowed` restricts the guard
alphabet; by default it gives a basic DCM. Use `Guard.Testable k` for a k-DCM. -/
structure Machine (q n : ℕ) (allowed : Guard → Prop := Guard.Basic) where
  positive : 0 < n
  initial : Fin q
  final : Fin q
  table : Finset (Fin q × Label n × Fin q)
  guards : ∀ row ∈ table, ∀ i, allowed (row.2.1 i).guard

/-- Read a basic DCM as a zero-testable machine without changing its instruction table. -/
def Machine.toZeroTestable {q n : ℕ} (M : Machine q n) : Machine q n (Guard.Testable 0) :=
  { M with guards := fun row hr i => (M.guards row hr i).testable_zero }

/-- A label takes valuation `x` to `y` for one common choice in the open unit interval.
The equality takes place in `ℝ`; a negative right-hand side can equal no counter value. -/
def Label.Fires {n : ℕ} (a : Label n) (x y : Fin n → ℝ≥0) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i, (a i).guard.Holds (x i) ∧
    (y i : ℝ) = x i + (a i).factor * (a i).action.scale δ

/-- A label has a successor exactly when the old counters pass the guards and *some* common
choice leaves every signed update nonnegative. Other choices may underflow. -/
theorem Label.exists_fires_iff {n : ℕ} (a : Label n) (x : Fin n → ℝ≥0) :
    (∃ y, a.Fires x y) ↔ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i, (a i).guard.Holds (x i) ∧
      0 ≤ (x i : ℝ) + (a i).factor * (a i).action.scale δ := by
  constructor
  · rintro ⟨y, δ, h₀, h₁, h⟩
    exact ⟨δ, h₀, h₁, fun i => ⟨(h i).1, (h i).2 ▸ (y i).property⟩⟩
  · rintro ⟨δ, h₀, h₁, h⟩
    exact ⟨fun i => NNReal.mk _ (h i).2, δ, h₀, h₁, fun i => ⟨(h i).1, rfl⟩⟩

/-- An initialized, final-state-labelled system with the syntactic counter classes of its table.
Counter bounds and accepting visits are properties of executions, not further machine inputs. -/
structure Semantics (q n : ℕ) extends LTS (Config q n) (Label n) where
  start : Config q n
  final : Fin q
  pureDense : Fin n → Prop
  discrete : Fin n → Prop
  testable : ℕ → Fin n → Prop

/-- **Dense-choice counter machine semantics.** Interpret a finite table on nonnegative real
counters from the all-zero initial valuation. The observable transition carries only the
instruction label; its coordinates must fire using one common real choice. The result supplies
finite executions, accepting visits (`Semantics.Visits`), value bounds (`Semantics.BoundedBy`),
and the coordinatewise action and guard classes. No terminality is imposed on the final state. -/
def Machine.semantics {q n : ℕ} {G : Guard → Prop} (M : Machine q n G) : Semantics q n where
  Tr c a d := (c.1, a, d.1) ∈ M.table ∧ a.Fires c.2 d.2
  start := (M.initial, fun _ => 0)
  final := M.final
  pureDense i := ∀ row ∈ M.table, (row.2.1 i).action = .dense
  discrete i := ∀ row ∈ M.table, (row.2.1 i).action = .unit
  testable k i := ∀ row ∈ M.table, (row.2.1 i).guard.Testable k

/-- The zero-testable embedding preserves every labelled transition, the initial and final
states, and all syntactic counter classes, including those of unused or disabled entries. -/
theorem Machine.semantics_toZeroTestable {q n : ℕ} (M : Machine q n) :
    M.toZeroTestable.semantics = M.semantics := rfl

/-- A run starts at the specified configuration and records the entire list of visited states. -/
abbrev Semantics.Run {q n : ℕ} (S : Semantics q n) := S.toLTS.Execution S.start

/-- A control state occurs on some finite run whose *last* control state is final. -/
def Semantics.Visits {q n : ℕ} (S : Semantics q n) (s : Fin q) : Prop :=
  ∃ trace last states, S.Run trace last states ∧ last.1 = S.final ∧
    ∃ c ∈ states, c.1 = s

/-- A counter is bounded by `b` when its value at every reachable configuration is at most `b`.
Every prefix of a run is itself a run, whether or not it can be extended to a final state. -/
def Semantics.BoundedBy {q n : ℕ} (S : Semantics q n) (i : Fin n) (b : ℝ≥0) : Prop :=
  ∀ c, S.toLTS.CanReach S.start c → c.2 i ≤ b

/-- A counter has some finite value bound. -/
def Semantics.Bounded {q n : ℕ} (S : Semantics q n) (i : Fin n) : Prop :=
  ∃ b, S.BoundedBy i b

/-- Split an accepting run at an occurrence of the queried state. Conversely concatenate the
two paths at their common configuration, so that the entire middle valuation agrees. -/
theorem Semantics.visits_iff {q n : ℕ} (S : Semantics q n) (s : Fin q) :
    S.Visits s ↔ ∃ x y, S.toLTS.CanReach S.start (s, x) ∧
      S.toLTS.CanReach (s, x) (S.final, y) := by
  constructor
  · rintro ⟨trace, ⟨_, y⟩, states, run, rfl, ⟨_, x⟩, hm, rfl⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
    obtain ⟨pre, post⟩ := run.split hj
    exact ⟨x, y, ⟨_, he ▸ pre.to_mTr⟩, ⟨_, he ▸ post.to_mTr⟩⟩
  · rintro ⟨x, y, ⟨_, h₁⟩, ⟨_, h₂⟩⟩
    obtain ⟨as, pre⟩ := LTS.Execution.of_mTr h₁
    obtain ⟨bs, post⟩ := LTS.Execution.of_mTr h₂
    refine ⟨_, _, _, pre.comp post, rfl, (s, x), List.mem_append_left _ ?_, rfl⟩
    exact pre.getLast ▸ List.getLast_mem pre.ss_ne_nil

/-- A purely dense-choice machine has the dense tag on every coordinate of every row. -/
def Semantics.PurelyDense {q n : ℕ} (S : Semantics q n) : Prop := ∀ i, S.pureDense i

/-- A discrete machine has the unit tag on every coordinate of every row. -/
def Semantics.Discrete {q n : ℕ} (S : Semantics q n) : Prop := ∀ i, S.discrete i

/-- Every coordinate of a k-DCM is k-testable, even on transitions that never fire. -/
theorem Machine.testable_of_guard_alphabet {q n k : ℕ} (M : Machine q n (Guard.Testable k))
    (i : Fin n) : M.semantics.testable k i := fun row hr => M.guards row hr i

/-- A bound holds at every occurrence along an arbitrary run, including a nonaccepting run. -/
theorem Semantics.BoundedBy.le_of_mem {q n : ℕ} {S : Semantics q n} {i : Fin n} {b : ℝ≥0}
    (bound : S.BoundedBy i b) {trace last states c} (run : S.Run trace last states)
    (hc : c ∈ states) : c.2 i ≤ b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  exact bound _ ⟨_, (run.take j hj).to_mTr⟩

/-- A purely discrete coordinate retains an integer value along any legal trace from any
integral start. This does not require the other coordinates to be discrete. -/
theorem Machine.integral_of_discrete {q n : ℕ} {G : Guard → Prop} (M : Machine q n G)
    (i : Fin n) (h : M.semantics.discrete i) :
    M.semantics.toLTS.MTrInv (fun c => ∃ z : ℤ, (c.2 i : ℝ) = z) := by
  apply LTS.mtrInv_of_trInv
  intro c a d hstep ⟨z, hz⟩
  obtain ⟨row, δ, _, _, coord⟩ := hstep
  have eqn := (coord i).2
  have unit : (a i).action = .unit := h (c.1, a, d.1) row
  refine ⟨z + (a i).factor, ?_⟩
  simpa [unit, Action.scale, hz] using eqn

end Cslib.DenseChoice
