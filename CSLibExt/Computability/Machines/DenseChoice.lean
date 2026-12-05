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

/-- An atomic guard on one old counter value: `true`, or `x = i`, `x < i` or `x > i` for a
natural number `i`. Its admissible thresholds depend on the machine. -/
inductive Guard where
  | always
  | eq (threshold : ℕ)
  | lt (threshold : ℕ)
  | gt (threshold : ℕ)
  deriving DecidableEq

/-- A guard holds at the old value `x` when `x` passes its comparison with the threshold `i`,
taken in `ℝ`; `true` always holds. The proposed successor is not inspected. -/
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

/-- Basic guards embed into the zero-testable alphabet. The converse fails for `lt 0`. -/
theorem Guard.Basic.testable_zero {g : Guard} (h : g.Basic) : g.Testable 0 := by
  cases g <;> simp_all [Guard.Basic, Guard.Testable]

/-- A coordinate's multiplier is either one or the current transition's dense choice. -/
inductive Action where
  | unit
  | dense
  deriving DecidableEq

/-- The multiplier of an action: `1` for the unit action and the shared choice `δ` for the
dense action. -/
def Action.scale : Action → ℝ → ℝ
  | .unit, _ => 1
  | .dense, δ => δ

/-- The instruction data for one coordinate: a guard, an integer factor and an action. A zero
factor does not erase the action tag. -/
structure Update where
  guard : Guard
  factor : ℤ
  action : Action
  deriving DecidableEq

/-- An observable label has one update per counter, with no chosen real in the label. -/
abbrev Label (n : ℕ) := Fin n → Update

/-- A configuration carries finite control and a nonnegative real valuation. -/
abbrev Config (q n : ℕ) := Fin q × (Fin n → ℝ≥0)

/-- A finite instruction table on a nonempty counter vector, with an initial and a final control
state. `allowed` restricts the guard alphabet; by default it gives a basic DCM. Use
`Guard.Testable k` for a k-DCM. -/
structure Machine (q n : ℕ) (allowed : Guard → Prop := Guard.Basic) where
  positive : 0 < n
  initial : Fin q
  final : Fin q
  table : Finset (Fin q × Label n × Fin q)
  guards : ∀ row ∈ table, ∀ i, allowed (row.2.1 i).guard

/-- Read a basic DCM as a zero-testable machine without changing its instruction table. -/
def Machine.toZeroTestable {q n : ℕ} (M : Machine q n) : Machine q n (Guard.Testable 0) :=
  { M with guards := fun row hr i => (M.guards row hr i).testable_zero }

/-- The zero-testable embedding keeps the instruction table, so it preserves every counter class,
including those of unused or disabled entries. -/
@[simp]
theorem Machine.table_toZeroTestable {q n : ℕ} (M : Machine q n) :
    M.toZeroTestable.table = M.table :=
  rfl

section Classes

variable {q n : ℕ} {G : Guard → Prop}

/-- Counter `i` is purely dense-choice: every row of the table gives it the dense action. -/
def Machine.PurelyDenseCounter (M : Machine q n G) (i : Fin n) : Prop :=
  ∀ row ∈ M.table, (row.2.1 i).action = .dense

/-- Counter `i` is discrete: every row of the table gives it the unit action. -/
def Machine.DiscreteCounter (M : Machine q n G) (i : Fin n) : Prop :=
  ∀ row ∈ M.table, (row.2.1 i).action = .unit

/-- Counter `i` is `k`-testable: every row of the table guards it with a `k`-testable guard. -/
def Machine.TestableCounter (M : Machine q n G) (k : ℕ) (i : Fin n) : Prop :=
  ∀ row ∈ M.table, (row.2.1 i).guard.Testable k

/-- A machine is purely dense-choice when every counter is purely dense-choice. -/
def Machine.PurelyDense (M : Machine q n G) : Prop :=
  ∀ i, M.PurelyDenseCounter i

/-- A machine is discrete when every counter is discrete. -/
def Machine.Discrete (M : Machine q n G) : Prop :=
  ∀ i, M.DiscreteCounter i

end Classes

/-- A label takes valuation `x` to `y` when there is one `δ` with `0 < δ < 1` such that, for
every counter `i`, the guard holds at the old value `x i` and `y i` equals `x i` plus the integer
factor times the action's scale at `δ`. The equality takes place in `ℝ`; a negative right-hand
side can equal no counter value. -/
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

/-- A labelled transition system on configurations with a start configuration and a final
control state. Counter bounds and accepting visits are properties of executions, not further
inputs. -/
structure Semantics (q n : ℕ) extends LTS (Config q n) (Label n) where
  start : Config q n
  final : Fin q

/-- **Dense-choice counter machine semantics.** Interpret a finite table on nonnegative real
counters from the all-zero initial valuation. The observable transition carries only the
instruction label; its coordinates must fire using one common real choice. The result supplies
finite executions, accepting visits (`Semantics.Visits`) and value bounds
(`Semantics.BoundedBy`). No terminality is imposed on the final state. -/
def Machine.semantics {q n : ℕ} {G : Guard → Prop} (M : Machine q n G) : Semantics q n where
  Tr c a d := (c.1, a, d.1) ∈ M.table ∧ a.Fires c.2 d.2
  start := (M.initial, fun _ => 0)
  final := M.final

/-- The zero-testable embedding preserves every labelled transition and the initial and final
states. -/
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

/-- A control state `s` occurs on an accepting run if and only if, for some valuations `x` and
`y`, the configuration `(s, x)` is reachable from the start configuration and `(final, y)` is
reachable from `(s, x)`. -/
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

/-- Every coordinate of a k-DCM is k-testable, even on transitions that never fire. -/
theorem Machine.testable_of_guard_alphabet {q n k : ℕ} (M : Machine q n (Guard.Testable k))
    (i : Fin n) : M.TestableCounter k i := fun row hr => M.guards row hr i

/-- A bound holds at every occurrence along an arbitrary run, including a nonaccepting run. -/
theorem Semantics.BoundedBy.le_of_mem {q n : ℕ} {S : Semantics q n} {i : Fin n} {b : ℝ≥0}
    (bound : S.BoundedBy i b) {trace last states c} (run : S.Run trace last states)
    (hc : c ∈ states) : c.2 i ≤ b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  exact bound _ ⟨_, (run.take j hj).to_mTr⟩

/-- A purely discrete coordinate retains an integer value along any legal trace from any
integral start. This does not require the other coordinates to be discrete. -/
theorem Machine.integral_of_discrete {q n : ℕ} {G : Guard → Prop} (M : Machine q n G)
    (i : Fin n) (h : M.DiscreteCounter i) :
    M.semantics.toLTS.MTrInv (fun c => ∃ z : ℤ, (c.2 i : ℝ) = z) := by
  apply LTS.mtrInv_of_trInv
  intro c a d hstep ⟨z, hz⟩
  obtain ⟨row, δ, _, _, coord⟩ := hstep
  have eqn := (coord i).2
  have unit : (a i).action = .unit := h (c.1, a, d.1) row
  refine ⟨z + (a i).factor, ?_⟩
  simpa [unit, Action.scale, hz] using eqn

end Cslib.DenseChoice
