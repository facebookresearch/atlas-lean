/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.CDCL.Basic

@[expose] public section

/-!
# Tests for the CDCL transition system

Reachability boundary checks, a decide step, learning with explicit resolution certificates,
unsatisfiability of `x₀ ∧ ¬x₀` reached through the step relation, and a run with a decision,
conflict analysis, and a backjump on the four clauses over two variables.
Final sections cover trail consistency and an infinite run that keeps learning, a
decision-free backjumping run, and the invariant observation with its raw-state
boundary.
No termination claim for `Step` is made.
-/

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.SAT.CDCL

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.CDCL

/-- Boundary check: reachability is reflexive at the initial state of the empty formula. -/
example : Relation.ReflTransGen (Step []) State.initial State.initial :=
  Relation.ReflTransGen.refl

/-! ### `x₀ ∧ ¬x₀` -/

/-- The contradictory formula `x₀ ∧ ¬x₀`. -/
abbrev F₀ : CNF := [[(0, true)], [(0, false)]]

/-- A decide step extends the trail. -/
example : Step F₀ State.initial ⟨[.decided (0, true)], [], none⟩ :=
  .decide (by decide) (by decide)

/-- A variable that the trail assigns cannot be decided again. -/
example : ¬Step F₀ ⟨[.decided (0, true)], [], none⟩
    ⟨[.decided (0, false), .decided (0, true)], [], none⟩ := by
  generalize hs : (⟨[.decided (0, true)], [], none⟩ : State) = s
  generalize ht : (⟨[.decided (0, false), .decided (0, true)], [], none⟩ : State) = t
  intro h
  cases h with
  | decide _ hfree =>
    cases hs
    cases ht
    exact hfree (by decide)
  | _ => simp_all

/-- Only variables of the input can be decided. -/
example : ¬Step F₀ State.initial ⟨[.decided (1, true)], [], none⟩ := by
  generalize hs : State.initial = s
  generalize ht : (⟨[.decided (1, true)], [], none⟩ : State) = t
  intro h
  cases h with
  | decide hvar _ =>
    cases ht
    exact absurd hvar (by decide)
  | _ => simp_all [State.initial]

/-- Propagate `x₀` from the unit clause `x₀`. -/
theorem step_propagate :
    Step F₀ State.initial ⟨[.propagated (0, true) [(0, true)]], [], none⟩ :=
  .propagate (by decide) (by decide) (by decide) (by decide)

/-- The clause `¬x₀` is false on the trail and becomes the conflict clause. -/
theorem step_conflict :
    Step F₀ ⟨[.propagated (0, true) [(0, true)]], [], none⟩
      ⟨[.propagated (0, true) [(0, true)]], [], some [(0, false)]⟩ :=
  .conflict (by decide) (by decide)

/-- Resolving the conflict clause `¬x₀` with the reason `x₀` gives the empty clause. -/
theorem step_resolve :
    Step F₀ ⟨[.propagated (0, true) [(0, true)]], [], some [(0, false)]⟩ ⟨[], [], some []⟩ :=
  .resolve (by decide)

/-- `x₀ ∧ ¬x₀` reaches a conflict without decisions on the trail. -/
theorem reach_conflict :
    Relation.ReflTransGen (Step F₀) State.initial
      ⟨[.propagated (0, true) [(0, true)]], [], some [(0, false)]⟩ :=
  (Relation.ReflTransGen.single step_propagate).tail step_conflict

/-- The conflict without decisions refutes `x₀ ∧ ¬x₀`. -/
example : ¬CNFSat F₀ := not_cnfSat_of_reachable_conflict reach_conflict rfl (by simp)

/-- Conflict analysis then derives the empty clause, which also refutes `x₀ ∧ ¬x₀`. -/
example : ¬CNFSat F₀ := not_cnfSat_of_reachable_conflict_nil (reach_conflict.tail step_resolve) rfl

/-! ### Learning with explicit certificates -/

/-- Learn `x₀`, certified by the axiom rule; decide `¬x₀`; restart. The trail is cleared and
the learned clause is kept. -/
theorem reach_restart :
    Relation.ReflTransGen (Step F₀) State.initial ⟨[], [[(0, true)]], none⟩ :=
  ((Relation.ReflTransGen.single (Step.learn (.ax (by decide)))).tail
    (Step.decide (trail := []) (literal := (0, false)) (by decide) (by decide))).tail
    Step.restart

/-- The invariant recovers that the learned clause `x₀` is derivable from `x₀ ∧ ¬x₀`. -/
example : CNF.ResolutionDerivable F₀ [(0, true)] :=
  resolutionDerivable_of_reachable reach_restart (by decide)

/-- After the restart, learn the empty clause, certified by resolving the learned clause `x₀`
with the input clause `¬x₀`. -/
theorem reach_learn_nil :
    Relation.ReflTransGen (Step F₀) State.initial ⟨[], [[], [(0, true)]], none⟩ :=
  reach_restart.tail (Step.learn
    (.resolve (C := [(0, true)]) (D := [(0, false)]) 0 (.ax (by decide)) (.ax (by decide))
      (by decide) (by decide)))

/-- Learning the empty clause refutes `x₀ ∧ ¬x₀`. -/
example : ¬CNFSat F₀ := not_cnfSat_of_reachable_nil_mem reach_learn_nil (by decide)

/-- The learned empty clause is false on every trail, so it is also a conflict. -/
example : ¬CNFSat F₀ :=
  not_cnfSat_of_reachable_conflict_nil (reach_learn_nil.tail (.conflict (by decide) (by decide)))
    rfl

/-! ### One learn step with an explicit certificate -/

/-- The formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₂)`. -/
abbrev F₁ : CNF := [[(0, true), (1, true)], [(0, false), (2, true)]]

/-- Learn the resolvent `x₁ ∨ x₂`; the certificate resolves the two input clauses on `x₀`. -/
theorem step_learn : Step F₁ State.initial ⟨[], [[(1, true), (2, true)]], none⟩ :=
  .learn (.resolve (C := [(0, true), (1, true)]) (D := [(0, false), (2, true)]) 0
    (.ax (by decide)) (.ax (by decide)) (by decide) (by decide))

/-- Through the invariant, every model of `F₁` satisfies the learned clause `x₁ ∨ x₂`. -/
example (σ : Nat → Bool) (hσ : F₁.Satisfies σ) : σ 1 = true ∨ σ 2 = true := by
  have h := resolutionDerivable_of_reachable (Relation.ReflTransGen.single step_learn)
    (C := [(1, true), (2, true)]) (by decide)
  simpa using h.satisfies hσ

/-! ### Decision, conflict analysis, and backjump -/

/-- The four clauses over two variables: `x₀ ∨ x₁`, `¬x₀ ∨ x₁`, `x₀ ∨ ¬x₁`, `¬x₀ ∨ ¬x₁`. -/
abbrev F₂ : CNF :=
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
    [(0, false), (1, false)]]

/-- Decide `x₀`, propagate `x₁` from `¬x₀ ∨ x₁`, hit the conflict `¬x₀ ∨ ¬x₁`, and resolve it
with the reason of `x₁` into `¬x₀ ∨ ¬x₀`. -/
theorem reach_analyzed :
    Relation.ReflTransGen (Step F₂) State.initial
      ⟨[.decided (0, true)], [], some [(0, false), (0, false)]⟩ :=
  (((Relation.ReflTransGen.single (Step.decide (trail := []) (literal := (0, true))
      (by decide) (by decide))).tail
    (Step.propagate (clause := [(0, false), (1, true)]) (literal := (1, true)) (by decide)
      (by decide) (by decide) (by decide))).tail
    (Step.conflict (clause := [(0, false), (1, false)]) (by decide) (by decide))).tail
    (Step.resolve (by decide))

/-- Backjump over the decision: learn `¬x₀ ∨ ¬x₀` and propagate `¬x₀` with it as reason. -/
theorem reach_backjump :
    Relation.ReflTransGen (Step F₂) State.initial
      ⟨[.propagated (0, false) [(0, false), (0, false)]], [[(0, false), (0, false)]], none⟩ :=
  reach_analyzed.tail
    (Step.backjump (dropped := [.decided (0, true)]) (kept := []) (by decide) (by decide)
      (by decide))

/-- Propagate `x₁` from `x₀ ∨ x₁` and hit the conflict `x₀ ∨ ¬x₁` with no decision left. -/
theorem reach_final_conflict :
    Relation.ReflTransGen (Step F₂) State.initial
      ⟨[.propagated (1, true) [(0, true), (1, true)],
          .propagated (0, false) [(0, false), (0, false)]],
        [[(0, false), (0, false)]], some [(0, true), (1, false)]⟩ :=
  (reach_backjump.tail
    (Step.propagate (clause := [(0, true), (1, true)]) (by decide) (by decide) (by decide)
      (by decide))).tail
    (Step.conflict (clause := [(0, true), (1, false)]) (by decide) (by decide))

/-- The decision-free conflict refutes the four clauses. -/
example : ¬CNFSat F₂ := not_cnfSat_of_reachable_conflict reach_final_conflict rfl (by simp)

/-- The clause learned at the backjump is derivable from the input. -/
example : CNF.ResolutionDerivable F₂ [(0, false), (0, false)] :=
  resolutionDerivable_of_reachable reach_backjump (by decide)

/-! ### Trail consistency and repeated learning

No termination claim for `Step` is made here: `learnRun` below learns forever.
-/

/-- A trail is consistent when no variable occurs with both polarities. -/
def TrailConsistent (trail : List TrailEntry) : Prop :=
  ∀ x : Nat, ¬ ((x, true) ∈ trail.map TrailEntry.lit ∧ (x, false) ∈ trail.map TrailEntry.lit)

/-- A literal of the mapped trail assigns its variable on the trail. -/
theorem assigns_of_mem_lit {trail : List TrailEntry} {m : Nat × Bool}
    (h : m ∈ trail.map TrailEntry.lit) : Assigns trail m.1 := by
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem hentry

/-- Consistency is inherited by the tail of a trail. -/
theorem TrailConsistent.of_cons {entry : TrailEntry} {trail : List TrailEntry}
    (h : TrailConsistent (entry :: trail)) : TrailConsistent trail := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  exact h x ⟨List.mem_cons_of_mem _ hx1, List.mem_cons_of_mem _ hx2⟩

/-- Consistency is inherited by a kept suffix of a trail. -/
theorem TrailConsistent.of_append {dropped kept : List TrailEntry}
    (h : TrailConsistent (dropped ++ kept)) : TrailConsistent kept := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  apply h x
  rw [List.map_append]
  exact ⟨List.mem_append_right _ hx1, List.mem_append_right _ hx2⟩

/-- Pushing an entry for an unassigned variable preserves consistency. -/
theorem TrailConsistent.cons {entry : TrailEntry} {trail : List TrailEntry}
    (hfree : ¬Assigns trail entry.lit.1) (hs : TrailConsistent trail) :
    TrailConsistent (entry :: trail) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  simp only [List.map_cons, List.mem_cons] at hx1 hx2
  rcases hx1 with heq1 | hx1 <;> rcases hx2 with heq2 | hx2
  · exact (by simp : (x, true) ≠ (x, false)) (heq1.trans heq2.symm)
  · have hmem := assigns_of_mem_lit hx2
    have hx : x = entry.lit.1 := congrArg Prod.fst heq1
    subst hx
    exact hfree hmem
  · have hmem := assigns_of_mem_lit hx1
    have hx : x = entry.lit.1 := congrArg Prod.fst heq2
    subst hx
    exact hfree hmem
  · exact hs x ⟨hx1, hx2⟩

/-- The empty trail is consistent. -/
theorem trailConsistent_nil : TrailConsistent [] := by
  intro x hx
  exact absurd hx.1 (by simp)

/-- Every CDCL step preserves trail consistency, from any consistent source. -/
theorem TrailConsistent.step {F : CNF} {s t : State} (hs : TrailConsistent s.trail)
    (h : Step F s t) : TrailConsistent t.trail := by
  cases h with
  | decide _ hfree => exact TrailConsistent.cons hfree hs
  | propagate _ _ _ hfree => exact TrailConsistent.cons hfree hs
  | conflict _ _ => exact hs
  | resolve _ => exact hs.of_cons
  | skip _ => exact hs.of_cons
  | backjump _ _ hfree => exact TrailConsistent.cons hfree hs.of_append
  | learn _ => exact hs
  | restart => exact trailConsistent_nil

/-- The initial state has a consistent trail. -/
theorem trailConsistent_initial : TrailConsistent (State.initial).trail :=
  trailConsistent_nil

/-- Every reachable state has a consistent trail. -/
theorem trailConsistent_of_reachable {F : CNF} {s : State}
    (h : Relation.ReflTransGen (Step F) State.initial s) : TrailConsistent s.trail := by
  induction h with
  | refl => exact trailConsistent_initial
  | tail _ hstep ih => exact ih.step hstep

/-- Any input clause can be learned in one step, keeping the conflict. -/
theorem step_learn_input {F : CNF} {s : State} {C : CNFClause} (hC : C ∈ F) :
    Step F s ⟨s.trail, C :: s.learned, s.conflict⟩ :=
  Step.learn (.ax (List.mem_append_left s.learned hC))

/-- The single-clause formula `x₀`. -/
abbrev FA : CNF := [[(0, true)]]

/-- The run that learns `x₀` again at every step. -/
def learnRun : Nat → State := fun n => ⟨[], List.replicate n [(0, true)], none⟩

/-- Each step of `learnRun` learns `x₀` from the input clause. -/
theorem learnRun_step (n : Nat) : Step FA (learnRun n) (learnRun (n + 1)) :=
  Step.learn (.ax (List.mem_append_left _ (by decide)))

/-- The infinite run that keeps learning `x₀`, witnessed by `learnRun`. -/
theorem exists_infinite_run_learn :
    ∃ s : Nat → State, s 0 = State.initial ∧ ∀ n, Step FA (s n) (s (n + 1)) :=
  ⟨learnRun, rfl, learnRun_step⟩

#print axioms assigns_of_mem_lit
#print axioms TrailConsistent.of_cons
#print axioms TrailConsistent.of_append
#print axioms TrailConsistent.cons
#print axioms trailConsistent_nil
#print axioms TrailConsistent.step
#print axioms trailConsistent_initial
#print axioms trailConsistent_of_reachable
#print axioms step_learn_input
#print axioms learnRun_step
#print axioms exists_infinite_run_learn

/-! ### Backjumping forever without decisions

On `F₀ = x₀ ∧ ¬x₀`, propagation and conflict alternate with backjumps that re-propagate the
opposite literal: `backjumpRun` never decides, never learns standalone, and never restarts.
After the initial propagation, the `(trail, conflict)` projection repeats every four steps,
starting at index 1; the full state does not, because each cycle learns two more clauses.
-/

/-- The literal `x₀`. -/
abbrev p : Nat × Bool := (0, true)

/-- The literal `¬x₀`. -/
abbrev q : Nat × Bool := (0, false)

/-- The unit clause `x₀`. -/
abbrev P : CNFClause := [(0, true)]

/-- The unit clause `¬x₀`. -/
abbrev Q : CNFClause := [(0, false)]

/-- The trail entry propagating `x₀` with reason `x₀`. -/
abbrev eP : TrailEntry := .propagated p P

/-- The trail entry propagating `¬x₀` with reason `¬x₀`. -/
abbrev eQ : TrailEntry := .propagated q Q

/-- The learned lists: `L 0` is empty and each cycle prefixes `[P, Q]` to the learned list. -/
def L : Nat → CNF
  | 0 => []
  | k + 1 => P :: Q :: L k

/-- The run that backjumps forever on `F₀`: `n / 4` counts cycles, `n % 4` the phase. -/
def backjumpRun : Nat → State
  | 0 => State.initial
  | n + 1 =>
    if (n + 1) % 4 = 1 then ⟨[eP], L ((n + 1) / 4), none⟩
    else if (n + 1) % 4 = 2 then ⟨[eP], L ((n + 1) / 4), some Q⟩
    else if (n + 1) % 4 = 3 then ⟨[eQ], Q :: L ((n + 1) / 4), none⟩
    else ⟨[eQ], Q :: L ((n + 1) / 4 - 1), some P⟩

/-- The run starts at the initial state. -/
@[simp]
theorem backjumpRun_zero : backjumpRun 0 = State.initial := rfl

/-- Phase 1: `x₀` propagated, no conflict. -/
@[simp]
theorem backjumpRun_4k1 (k : Nat) : backjumpRun (4 * k + 1) = ⟨[eP], L k, none⟩ := by
  have hmod : (4 * k + 1) % 4 = 1 := by omega
  have hdiv : (4 * k + 1) / 4 = k := by omega
  simp [backjumpRun, hmod, hdiv]

/-- Phase 2: `x₀` propagated, conflict `¬x₀`. -/
@[simp]
theorem backjumpRun_4k2 (k : Nat) : backjumpRun (4 * k + 2) = ⟨[eP], L k, some Q⟩ := by
  have hmod : (4 * k + 2) % 4 = 2 := by omega
  have hdiv : (4 * k + 2) / 4 = k := by omega
  simp [backjumpRun, hmod, hdiv]

/-- Phase 3: `¬x₀` propagated, no conflict. -/
@[simp]
theorem backjumpRun_4k3 (k : Nat) : backjumpRun (4 * k + 3) = ⟨[eQ], Q :: L k, none⟩ := by
  have hmod : (4 * k + 3) % 4 = 3 := by omega
  have hdiv : (4 * k + 3) / 4 = k := by omega
  simp [backjumpRun, hmod, hdiv]

/-- Phase 4: `¬x₀` propagated, conflict `x₀`. -/
@[simp]
theorem backjumpRun_4k4 (k : Nat) : backjumpRun (4 * k + 4) = ⟨[eQ], Q :: L k, some P⟩ := by
  have hmod : (4 * k + 4) % 4 = 0 := by omega
  have hdiv : (4 * k + 4) / 4 = k + 1 := by omega
  simp [backjumpRun, hmod, hdiv]

/-- The first state propagates `x₀` with no learned clauses. -/
theorem backjumpRun_one : backjumpRun 1 = ⟨[eP], [], none⟩ := by
  have h1 := backjumpRun_4k1 0
  simpa [L] using h1

/-- Conflict `¬x₀` on the trail propagating `x₀`, for any learned list. -/
theorem step_conflict_Q {learned : CNF} :
    Step F₀ ⟨[eP], learned, none⟩ ⟨[eP], learned, some Q⟩ :=
  .conflict (List.mem_append_left _ (by decide)) (by decide)

/-- Backjump on `¬x₀`: drop the `x₀` propagation and learn `¬x₀`. -/
theorem step_backjump_Q {learned : CNF} :
    Step F₀ ⟨[eP], learned, some Q⟩ ⟨[eQ], Q :: learned, none⟩ :=
  Step.backjump (dropped := [eP]) (kept := []) (literal := q) (by decide) (by decide)
    (by decide)

/-- Conflict `x₀` on the trail propagating `¬x₀`, for any learned list. -/
theorem step_conflict_P {learned : CNF} :
    Step F₀ ⟨[eQ], learned, none⟩ ⟨[eQ], learned, some P⟩ :=
  .conflict (List.mem_append_left _ (by decide)) (by decide)

/-- Backjump on `x₀`: drop the `¬x₀` propagation and learn `x₀`. -/
theorem step_backjump_P {learned : CNF} :
    Step F₀ ⟨[eQ], learned, some P⟩ ⟨[eP], P :: learned, none⟩ :=
  Step.backjump (dropped := [eQ]) (kept := []) (literal := p) (by decide) (by decide)
    (by decide)

/-- The first edge propagates `x₀`. -/
theorem backjumpRun_step_zero : Step F₀ (backjumpRun 0) (backjumpRun 1) := by
  rw [backjumpRun_zero, backjumpRun_one]
  exact step_propagate

/-- Edge `4k+1 → 4k+2`: conflict `¬x₀`. -/
theorem backjumpRun_step_4k1 (k : Nat) :
    Step F₀ (backjumpRun (4 * k + 1)) (backjumpRun (4 * k + 1 + 1)) := by
  have h : 4 * k + 1 + 1 = 4 * k + 2 := by omega
  rw [h, backjumpRun_4k1, backjumpRun_4k2]
  exact step_conflict_Q

/-- Edge `4k+2 → 4k+3`: backjump on `¬x₀`. -/
theorem backjumpRun_step_4k2 (k : Nat) :
    Step F₀ (backjumpRun (4 * k + 2)) (backjumpRun (4 * k + 2 + 1)) := by
  have h : 4 * k + 2 + 1 = 4 * k + 3 := by omega
  rw [h, backjumpRun_4k2, backjumpRun_4k3]
  exact step_backjump_Q

/-- Edge `4k+3 → 4k+4`: conflict `x₀`. -/
theorem backjumpRun_step_4k3 (k : Nat) :
    Step F₀ (backjumpRun (4 * k + 3)) (backjumpRun (4 * k + 3 + 1)) := by
  have h : 4 * k + 3 + 1 = 4 * k + 4 := by omega
  rw [h, backjumpRun_4k3, backjumpRun_4k4]
  exact step_conflict_P

/-- Edge `4k+4 → 4(k+1)+1`: backjump on `x₀`, growing the learned list. -/
theorem backjumpRun_step_4k4 (k : Nat) :
    Step F₀ (backjumpRun (4 * k + 4)) (backjumpRun (4 * k + 4 + 1)) := by
  have h : 4 * k + 4 + 1 = 4 * (k + 1) + 1 := by omega
  rw [h, backjumpRun_4k4, backjumpRun_4k1]
  simp only [L]
  exact step_backjump_P

/-- Every index is `0` or `4k+r` for `r ∈ {1, 2, 3, 4}`. -/
theorem backjumpRun_cases (n : Nat) :
    n = 0 ∨ (∃ k, n = 4 * k + 1) ∨ (∃ k, n = 4 * k + 2) ∨ (∃ k, n = 4 * k + 3) ∨
      (∃ k, n = 4 * k + 4) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    have h : (n + 1) % 4 = 0 ∨ (n + 1) % 4 = 1 ∨ (n + 1) % 4 = 2 ∨ (n + 1) % 4 = 3 := by
      omega
    rcases h with h | h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 4 * k := ⟨(n + 1) / 4, by omega⟩
      cases k with
      | zero => exact absurd hk (by omega)
      | succ j => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega⟩)))
    · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 4 * k + 1 := ⟨(n + 1) / 4, by omega⟩
      exact Or.inr (Or.inl ⟨k, hk⟩)
    · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 4 * k + 2 := ⟨(n + 1) / 4, by omega⟩
      exact Or.inr (Or.inr (Or.inl ⟨k, hk⟩))
    · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 4 * k + 3 := ⟨(n + 1) / 4, by omega⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk⟩)))

/-- Every adjacent pair of `backjumpRun` is a CDCL step. -/
theorem backjumpRun_step (n : Nat) : Step F₀ (backjumpRun n) (backjumpRun (n + 1)) := by
  rcases backjumpRun_cases n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · change Step F₀ (backjumpRun 0) (backjumpRun 1)
    exact backjumpRun_step_zero
  · exact backjumpRun_step_4k1 k
  · exact backjumpRun_step_4k2 k
  · exact backjumpRun_step_4k3 k
  · exact backjumpRun_step_4k4 k

/-- The run never decides. -/
theorem backjumpRun_no_decided (n : Nat) (l : Nat × Bool) :
    TrailEntry.decided l ∉ (backjumpRun n).trail := by
  rcases backjumpRun_cases n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [backjumpRun_zero, State.initial]
  · simp [backjumpRun_4k1, eP]
  · simp [backjumpRun_4k2, eP]
  · simp [backjumpRun_4k3, eQ]
  · simp [backjumpRun_4k4, eQ]

/-- No edge of the run is a standalone learn. -/
theorem backjumpRun_not_learn_target (n : Nat) (C : CNFClause) :
    backjumpRun (n + 1) ≠
      ⟨(backjumpRun n).trail, C :: (backjumpRun n).learned, (backjumpRun n).conflict⟩ := by
  rcases backjumpRun_cases n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · change backjumpRun 1 ≠ ⟨(backjumpRun 0).trail, C :: (backjumpRun 0).learned,
        (backjumpRun 0).conflict⟩
    intro h
    rw [backjumpRun_one, backjumpRun_zero] at h
    simp [State.initial, State.mk.injEq] at h
  · have h2 : 4 * k + 1 + 1 = 4 * k + 2 := by omega
    intro h
    rw [h2, backjumpRun_4k2, backjumpRun_4k1] at h
    simp at h
  · have h3 : 4 * k + 2 + 1 = 4 * k + 3 := by omega
    intro h
    rw [h3, backjumpRun_4k3, backjumpRun_4k2] at h
    simp at h
  · have h4 : 4 * k + 3 + 1 = 4 * k + 4 := by omega
    intro h
    rw [h4, backjumpRun_4k4, backjumpRun_4k3] at h
    simp at h
  · have h5 : 4 * k + 4 + 1 = 4 * (k + 1) + 1 := by omega
    intro h
    rw [h5, backjumpRun_4k1, backjumpRun_4k4] at h
    simp at h

/-- Every positive index has a nonempty trail, so no edge is a restart. -/
theorem backjumpRun_succ_trail_ne_nil (n : Nat) : (backjumpRun (n + 1)).trail ≠ [] := by
  rcases backjumpRun_cases (n + 1) with h0 | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact absurd h0 (by omega)
  · rw [hk]
    simp [backjumpRun_4k1]
  · rw [hk]
    simp [backjumpRun_4k2]
  · rw [hk]
    simp [backjumpRun_4k3]
  · rw [hk]
    simp [backjumpRun_4k4]

/-- The infinite backjumping run on `F₀` that never decides, never steps to the learn-target
form `⟨trail, C :: learned, conflict⟩`, and keeps successor trails nonempty, witnessed by
`backjumpRun`. -/
theorem exists_infinite_run_backjump :
    ∃ s : Nat → State, s 0 = State.initial ∧ (∀ n, Step F₀ (s n) (s (n + 1))) ∧
      (∀ n, ∀ l, TrailEntry.decided l ∉ (s n).trail) ∧
      (∀ n, ∀ C, s (n + 1) ≠ ⟨(s n).trail, C :: (s n).learned, (s n).conflict⟩) ∧
      (∀ n, (s (n + 1)).trail ≠ []) :=
  ⟨backjumpRun, backjumpRun_zero, backjumpRun_step, backjumpRun_no_decided,
    backjumpRun_not_learn_target, backjumpRun_succ_trail_ne_nil⟩

#print axioms backjumpRun_zero
#print axioms backjumpRun_4k1
#print axioms backjumpRun_4k2
#print axioms backjumpRun_4k3
#print axioms backjumpRun_4k4
#print axioms backjumpRun_one
#print axioms step_conflict_Q
#print axioms step_backjump_Q
#print axioms step_conflict_P
#print axioms step_backjump_P
#print axioms backjumpRun_step_zero
#print axioms backjumpRun_step_4k1
#print axioms backjumpRun_step_4k2
#print axioms backjumpRun_step_4k3
#print axioms backjumpRun_step_4k4
#print axioms backjumpRun_cases
#print axioms backjumpRun_step
#print axioms backjumpRun_no_decided
#print axioms backjumpRun_not_learn_target
#print axioms backjumpRun_succ_trail_ne_nil
#print axioms exists_infinite_run_backjump

/-! ### Invariant observation and raw-terminal boundary

Every invariant state steps: learn an input clause when the input is nonempty,
otherwise restart from the conflict-free empty-input state. The raw state
`⟨[], [], some []⟩` is neither invariant nor stepping at the empty input, but it
steps at `F = [[]]` by learning the input clause.
-/

/-- Nothing is derivable from the empty input. -/
theorem not_resolutionDerivable_empty {C : CNFClause}
    (h : CNF.ResolutionDerivable ([] : CNF) C) : False := by
  induction h <;> simp_all

/-- Every invariant state has an outgoing step. -/
theorem exists_step_of_invariant {F : CNF} {s : State} (hs : Invariant F s) :
    ∃ t, Step F s t := by
  revert hs
  cases F with
  | nil =>
    intro hs
    have hnone : s.conflict = none := by
      cases hc : s.conflict with
      | none => rfl
      | some C => exact absurd (hs.conflict (C := C) hc).1 not_resolutionDerivable_empty
    clear hs
    revert hnone
    obtain ⟨trail, learned, conflict⟩ := s
    intro hnone
    change conflict = none at hnone
    subst hnone
    exact ⟨⟨[], learned, none⟩, Step.restart⟩
  | cons C F' =>
    intro _
    exact ⟨⟨s.trail, C :: s.learned, s.conflict⟩, step_learn_input (by simp)⟩

/-- Every reachable state has an outgoing step. -/
theorem exists_step_of_reachable {F : CNF} {s : State}
    (h : Relation.ReflTransGen (Step F) State.initial s) : ∃ t, Step F s t :=
  exists_step_of_invariant (invariant_of_reachable h)

/-- The raw state `⟨[], [], some []⟩` is not invariant at the empty input. -/
theorem not_invariant_z : ¬ Invariant ([] : CNF) ⟨[], [], some []⟩ := by
  intro hs
  exact not_resolutionDerivable_empty (hs.conflict (C := []) rfl).1

/-- No step leaves the raw state `⟨[], [], some []⟩` at the empty input. -/
theorem no_step_z (t : State) : ¬ Step ([] : CNF) ⟨[], [], some []⟩ t := by
  generalize hs : (⟨[], [], some []⟩ : State) = s
  intro h
  cases h with
  | learn hcert =>
    cases hs
    exact not_resolutionDerivable_empty hcert
  | _ => simp_all

/-- The raw state is invariant at `F = [[]]`: the contrast with `not_invariant_z`. -/
theorem invariant_z_empty_clause_input : Invariant ([[]] : CNF) ⟨[], [], some []⟩ where
  learned := by simp
  conflict := by
    rintro C ⟨⟩
    refine ⟨.ax (by decide), by simp⟩
  reasons := .nil

/-- At `F = [[]]`, the same raw state steps by learning the input clause. -/
example : ∃ t, Step ([[]] : CNF) ⟨[], [], some []⟩ t :=
  ⟨⟨[], [[]], some []⟩, step_learn_input (by decide)⟩

#print axioms not_resolutionDerivable_empty
#print axioms exists_step_of_invariant
#print axioms exists_step_of_reachable
#print axioms not_invariant_z
#print axioms no_step_z
#print axioms invariant_z_empty_clause_input

end CSLibExtTest.Algorithms.SAT.CDCL
