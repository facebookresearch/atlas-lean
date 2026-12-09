/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MoserTardos
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Moser–Tardos resampling in the variable model: run specification

For finite variable and event index types, measurable value spaces and local bad events, and a
probability law for each variable, `VariableModel.run_specification` states that the resampling
table has mutually independent coordinates with their respective laws, that events depend only
on their designated variables, that distinct events are adjacent exactly when these sets
overlap, that the run starts from zero counts with an empty log, that a valid rule chooses
only an event that holds in the current assignment, that each step advances exactly that
event's variables, appends its label, and records it as the execution-log entry at that step,
and that the rule stops exactly when no event holds, stopped prefixes stay unchanged, and
every later execution-log entry is `none`. Private helpers establish the single-step unfolding,
the stopped-prefix fixed point, the log-length bounds, and the execution-log values.

## References

* Robin A. Moser and Gábor Tardos, “A Constructive Proof of the General Lovász Local Lemma,”
  *Journal of the ACM* **57**(2), Article 11 (2010), pp. 11:1–11:15,
  §1, Algorithm 1.1 (p. 11:3), and §2, execution logs and the random source (pp. 11:5, 11:7).
  doi:10.1145/1667053.1667060
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.Algorithms.Lean.MoserTardos

/-- A chosen event holds in the current assignment. -/
private theorem holds_of_choose_some {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (k : V → ℕ) (log : List E) (e : E)
    (h : rule.choose seed T k log = some e) :
    M.Holds (fun v ↦ T (v, k v)) e := by
  have hvalid := rule.valid seed T k log
  rw [h] at hvalid
  exact hvalid

/-- Stopping means no event holds in the current assignment. -/
private theorem forall_not_holds_of_choose_none {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (k : V → ℕ) (log : List E)
    (h : rule.choose seed T k log = none) :
    ∀ e : E, ¬M.Holds (fun v ↦ T (v, k v)) e := by
  have hvalid := rule.valid seed T k log
  rw [h] at hvalid
  exact hvalid

/-- When no event holds, a valid rule stops. -/
private theorem choose_none_of_forall_not_holds {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (k : V → ℕ) (log : List E)
    (h : ∀ e : E, ¬M.Holds (fun v ↦ T (v, k v)) e) :
    rule.choose seed T k log = none := by
  cases hchoose : rule.choose seed T k log with
  | some e => exact (h e (holds_of_choose_some M rule seed T k log e hchoose)).elim
  | none => rfl

/-- One resampling step, with the current prefix substituted. -/
private theorem run_unfold {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (n : ℕ) :
    M.run rule seed T (n + 1) =
      match rule.choose seed T (M.run rule seed T n).count
        (M.run rule seed T n).log with
      | none => M.run rule seed T n
      | some e' => (⟨fun v ↦ if v ∈ M.vbl e' then
          (M.run rule seed T n).count v + 1 else (M.run rule seed T n).count v,
          (M.run rule seed T n).log ++ [e']⟩ : RunPrefix V E) := rfl

/-- A step for a chosen event advances exactly its variables and logs it. -/
private theorem run_step_some {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (n : ℕ) (e : E)
    (h : rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log = some e) :
    M.run rule seed T (n + 1) = ⟨fun v ↦
      if v ∈ M.vbl e then (M.run rule seed T n).count v + 1
      else (M.run rule seed T n).count v,
      (M.run rule seed T n).log ++ [e]⟩ := by
  rw [run_unfold, h]

/-- A step with no event holding leaves the prefix unchanged. -/
private theorem run_step_none {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (n : ℕ)
    (h : rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log = none) :
    M.run rule seed T (n + 1) = M.run rule seed T n := by
  rw [run_unfold, h]

/-- Once stopped, every later prefix equals the stopped one. -/
private theorem run_eq_of_choose_none {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (n k : ℕ)
    (h : rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log = none) :
    M.run rule seed T (n + k) = M.run rule seed T n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hchoose : rule.choose seed T (M.run rule seed T (n + k)).count
        (M.run rule seed T (n + k)).log = none := by
      rw [ih]
      exact h
    have hstep : M.run rule seed T ((n + k) + 1) = M.run rule seed T (n + k) :=
      run_step_none M rule seed T (n + k) hchoose
    have heq : n + (k + 1) = (n + k) + 1 := (Nat.add_assoc n k 1).symm
    rw [heq, hstep, ih]

/-- The log grows by at most one entry per step. -/
private theorem log_length_le {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (n : ℕ) :
    (M.run rule seed T n).log.length ≤ n := by
  induction n with
  | zero =>
    have h0 : (M.run rule seed T 0).log = [] := rfl
    rw [h0]
    simp
  | succ n ih =>
    cases hchoose : rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log with
    | some e =>
      have hstep := run_step_some M rule seed T n e hchoose
      have hlen : (M.run rule seed T (n + 1)).log.length =
          (M.run rule seed T n).log.length + 1 := by
        simp [hstep]
      rw [hlen]
      exact Nat.add_le_add_right ih 1
    | none =>
      have hstep := run_step_none M rule seed T n hchoose
      have hlen : (M.run rule seed T (n + 1)).log.length =
          (M.run rule seed T n).log.length := by
        simp [hstep]
      rw [hlen]
      exact Nat.le_succ_of_le ih

/-- While the rule keeps choosing, the log has one entry per step. -/
private theorem log_length_eq_of_choose_some {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) :
    ∀ (n : ℕ) (e : E), rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log = some e →
      (M.run rule seed T n).log.length = n := by
  intro n
  induction n with
  | zero =>
    intro e _
    have h0 : (M.run rule seed T 0).log = [] := rfl
    rw [h0]
    simp
  | succ n ih =>
    intro e h
    cases hchoose : rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log with
    | some e' =>
      have hlen := ih e' hchoose
      have hstep := run_step_some M rule seed T n e' hchoose
      have hlog : (M.run rule seed T (n + 1)).log.length =
          (M.run rule seed T n).log.length + 1 := by
        simp [hstep]
      rw [hlog, hlen]
    | none =>
      have hstop : M.run rule seed T (n + 1) = M.run rule seed T n :=
        run_eq_of_choose_none M rule seed T n 1 hchoose
      have hcontra : rule.choose seed T (M.run rule seed T (n + 1)).count
          (M.run rule seed T (n + 1)).log = none := by
        rw [hstop]
        exact hchoose
      have hne : (some e : Option E) ≠ none := by simp
      exact absurd (h.symm.trans hcontra) hne

/-- The log entry of a performed resampling is the chosen event. -/
private theorem executionLog_eq_some_of_choose_some {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (n : ℕ) (e : E)
    (h : rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log = some e) :
    M.executionLog rule seed T n = some e := by
  have hstep := run_step_some M rule seed T n e h
  have hlen := log_length_eq_of_choose_some M rule seed T n e h
  have hexec : M.executionLog rule seed T n =
      (M.run rule seed T (n + 1)).log[n]? := rfl
  rw [hexec, hstep]
  have happ : ((M.run rule seed T n).log ++ [e])[n]? = some e := by
    rw [List.getElem?_append]
    simp [hlen]
  exact happ

/-- Past a stop, every execution-log entry is empty. -/
private theorem executionLog_eq_none_of_choose_none {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (rule : SelectionRule M Seed)
    (seed : Seed) (T : ResamplingTable X) (n k : ℕ)
    (h : rule.choose seed T (M.run rule seed T n).count
      (M.run rule seed T n).log = none) :
    M.executionLog rule seed T (n + k) = none := by
  have hstop := run_eq_of_choose_none M rule seed T n (k + 1) h
  have heq : n + k + 1 = n + (k + 1) := Nat.add_assoc n k 1
  have hrun : M.run rule seed T (n + k + 1) = M.run rule seed T n := by
    rw [heq]
    exact hstop
  have hlen := log_length_le M rule seed T n
  have hexec : M.executionLog rule seed T (n + k) =
      (M.run rule seed T (n + k + 1)).log[(n + k)]? := rfl
  rw [hexec, hrun]
  apply List.getElem?_eq_none
  calc (M.run rule seed T n).log.length ≤ n := hlen
    _ ≤ n + k := Nat.le_add_right n k

/-- **Moser–Tardos resampling algorithm in the variable model.** For finite variable and event
index types, measurable value spaces and local bad events, and a probability law `μ v` for each
variable, the resampling table has mutually independent coordinates with their respective laws.
Events depend only on their designated variables; distinct events are adjacent exactly when
these sets overlap, using the graph interface of `lovasz_local_lemma_general_finite`.

The run starts with zero resampling counts and an empty chronological log, reading column zero.
A valid rule selects a currently holding event, increments exactly its variables' counts to read
their next table entries, and appends its label. It stops exactly when no event holds, and stopped
prefixes remain unchanged. Its execution log is defined at every index, permitting infinite runs.
An arbitrary seed allows deterministic (`Seed = Unit`) or randomized selection, and the rule may
inspect the entire table. Independence is asserted for table coordinates, without imposing
measurability on the rule or independence conditional on its choices. Designated variable sets
may be empty and need not be minimal, as allowed by `VariableModel`; Moser and Tardos instead
take `vbl(A)` to be the unique minimal determining set (§1).

Source: Robin A. Moser and Gábor Tardos, “A Constructive Proof of the General Lovász Local
Lemma,” *Journal of the ACM* 57(2), Article 11 (2010), §1, Algorithm 1.1, and §2 (execution logs
and the random source), doi:10.1145/1667053.1667060. -/
public theorem VariableModel.run_specification {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (μ : (v : V) → Measure (X v))
    [∀ v, IsProbabilityMeasure (μ v)] (rule : SelectionRule M Seed) :
    (∀ c : V × ℕ,
      Measure.map (fun T : ResamplingTable X ↦ T c) (resamplingTableMeasure μ) = μ c.1) ∧
    iIndepFun (fun c : V × ℕ ↦ fun T : ResamplingTable X ↦ T c)
      (resamplingTableMeasure μ) ∧
    (∀ (σ : (v : V) → X v) (e : E),
      M.Holds σ e ↔ (fun v : M.vbl e ↦ σ v) ∈ M.bad e) ∧
    (∀ e f : E, M.dependencyGraph.Adj e f ↔
      e ≠ f ∧ ¬Disjoint (M.vbl e) (M.vbl f)) ∧
    (∀ (seed : Seed) (T : ResamplingTable X),
      M.run rule seed T 0 = ⟨fun _ ↦ 0, []⟩ ∧
      ∀ n : ℕ, let p := M.run rule seed T n
        (∀ e : E, rule.choose seed T p.count p.log = some e →
          M.Holds (fun v ↦ T (v, p.count v)) e ∧
          M.run rule seed T (n + 1) =
            ⟨fun v ↦ if v ∈ M.vbl e then p.count v + 1 else p.count v, p.log ++ [e]⟩ ∧
          M.executionLog rule seed T n = some e) ∧
        (rule.choose seed T p.count p.log = none ↔
          ∀ e : E, ¬M.Holds (fun v ↦ T (v, p.count v)) e) ∧
        (rule.choose seed T p.count p.log = none →
          ∀ k : ℕ, M.run rule seed T (n + k) = p ∧
            M.executionLog rule seed T (n + k) = none)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact Measure.infinitePi_map_eval _ c
  · exact iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
  · intro σ e
    rfl
  · intro e f
    rfl
  · intro seed T
    refine ⟨rfl, ?_⟩
    intro n
    refine ⟨?_, ?_, ?_⟩
    · intro e h
      refine ⟨?_, ?_, ?_⟩
      · exact holds_of_choose_some M rule seed T _ _ e h
      · exact run_step_some M rule seed T n e h
      · exact executionLog_eq_some_of_choose_some M rule seed T n e h
    · constructor
      · intro h
        exact forall_not_holds_of_choose_none M rule seed T _ _ h
      · intro h
        exact choose_none_of_forall_not_holds M rule seed T _ _ h
    · intro h k
      refine ⟨?_, ?_⟩
      · exact run_eq_of_choose_none M rule seed T n k h
      · exact executionLog_eq_none_of_choose_none M rule seed T n k h

end Cslib.Algorithms.Lean.MoserTardos
