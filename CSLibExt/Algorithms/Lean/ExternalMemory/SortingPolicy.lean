/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.ExternalMemory.BlockTransfer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Observations and sorting costs for the one-disk I/O model

A policy sees internal memory, never the disk for free. Its control history can remember previous
observations. The unrestricted observation exposes the ranks of the resident records. The
comparison observation exposes only occupancy and the relative order of two resident records.
Neither policy can turn control information into output records: its writes move records that
are physically present. A single policy must sort all input permutations of the given size.

Source: Aggarwal and Vitter, *The Input/Output Complexity of Sorting and Related Problems*,
Communications of the ACM 31 (1988), §§2–4, especially the sorting instance, Theorem 3.1 and
the comparison-tree argument for the average case. The cost is per completed computation.
-/

@[expose] public section

namespace Cslib.Algorithms.ExternalMemory

variable {C : Config} {α : Type*}

/-- A physical choice of one internal rearrangement, one input or one output. A rearrangement
selects one resident source (or the empty value) for each destination, without synthesizing keys. -/
inductive Action (C : Config) where
  /-- Copy or discard resident records. -/
  | rearrange (source : Fin C.memory → Option (Fin C.memory))
  /-- Read one window, either copying or moving its selected entries. -/
  | input (w : Window C) (erase : Bool)
  /-- Write one window, either copying or moving its selected entries. -/
  | output (w : Window C) (erase : Bool)

/-- Number of I/Os charged for an action. -/
def Action.cost : Action C → ℕ
  | .rearrange _ => 0
  | .input _ _ | .output _ _ => 1

/-- Simultaneous writes to selected destinations, leaving all other addresses unchanged. -/
noncomputable def scatter {ι β γ : Type*} (loc : ι → β) (put : ι → γ)
    (old : β → γ) (x : β) : γ := by
  classical
  exact if h : ∃ i, loc i = x then put h.choose else old x

private theorem scatter_at {ι β γ : Type*} {loc : ι → β} (hl : Function.Injective loc)
    (put : ι → γ) (old : β → γ) (i : ι) : scatter loc put old (loc i) = put i := by
  classical
  let h : ∃ j, loc j = loc i := ⟨i, rfl⟩
  simp only [scatter, h, ↓reduceDIte]
  exact congrArg put (hl h.choose_spec)

private theorem scatter_outside {ι β γ : Type*} (loc : ι → β) (put : ι → γ) (old : β → γ)
    {x : β} (hx : ∀ i, loc i ≠ x) : scatter loc put old x = old x := by
  classical
  have hn : ¬ ∃ i, loc i = x := fun ⟨i, hi⟩ => hx i hi
  simp [scatter, hn]

private theorem address_injective (w : Window C) : Function.Injective w.address := by
  intro i j h
  exact w.disk.injective (Fin.ext (Nat.add_left_cancel h))

/-- Perform a single specified action on the two stores. All selected values come from the
pre-action store, even for an internal rearrangement that permutes several occupied slots. -/
noncomputable def Action.perform : Action C → Stores C α → Stores C α
  | .rearrange src, s => ⟨fun j => (src j).bind s.ram, s.disk⟩
  | .input w erase, s =>
    ⟨scatter w.ram (fun i => s.disk (w.address i)) s.ram,
      scatter w.address (fun i => if erase then none else s.disk (w.address i)) s.disk⟩
  | .output w erase, s =>
    ⟨scatter w.ram (fun i => if erase then none else s.ram (w.ram i)) s.ram,
      scatter w.address (fun i => s.ram (w.ram i)) s.disk⟩

/-- Every policy action has a physical trace at exactly its indicated cost. -/
theorem Action.legal (a : Action C) (s : Stores C α) : Run a.cost s (a.perform s) := by
  cases a with
  | rearrange src =>
    apply Run.internal (.nil s)
    refine ⟨rfl, fun j v hj => ?_⟩
    change (src j).bind s.ram = some v at hj
    cases h : src j with
    | none => simp [h] at hj
    | some i => exact ⟨i, by simpa [h] using hj⟩
  | input w erase =>
    apply Run.input w erase (.nil s)
    simp only [Input, Action.perform]
    exact ⟨scatter_at w.ram.injective _ _, fun _ h => scatter_outside _ _ _ h,
      scatter_at (address_injective w) _ _, fun _ h => scatter_outside _ _ _ h⟩
  | output w erase =>
    apply Run.output w erase (.nil s)
    simp only [Output, Action.perform]
    exact ⟨scatter_at (address_injective w) _ _, fun _ h => scatter_outside _ _ _ h,
      scatter_at w.ram.injective _ _, fun _ h => scatter_outside _ _ _ h⟩

/-- Comparisons reveal occupied slots and the order of *resident* records, not their numeric
ranks or any keys on disk. The second observation is false if either operand is absent. -/
def comparisons (C : Config) (ram : Fin C.memory → Option (Fin C.records)) :
    (Fin C.memory → Bool) × (Fin C.memory → Fin C.memory → Bool) :=
  (fun i => (ram i).isSome, fun i j =>
    match ram i, ram j with
    | some x, some y => decide (x ≤ y)
    | _, _ => false)

/-- Deterministic control: given observations so far (newest first, including the current one),
halt or choose an action. Disk contents are not passed to the policy. -/
abbrev Policy (C : Config) (Obs : Type*) := List Obs → Option (Action C)

/-- Execute with a fuel bound on *all* steps. `none` means no halt within that bound; internal
steps use fuel but do not contribute to the returned I/O count. -/
noncomputable def execute {Obs : Type*} (observe : (Fin C.memory → Option α) → Obs)
    (policy : Policy C Obs) : ℕ → List Obs → Stores C α → Option (ℕ × Stores C α)
  | 0, _, _ => none
  | n + 1, history, s =>
    let log := observe s.ram :: history
    match policy log with
    | none => some (0, s)
    | some a => (execute observe policy n log (a.perform s)).map fun (k, t) => (a.cost + k, t)

/-- The completed execution returned by `execute` witnesses the physical I/O cost. -/
theorem execute_legal {Obs : Type*} (obs : (Fin C.memory → Option α) → Obs) (p : Policy C Obs)
    (fuel : ℕ) {hist : List Obs} {s t : Stores C α} {k : ℕ}
    (h : execute obs p fuel hist s = some (k, t)) : Run k s t := by
  induction fuel generalizing hist s k t with
  | zero => simp [execute] at h
  | succ n ih =>
    cases ha : p (obs s.ram :: hist) with
    | none =>
      have he : (0, s) = (k, t) := by simpa [execute, ha] using h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact .nil _
    | some a =>
      cases he : execute obs p n (obs s.ram :: hist) (a.perform s) with
      | none => simp [execute, ha, he] at h
      | some res =>
        obtain ⟨j, u⟩ := res
        have hx : (a.cost + j, u) = (k, t) := by simpa [execute, ha, he] using h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        exact (a.legal s).trans (ih he)

/-- A cost function for one policy sorting distinct records: from every permuted initial file
it must halt with an empty internal store and with ranks `0, …, N-1` in the first `N` disk slots.
No condition is imposed on unused scratch disk addresses. -/
def SortsAtCost {Obs : Type*} (C : Config) (obs : (Fin C.memory → Option (Fin C.records)) → Obs)
    (p : Policy C Obs) (cost : Equiv.Perm (Fin C.records) → ℕ) : Prop :=
  ∀ π : Equiv.Perm (Fin C.records), ∃ fuel t,
    execute obs p fuel [] (file C π) = some (cost π, t) ∧
    (∀ j, t.ram j = none) ∧ ∀ i : Fin C.records, t.disk i.val = some i

/-- Worst-case cost over all orders of the `N` distinct keys. -/
noncomputable def worst (C : Config) (cost : Equiv.Perm (Fin C.records) → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun π => (cost π : ℝ)

/-- Uniform average over the `N!` input orders, for *one* sorting policy. -/
noncomputable def average (C : Config) (cost : Equiv.Perm (Fin C.records) → ℕ) : ℝ :=
  (∑ π, (cost π : ℝ)) / (Fintype.card (Equiv.Perm (Fin C.records)) : ℝ)

end Cslib.Algorithms.ExternalMemory
