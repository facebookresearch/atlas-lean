/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchTrace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Paths of the selected switch network

A selected switch joins a wire segment before its layer to the corresponding segment after it.
Every segment is connected to the input tracked back by the inverse prefix permutation. Two
segments are in the same path precisely when those input labels agree.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.SwitchNetwork

open SimpleGraph

variable {n : ℕ} (S : SwitchNetwork n)

/-- The routing graph on wire segments, retaining exactly the selected turns between layers. -/
def routeGraph (active : Fin S.schedule.length → Bool) : SimpleGraph S.Edge where
  Adj e f := ∃ (k : Fin S.schedule.length) (i : Fin n),
    (e = (k.castSucc, i) ∧ f = (k.succ, switchPerm (S.schedule.get k) (active k) i)) ∨
      (f = (k.castSucc, i) ∧ e = (k.succ, switchPerm (S.schedule.get k) (active k) i))
  symm := ⟨by
    rintro _ _ ⟨k, i, h⟩
    exact ⟨k, i, h.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨k, i, h | h⟩
    all_goals
      have hk := congrArg (fun e : S.Edge => e.1.val) (h.1.symm.trans h.2)
      change k.val = k.val + 1 at hk
      omega⟩

/-- The input wire to which a segment belongs, by inverting the switches it has already crossed. -/
def routeInput (active : Fin S.schedule.length → Bool) (e : S.Edge) : Fin n :=
  (forwardThrough S.schedule active e.1.val).symm e.2

private theorem routeInput_switchTurn (active : Fin S.schedule.length → Bool)
    (k : Fin S.schedule.length) (i : Fin n) :
    S.routeInput active (k.castSucc, i) =
      S.routeInput active (k.succ, switchPerm (S.schedule.get k) (active k) i) := by
  let before := forwardThrough S.schedule active k.val
  let step := switchPerm (S.schedule.get k) (active k)
  change before.symm i = (forwardThrough S.schedule active (k.val + 1)).symm (step i)
  rw [forwardThrough_succ]
  apply (step * before).injective
  rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

/-- A wire in the path of its input occupies the position given by the prefix permutation. -/
theorem routeGraph_reachable_from_input (active : Fin S.schedule.length → Bool) (i : Fin n)
    (k : Fin (S.schedule.length + 1)) :
    (S.routeGraph active).Reachable (0, i) (k, forwardThrough S.schedule active k.val i) := by
  have hpath (j : ℕ) (h : j ≤ S.schedule.length) :
      (S.routeGraph active).Reachable (0, i)
        ((⟨j, by omega⟩ : Fin (S.schedule.length + 1)), forwardThrough S.schedule active j i) := by
    induction j with
    | zero =>
      have hz : (⟨0, by omega⟩ : Fin (S.schedule.length + 1)) = 0 := Fin.ext (by simp)
      rw [forwardThrough, Equiv.Perm.one_apply, hz]
    | succ j ih =>
      let l : Fin S.schedule.length := ⟨j, by omega⟩
      let wire := forwardThrough S.schedule active j i
      refine (ih (by omega)).trans (Adj.reachable ?_)
      refine ⟨l, wire, Or.inl ⟨rfl, ?_⟩⟩
      refine Prod.ext ?_ ?_
      · exact Fin.ext rfl
      · change forwardThrough S.schedule active (l.val + 1) i =
          switchPerm (S.schedule.get l) (active l) (forwardThrough S.schedule active l.val i)
        rw [forwardThrough_succ, Equiv.Perm.mul_apply]
  exact hpath k.val (by omega : k.val ≤ S.schedule.length)

/-- Following selected switch turns joins exactly those segments of the same input wire. -/
theorem routeGraph_reachable_iff (active : Fin S.schedule.length → Bool) (e f : S.Edge) :
    (S.routeGraph active).Reachable e f ↔ S.routeInput active e = S.routeInput active f := by
  have fromRoot (g : S.Edge) : (S.routeGraph active).Reachable (0, S.routeInput active g) g := by
    rcases g with ⟨gap, wire⟩
    simpa only [routeInput, Equiv.apply_symm_apply] using
      S.routeGraph_reachable_from_input active (S.routeInput active (gap, wire)) gap
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons adj _ ih =>
      obtain ⟨k, i, h⟩ := adj
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (S.routeInput_switchTurn active k i).trans ih
      · exact (S.routeInput_switchTurn active k i).symm.trans ih
  · intro h
    exact (fromRoot e).symm.trans (h.symm ▸ fromRoot f)

/-- In particular, the output segment reached by an input is the one given by the forward
permutation of the whole schedule. -/
theorem routeGraph_reachable_to_output (active : Fin S.schedule.length → Bool) (i : Fin n) :
    (S.routeGraph active).Reachable (0, i)
      (Fin.last S.schedule.length, forwardThrough S.schedule active S.schedule.length i) :=
  S.routeGraph_reachable_from_input active i (Fin.last S.schedule.length)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.SwitchNetwork
