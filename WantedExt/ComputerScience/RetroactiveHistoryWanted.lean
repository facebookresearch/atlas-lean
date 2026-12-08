/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.RetroactiveHistory

namespace Cslib.Algorithms.Lean.RetroactiveHistory

universe u v w

/-- **Specification of the reference retroactive-history machine, as a statement.**
The reference machine `run` implements retroactive
operations on a legal finite history of updates at distinct timestamps. The ordered list
`history.toList` is replayed from `initial`; `step` returns `none` for an illegal update.
Insertion requires a vacant timestamp, deletion requires an occupied timestamp, and either
edit succeeds exactly when the entire edited history remains legal. Replaying the edited
history includes every later update, so its effects propagate along the single timeline.
Both interfaces answer present queries on the resulting present state. The full interface
also answers queries after the updates at or before the specified time; `Request.queryAt`
is available only with `full = true`. Ordinary present updates are insertions at a new time
after all recorded updates. No complexity bound is asserted.

Source: E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures",
ACM Transactions on Algorithms 3(2), Article 13 (2007), §§2.1–2.4;
https://doi.org/10.1145/1240233.1240236. Sections 2.1–2.4 define the partial and full interfaces
and assume valid edits. The paper does not prove the replay and rejection specification for `run`.
-/
theorem_wanted run_spec {Time : Type u} {Update : Type v} {State : Type w}
    [Ord Time] [Std.TransOrd Time] [Std.LawfulEqOrd Time]
    (initial : State) (step : State → Update → Option State)
    (history : Std.TreeMap Time Update) (present : State)
    (hlegal : history.toList.foldlM (fun state entry ↦ step state entry.2) initial =
      some present) :
    let replay := fun (entries : Std.TreeMap Time Update) (through : Option Time) ↦
      (entries.toList.filter (fun entry ↦
        !through.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
          (fun state entry ↦ step state entry.2) initial
    (∀ (full : Bool) (time : Time) (update : Update) (edited : Std.TreeMap Time Update),
      run initial step history (.insert (full := full) time update) =
          some (edited, PUnit.unit) ↔
        history.contains time = false ∧ edited = history.insert time update ∧
          ∃ state : State, replay edited none = some state) ∧
    (∀ (full : Bool) (time : Time) (edited : Std.TreeMap Time Update),
      run initial step history (.erase (full := full) time) = some (edited, PUnit.unit) ↔
        history.contains time = true ∧ edited = history.erase time ∧
          ∃ state : State, replay edited none = some state) ∧
    (∀ (full : Bool) (α : Type w) (read : State → α),
      run initial step history (.query (full := full) read) = some (history, read present)) ∧
    (∀ (time : Time) (α : Type w) (read : State → α),
      ∃ state : State, replay history (some time) = some state ∧
        run initial step history (.queryAt time read) = some (history, read state))

end Cslib.Algorithms.Lean.RetroactiveHistory
