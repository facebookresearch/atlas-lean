/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.ClassicalProcesses.SecondOrderReduction

namespace Cslib.ClassicalProcesses.SecondOrder

open Cslib.Logic.CLL.SecondOrder (SOProposition)

private abbrev Γw : Context Unit := (∅ : Context Unit).insert 2 .one

-- Channel abstraction is local to the transmitted branch, not the continuation.
example : Proc.send (Atom := Unit) 0 1 (.link (.const 1) (.const 2))
      (.link (.const 1) (.const 2)) =
    .sendBind (.const 0) (.link (.var 0) (.const 2)) (.link (.const 1) (.const 2)) := rfl

-- Type substitution lifts the replacement beneath a nested type input.
example : (Proc.recvType (Atom := Unit) (.const 0)
      (.sendType (.const 1) (.tensor (.tvar 1) (.tvar 0)) (.sendUnit (.const 1)))).substType
      (.tensor (.tvar 0) .one) =
    .recvType (.const 0)
      (.sendType (.const 1) (.tensor (.tensor (.tvar 1) .one) (.tvar 0))
        (.sendUnit (.const 1))) := rfl

-- Cutting a server against one request starts a single session on the bound endpoint.
example : Step Γw
    (Proc.cut (.bang .one) 0 (Proc.serve 0 1 (.sendUnit (.const 1)))
      (Proc.request 0 1 (.recvUnit (.const 1) (.sendUnit (.const 2)))))
    (Proc.cut .one 1 (.sendUnit (.const 1)) (.recvUnit (.const 1) (.sendUnit (.const 2)))) := by
  have hΓ : (∅ : Context Unit) ∪ Γw = Γw := Finmap.empty_union
  exact hΓ ▸ Step.serveRequest (Γ := ∅) (Δ := Γw) (x := 0) (y := 1) (a := .one)
    ⟨Finmap.disjoint_empty _, by simp [Context.Fresh, Γw, Finmap.mem_insert, Finmap.notMem_empty]⟩
    (by intro e he; exact (Multiset.notMem_zero e he).elim) (HasType.sendUnit 1)
    (HasType.recvUnit (by simp [Γw, Finmap.mem_insert, Finmap.notMem_empty]) (HasType.sendUnit 2))

-- Replication separates and then reunites a shared client channel, leaving unrelated names
-- in the client continuation unchanged. The two provider session names are independently bound.
example : Proc.duplicateServer (Atom := Unit) .one 1 2 3 10
      (.offer (.const 4) (.link (.const 1) (.const 4)) (.link (.const 4) (.const 1)))
      (.offer (.const 5) (.link (.const 2) (.const 5)) (.link (.const 5) (.const 3))) =
    Proc.cut (.bang .one) 2
      (Proc.serve 2 1 (.offer (.const 4) (.link (.const 1) (.const 4))
        (.link (.const 4) (.const 1))))
      (Proc.cut (.bang .one) 3
        (Proc.serve 3 1 (.offer (.const 4) (.link (.const 1) (.const 4))
          (.link (.const 4) (.const 1))))
        (.offer (.const 5) (.link (.const 2) (.const 5))
          (.link (.const 5) (.const 3)))) := rfl

-- The external context in κ! cannot contain a linear unit channel.
example : ¬ Γw.IsClient := by
  intro h
  have he : (⟨2, SOProposition.one⟩ : Sigma fun _ : ℕ => SOProposition Unit) ∈ Γw.entries := by
    exact Finmap.lookup_eq_some_iff.mp (by simp [Γw])
  exact Bool.noConfusion (h _ he)

end Cslib.ClassicalProcesses.SecondOrder
