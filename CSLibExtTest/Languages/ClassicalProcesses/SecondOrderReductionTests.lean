/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.ClassicalProcesses.SecondOrderReduction

/-!
# Second-order Classical Processes tests

Check binder scope, type substitution and the typing premises of the exponential and
polymorphic cut reductions and commuting conversions.
-/

namespace Cslib.ClassicalProcesses.SecondOrder

open Cslib.Logic.CLL.SecondOrder (SOProposition)

private abbrev Γw : Context Unit := (∅ : Context Unit).insert 2 .one

private theorem emptyClient : (∅ : Context Unit).IsClient := by
  intro e he
  exact (Multiset.notMem_zero e he).elim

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
    emptyClient (HasType.sendUnit 1)
    (HasType.recvUnit (by simp [Γw, Finmap.mem_insert, Finmap.notMem_empty]) (HasType.sendUnit 2))

private def twoClients : Proc Unit :=
  Proc.request 0 4 (.recvUnit (.const 4)
    (Proc.request 1 4 (.recvUnit (.const 4) (.sendUnit (.const 2)))))

-- Contraction merges two real requests. The reduct has two cuts to distinct server copies.
example : Step Γw
    (Proc.cut (.bang .one) 3 (Proc.serve 3 4 (.sendUnit (.const 4))) (twoClients.merge 3 0 1))
    (Proc.cut (.bang .one) 0 (Proc.serve 0 4 (.sendUnit (.const 4)))
      (Proc.cut (.bang .one) 1 (Proc.serve 1 4 (.sendUnit (.const 4))) twoClients)) := by
  have hΓ : (∅ : Context Unit) ∪ Γw = Γw := Finmap.empty_union
  refine hΓ ▸ Step.serveContract (Γ := ∅) (Δ := Γw) (x := 3) (y := 4) (x₁ := 0) (x₂ := 1)
    (a := .one) ⟨Finmap.disjoint_empty _, ?_⟩ emptyClient (HasType.sendUnit 4) ?_
  · simp [Context.Fresh, Γw, Finmap.mem_insert, Finmap.notMem_empty]
  · rw [Finmap.insert_insert_of_ne Γw (by decide : (0 : ℕ) ≠ 1)]
    refine HasType.request (x := 0) (y := 4) (a := .bot) ?_ (HasType.recvUnit ?_ ?_)
    · simp [Context.Fresh, Γw, Finmap.mem_insert, Finmap.notMem_empty]
    · decide
    · refine HasType.request (x := 1) (y := 4) (a := .bot) ?_ (HasType.recvUnit ?_ ?_)
      · simp [Context.Fresh, Γw, Finmap.mem_insert, Finmap.notMem_empty]
      · decide
      · exact HasType.sendUnit 2

private abbrev Γtop : Context Unit := (∅ : Context Unit).insert 1 .top
private abbrev Δvar : Context Unit := (∅ : Context Unit).insert 2 (.tvar 0)

-- The receiver's unrelated free type variable is lifted, not captured, by the type input.
example : Step (Γtop ∪ Δvar)
    (Proc.cut (.ex .zero) 0 (.sendType (.const 0) (.all (.tvar 0)) (.link (.const 0) (.const 1)))
      (.recvType (.const 0) (.offerEmpty (.const 0))))
    (Proc.cut .zero 0 (.link (.const 0) (.const 1)) (.offerEmpty (.const 0))) := by
  refine Step.exAll (a := .all (.tvar 0)) (b := .zero) ⟨?_, ?_⟩
    (HasType.link (a := .zero) (by decide)) ?_
  · simp [Finmap.Disjoint, Γtop, Δvar, Finmap.mem_insert, Finmap.notMem_empty]
  · simp [Context.Fresh, Γtop, Δvar, Finmap.mem_insert, Finmap.notMem_empty]
  · change HasType (((∅ : Context Unit).insert 2 (.tvar 1)).insert 0 .top) (.offerEmpty (.const 0))
    exact HasType.offerEmpty _ (by decide)

private abbrev cutType (i : ℕ) : SOProposition Unit := .tensor (.tvarDual i) (.tvar i)

private def peer (i : ℕ) : Proc Unit :=
  Proc.cut (cutType i).dual 2 (Proc.recv 2 3 (.link (.const 3) (.const 2)))
    (.link (.const 1) (.const 2))

-- Commuting past a type input lifts the cut type and type annotations in the other process.
example : Step ((∅ : Context Unit).insert 0 (.all .top))
    (Proc.cut (cutType 0) 1 (.recvType (.const 0) (.offerEmpty (.const 0))) (peer 0))
    (.recvType (.const 0) (Proc.cut (cutType 1) 1 (.offerEmpty (.const 0)) (peer 1))) := by
  have hLeft : HasType ((∅ : Context Unit).liftTypes.insert 0 .top |>.insert 1 (cutType 1))
      (.offerEmpty (.const 0)) := by
    rw [Finmap.insert_insert_of_ne _ (by decide : (0 : ℕ) ≠ 1)]
    exact HasType.offerEmpty _ (by decide)
  have hRight : HasType ((∅ : Context Unit).insert 1 (cutType 0).dual) (peer 0) := by
    have hΓ : (∅ : Context Unit) ∪ (∅ : Context Unit).insert 1 (cutType 0).dual =
        (∅ : Context Unit).insert 1 (cutType 0).dual := Finmap.empty_union
    unfold peer
    refine hΓ ▸ HasType.cut (x := 2) (a := (cutType 0).dual) (Finmap.disjoint_empty _) ?_ ?_ ?_
    · simp [Context.Fresh, Finmap.mem_insert, Finmap.notMem_empty]
    · refine HasType.recv (x := 2) (y := 3) (a := .tvar 0) (b := .tvarDual 0) ?_
        (HasType.link (a := .tvar 0) (by decide))
      simp [Context.Fresh, Finmap.notMem_empty]
    · rw [Finmap.insert_insert_of_ne _ (by decide : (1 : ℕ) ≠ 2), SOProposition.dual_dual]
      exact HasType.link (a := (cutType 0).dual) (by decide)
  have hΓ : (∅ : Context Unit) ∪ ∅ = ∅ := Finmap.empty_union
  exact congrArg (fun Γ : Context Unit => Γ.insert 0 (.all .top)) hΓ ▸
    Step.commAll (Γ := ∅) (Δ := ∅) (c := cutType 0)
      ⟨Finmap.disjoint_empty _, by simp [Context.Fresh, Finmap.notMem_empty]⟩ hLeft hRight

-- The external context in κ! cannot contain a linear unit channel.
example : ¬ Γw.IsClient := by
  intro h
  have he : (⟨2, SOProposition.one⟩ : Sigma fun _ : ℕ => SOProposition Unit) ∈ Γw.entries := by
    exact Finmap.lookup_eq_some_iff.mp (by simp [Γw])
  exact Bool.noConfusion (h _ he)

end Cslib.ClassicalProcesses.SecondOrder
