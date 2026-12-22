/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ForwardSimulation

open Cslib.Modal

private def deadEnd : KripkeModel Unit Bool := ⟨⟨()⟩, fun _ _ => False, fun _ _ => False⟩
private def loop : KripkeModel Unit Bool := ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩

private theorem sim : ForwardSimulation deadEnd loop (fun _ _ => True) where
  atom _ _ h := False.elim h
  forth _ h := False.elim h

private theorem enumerated : loop.SuccessorsEnumerated := by
  intro _
  refine ⟨[()], ?_⟩
  rintro ⟨⟩
  exact ⟨fun _ => List.mem_singleton_self (), fun _ => trivial⟩

example : PositiveDiamondInclusion deadEnd loop () () :=
  (positiveDiamondInclusion_iff_exists_forwardSimulation enumerated () ()).mpr
    ⟨fun _ _ => True, sim, trivial⟩

-- Without the back condition, box truth can fail to transfer.
example : deadEnd.Satisfies () (.box .bot) ∧ ¬loop.Satisfies () (.box .bot) :=
  ⟨fun _ h => False.elim h, fun h => h () trivial⟩

private def twoBranches : KripkeModel (Option Bool) Bool where
  nonempty_world := ⟨none⟩
  rel w v := w = none ∧ ∃ b, v = some b
  valuation w a := match w with
    | none => True
    | some b => b = a

private def bothAtoms : Formula Bool := (Formula.atom false).and (.atom true)

-- The target successors cover the atoms separately, but no single successor has both.
example : ¬PositiveDiamondInclusion loop twoBranches () none := by
  intro h
  have hBoth := (loop.satisfies_and () (.atom false) (.atom true)).mpr ⟨trivial, trivial⟩
  have hDia : loop.Satisfies () bothAtoms.dia := (loop.satisfies_dia () bothAtoms).mpr
    ⟨(), trivial, hBoth⟩
  have hp : bothAtoms.dia.DiamondPositive := .diamond (.conj (.atom false) (.atom true))
  obtain ⟨v, hv, hSat⟩ := (twoBranches.satisfies_dia none bothAtoms).mp (h _ hp hDia)
  obtain ⟨b, rfl⟩ := hv.2
  have hAtoms : b = false ∧ b = true :=
    (twoBranches.satisfies_and (some b) (.atom false) (.atom true)).mp hSat
  exact Bool.noConfusion (hAtoms.1.symm.trans hAtoms.2)
