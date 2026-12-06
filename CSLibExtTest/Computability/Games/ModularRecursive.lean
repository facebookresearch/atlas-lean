/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.ModularRecursive
import Mathlib.Data.Fintype.Fin

/-! Tests for the matching return, activation-local history, and the infinite-play objective. -/

open Cslib Cslib.Games.ModularRecursive

namespace ModularRecursiveTest

private def exits (m : Bool) : Set (Fin 3) := {x | m = true ∧ x = 1}

private abbrev Return := Σ _ : Bool, {x : Fin 3 // x ∈ exits true}

private def edge (m : Bool) : Fin 3 ⊕ Return → Fin 3 ⊕ Bool → Prop
  | .inl x, .inl y => if m then x = 0 ∧ y = 1 else x ≠ 0 ∧ y = 2
  | .inl x, .inr b => m = false ∧ x = 0 ∧ b = false
  | .inr _, .inl y => m = false ∧ (y = 1 ∨ y = 2)
  | .inr _, .inr _ => False

private abbrev G : Arena Bool Bool where
  main := false
  Node _ := Fin 3
  Box _ := Bool
  finite_node _ := inferInstance
  finite_box _ := inferInstance
  callee _ _ := true
  callee_ne_main _ _ := by decide
  entry _ := 0
  exits := exits
  edge := edge
  no_edge_to_entry m s := by
    cases m <;> cases s <;> simp [edge]
  no_edge_from_exit m x hx d := by
    change m = true ∧ x = 1 at hx
    obtain ⟨rfl, rfl⟩ := hx
    cases d <;> simp [edge]
  no_call_from_return _ _ _ := id
  nodeOwner m _ := m
  returnOwner m _ _ := m
  nodeLabel m _ := {m}
  callLabel _ b := {b}
  returnLabel _ b _ := {!b}

private def result : G.Return false := ⟨false, ⟨1, by simp [G, exits]⟩⟩

private def callerPast : List (G.Vertex false) := [.call false, .node 0]

private def callSite : G.State := ⟨false, .bottom, [.node 0], .call false⟩
private def enterSite : G.State := ⟨true, .push .bottom false callerPast, [], .node 0⟩
private def exitSite : G.State := ⟨true, .push .bottom false callerPast, [.node 0], .node 1⟩
private def returnSite : G.State := ⟨false, .bottom, callerPast, .ret result⟩

private def home (n : ℕ) : G.State :=
  ⟨false, .bottom, List.replicate n (.node 2) ++ .ret result :: callerPast, .node 2⟩

-- A callee starts without the caller's past; neither the entry nor the exit is a return vertex.
example : G.Step callSite enterSite :=
  .call (G := G) (m := false) (s := .bottom) (h := [.node 0]) (b := false)

private theorem call_unique {t : G.State} (step : G.Step callSite t) : t = enterSite := by
  generalize src : callSite = s at step
  cases step with
  | @move _ _ _ u _ _ _ => cases u <;> cases src
  | call => cases src; rfl
  | ret _ => cases src

example : ¬ G.Step callSite
    ⟨true, .push .bottom false callerPast, [.node 0], .node 0⟩ := by
  intro h
  have eq := call_unique h
  cases eq

-- Return preserves the caller's call vertex and earlier node and does not transfer the callee.
example : G.Step exitSite returnSite :=
  .ret (G := G) (m := false) (s := .bottom) (b := false) result.2

private theorem return_unique {t : G.State} (step : G.Step exitSite t) : t = returnSite := by
  generalize src : exitSite = s at step
  cases step with
  | @move _ _ _ u v legal _ =>
    cases u with
    | inl _ =>
      cases src
      exact (G.no_edge_from_exit true (1 : Fin 3) (by simp [exits]) v legal).elim
    | inr _ => cases src
  | call => cases src
  | ret exit =>
    obtain ⟨x, hx⟩ := exit
    cases src
    rfl

example : ¬ G.Step exitSite ⟨false, .bottom, [], .ret result⟩ := by
  intro h
  have eq := return_unique h
  cases eq

-- The return step cannot select another box even when both boxes invoke the same module.
example : ¬ G.Step exitSite ⟨false, .bottom, callerPast, .ret ⟨true, result.2⟩⟩ := by
  intro h
  have eq := return_unique h
  cases eq

private def strategy : G.ModularStrategy false where
  choose m history u owned _ := by
    cases m with
    | true =>
      cases u <;> simp [Arena.Controlled, G] at owned
    | false =>
      cases u with
      | inl x =>
        by_cases h : x = 0
        · exact ⟨.inr false, by change edge false (.inl x) (.inr false); simp [edge, h]⟩
        · exact ⟨.inl 2, by change edge false (.inl x) (.inl 2); simp [edge, h]⟩
      | inr r =>
        cases history with
        | nil => exact ⟨.inl 1, ⟨rfl, Or.inl rfl⟩⟩
        | cons first _ =>
          cases first with
          | node _ => exact ⟨.inl 2, ⟨rfl, Or.inr rfl⟩⟩
          | call _ | ret _ => exact ⟨.inl 1, ⟨rfl, Or.inl rfl⟩⟩

-- These two histories end at the same return, but the opposite order changes the choice.
example : G.Consistent strategy false [.node 0, .call false] (.inr result) (.inl 2) :=
  fun _ _ => rfl

example : ¬ G.Consistent strategy false callerPast (.inr result) (.inl 2) := by
  intro h
  have legal : G.edge false (.inr result) (.inl 2) := ⟨rfl, Or.inr rfl⟩
  have eq : (Sum.inl (2 : Fin 3) : G.Target false) = .inl 1 := h legal rfl
  cases eq

private def path : ωSequence G.State := ⟨fun
  | 0 => G.initial
  | 1 => callSite
  | 2 => enterSite
  | 3 => exitSite
  | 4 => returnSite
  | n + 5 => home n⟩

private theorem conforms : G.Conforms strategy path := by
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 =>
    exact .move (G := G) (m := false) (u := .inl 0) (v := .inr false)
      (by simp [edge]) fun _ _ => rfl
  | 1 =>
    exact .call (G := G) (m := false) (s := .bottom) (h := [.node 0]) (b := false)
  | 2 =>
    apply Arena.StepWith.move (G := G) (m := true) (u := .inl 0) (v := .inl 1) (by simp [edge])
    intro _ h
    simp [Arena.Controlled] at h
  | 3 => exact .ret (G := G) (m := false) (s := .bottom) (b := false) result.2
  | 4 =>
    exact .move (G := G) (m := false) (u := .inr result) (v := .inl 2)
      (by simp [edge]) fun _ _ => rfl
  | n + 5 =>
    change G.StepWith (G.Consistent strategy) (home n) (home (n + 1))
    simpa only [home, List.replicate_succ, List.cons_append, Arena.sourceVertex,
      Arena.targetVertex] using
      (Arena.StepWith.move (G := G) (allow := G.Consistent strategy) (m := false) (s := .bottom)
        (h := List.replicate n (.node 2) ++ .ret result :: callerPast)
        (u := .inl 2) (v := .inl 2) (by simp [edge]) (fun _ _ => rfl))

example : G.IsPlay path := conforms.isPlay

example : G.word path 1 = {false} ∧ G.word path 4 = {true} := ⟨rfl, rfl⟩

-- The empty objective loses on this actual conforming infinite play.
example : ¬ G.IsWinning (ωLanguage.ofSet ∅) strategy :=
  fun h => h.2 path conforms

private def stalledCall : ωSequence G.State :=
  ⟨fun | 0 => G.initial | _ + 1 => callSite⟩

-- A call is automatic: repeating the call vertex is illegal, even if all local choices agree.
example : ¬ G.Conforms strategy stalledCall := by
  intro h
  have eq : callSite = enterSite := call_unique (h.2 1).toStep
  cases eq

private def tinyExit (stop : Bool) : Set (Fin 3) := {x | stop = true ∧ x = 1}

-- No boxes. The entry leads to node 1; it loops unless node 1 is an exit. Node 2 is an
-- unreachable player-0 sink in both arenas.
private abbrev tiny (stop : Bool) : Arena Unit Bool where
  main := ()
  Node _ := Fin 3
  Box _ := Empty
  finite_node _ := inferInstance
  finite_box _ := inferInstance
  callee _ b := nomatch b
  callee_ne_main _ b := nomatch b
  entry _ := 0
  exits _ := tinyExit stop
  edge _
    | .inl x, .inl y => (x = 0 ∨ x = 1 ∧ stop = false) ∧ y = 1
    | .inr ⟨b, _⟩, _ => nomatch b
    | _, .inr b => nomatch b
  no_edge_to_entry _ u := by
    cases u with
    | inl x => simp
    | inr r => exact nomatch r.1
  no_edge_from_exit _ x hx d := by
    change stop = true ∧ x = 1 at hx
    obtain ⟨rfl, rfl⟩ := hx
    cases d with
    | inl y => simp
    | inr b => exact nomatch b
  no_call_from_return _ _ b := nomatch b
  nodeOwner _ _ := false
  returnOwner _ b _ := nomatch b
  nodeLabel _ _ := ∅
  callLabel _ b := nomatch b
  returnLabel _ b _ := nomatch b

private theorem tinyMove (stop : Bool) (σ : (tiny stop).ModularStrategy false)
    (s : (tiny stop).Stack ()) (past : List ((tiny stop).Vertex ())) (x : Fin 3)
    (hx : x = 0 ∨ x = 1 ∧ stop = false) :
    (tiny stop).StepWith ((tiny stop).Consistent σ)
      ⟨(), s, past, .node x⟩ ⟨(), s, .node x :: past, .node 1⟩ := by
  apply Arena.StepWith.move (G := tiny stop) (u := .inl x) (v := .inl 1) ⟨hx, rfl⟩
  intro legal own
  generalize target : (σ.choose () past.reverse (.inl x) own ⟨.inl 1, legal⟩).val = y
  have hy := (σ.choose () past.reverse (.inl x) own ⟨.inl 1, legal⟩).property
  rw [target] at hy
  cases y with
  | inl y => exact congrArg Sum.inl hy.2.symm
  | inr b => exact nomatch b

private theorem tinyTarget (stop : Bool) {s t : (tiny stop).State} (hs : (tiny stop).Step s t) :
    t.2.vertex = .node (1 : Fin 3) := by
  cases hs with
  | @move m s h u v legal _ =>
    cases u with
    | inl x =>
      cases v with
      | inl y => exact congrArg Arena.Vertex.node legal.2
      | inr b => exact nomatch b
    | inr r => exact nomatch r.1
  | @call _ _ _ b => exact nomatch b
  | @ret _ _ _ b _ _ => exact nomatch b

-- Merely being owned by player 0 does not make the unreachable sink demand a move.
example : (tiny false).HasWinningStrategy (ωLanguage.ofSet Set.univ) := by
  classical
  let σ := Classical.choice ((tiny false).nonempty_modularStrategy false)
  refine ⟨σ, ?_, fun _ _ => Set.mem_univ _⟩
  intro s hs
  have h : s.2.vertex = .node (0 : Fin 3) ∨ s.2.vertex = .node (1 : Fin 3) := by
    cases hs with
    | refl => exact Or.inl rfl
    | tail _ step => exact Or.inr (tinyTarget false step.toStep)
  obtain ⟨m, stack, past, v⟩ := s
  cases m
  change v = .node (0 : Fin 3) ∨ v = .node (1 : Fin 3) at h
  rcases h with rfl | rfl
  · exact ⟨_, tinyMove false σ stack past 0 (Or.inl rfl)⟩
  · exact ⟨_, tinyMove false σ stack past 1 (Or.inr ⟨rfl, rfl⟩)⟩

private def mainExit : (tiny true).State := ⟨(), .bottom, [.node 0], .node 1⟩

private theorem mainExit_stops (s : (tiny true).State) : ¬ (tiny true).Step mainExit s := by
  intro h
  generalize src : mainExit = t at h
  cases h with
  | @move m _ _ u v legal _ =>
    cases u with
    | inl x =>
      cases src
      exact (tiny true).no_edge_from_exit () (1 : Fin 3) ⟨rfl, rfl⟩ v legal
    | inr r => exact nomatch r.1
  | @call _ _ _ b => exact nomatch b
  | @ret _ _ _ b _ _ => exact nomatch b

-- The main exit ends the only maximal play. It loses even for the universal objective.
example (L : ωLanguage (Set Bool)) : ¬ (tiny true).HasWinningStrategy L := by
  rintro ⟨σ, h, _⟩
  have hstep : (tiny true).StepWith ((tiny true).Consistent σ) (tiny true).initial mainExit :=
    tinyMove true σ .bottom [] 0 (Or.inl rfl)
  obtain ⟨t, ht⟩ := h mainExit (Relation.ReflTransGen.single hstep)
  exact mainExit_stops t ht.toStep

end ModularRecursiveTest
