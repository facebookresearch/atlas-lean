/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.LoopFreePaths
import CSLibExt.Foundations.Semantics.LTS.CslibBridge

/-! # Regression tests for loop-free paths and safety -/

set_option autoImplicit false

namespace CSLibExtTest.Foundations.Semantics.LTS.LoopFreePaths

open Cslib

-- `0 → 1 → 2` with a back edge `1 → 0`; `2` is terminal, and `3` and `4` are isolated.
private def graph : LTS ℕ Unit where
  Tr s _ t := (s = 0 ∧ t = 1) ∨ (s = 1 ∧ (t = 0 ∨ t = 2))

private def direct : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 0

private def detour : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 2

-- Even an isolated state is a loop-free path of length zero.
example : graph.LoopFreePath (fun _ => 4) 0 := by
  apply LTS.loopFreePath_iff.mpr
  exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ _ _ => by omega⟩

private theorem direct_loopFree : graph.LoopFreePath direct 2 := by
  apply LTS.loopFreePath_iff.mpr
  constructor
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> exact ⟨(), by simp [graph, direct]⟩
  · intro i j hij hj
    have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

-- Distinct states do not suffice: there is no direct transition from 0 to 2.
example : ¬graph.LoopFreePath (fun i => if i = 0 then 0 else 2) 1 := by
  intro h
  obtain ⟨a, hstep⟩ := (LTS.loopFreePath_iff.mp h).1 0 (by decide)
  exact (by simp [graph] : ¬graph.Tr 0 a 2) hstep

-- The detour has the same endpoints and four valid steps, but revisits its starting state.
example : detour 0 = direct 0 ∧ detour 4 = direct 2 ∧
    (∀ i < 4, graph.UnlabelledTr (detour i) (detour (i + 1))) ∧ ¬graph.LoopFreePath detour 4 := by
  refine ⟨rfl, rfl, ?_, fun h => (LTS.loopFreePath_iff.mp h).2 0 2 (by decide) (by decide) rfl⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact ⟨(), by simp [graph, detour]⟩

-- The final state counts in the distinctness test: the two-step prefix ends back at 0.
example : ¬graph.LoopFreePath detour 2 :=
  fun h => (LTS.loopFreePath_iff.mp h).2 0 2 (by decide) (by decide) rfl

-- All four steps of `0 → 1 → 2 → 1 → 3` are valid, but the two interior visits to 1 repeat.
private def interiorGraph : LTS ℕ Unit where
  Tr s _ t := (s = 0 ∧ t = 1) ∨ (s = 1 ∧ (t = 2 ∨ t = 3)) ∨ (s = 2 ∧ t = 1)

private def interiorDetour : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | _ => 3

example : (∀ i < 4, interiorGraph.UnlabelledTr (interiorDetour i) (interiorDetour (i + 1))) ∧
    ¬interiorGraph.LoopFreePath interiorDetour 4 := by
  refine ⟨?_, fun h => (LTS.loopFreePath_iff.mp h).2 1 3 (by decide) (by decide) rfl⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact ⟨(), by simp [interiorGraph, interiorDetour]⟩

-- The nonzero-offset subpath has the edge 1 → 2. The full path's final singleton is legal too.
example : (fun i => direct (i + 1)) 0 = 1 ∧ (fun i => direct (i + 1)) 1 = 2 ∧
    graph.Tr 1 () 2 ∧ (1 : ℕ) ≠ 2 :=
  ⟨rfl, rfl, by simp [graph], by decide⟩

example : graph.LoopFreePath (fun i => direct (i + 1)) 1 ∧
    graph.LoopFreePath (fun i => direct (i + 2)) 0 :=
  ⟨direct_loopFree.subpath (by decide), direct_loopFree.subpath (by decide)⟩

-- An empty trace cannot change the state; a one-step trace would require the missing edge 0 → 2.
private theorem direct_minimal (ss : ℕ → ℕ) (n : ℕ) (hrun : graph.FiniteRun ss n)
    (hstart : ss 0 = direct 0) (hend : ss n = direct 2) : 2 ≤ n := by
  by_contra! hshort
  obtain ⟨labels, _, he, hlen, _⟩ := Semantics.LTS.execution_of_finiteRun hrun
  have htrace := he.to_mTr
  change ss 0 = 0 at hstart
  change ss n = 2 at hend
  rw [hstart, hend] at htrace
  cases labels with
  | nil => exact (by decide : ¬ (0 : ℕ) = 2) (LTS.MTr.nil_eq _ htrace)
  | cons a tail =>
      have hnil : tail = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons] at hlen
        omega)
      subst tail
      have hstep := (LTS.MTr.singleton_iff _ 0 a 2).mp htrace
      rw [Semantics.LTS.toCslib_tr] at hstep
      exact (by simp [graph] : ¬graph.Tr 0 a 2) hstep

example : graph.LoopFreePath direct 2 :=
  LTS.shortest_loopFreePath direct_loopFree.finiteRun direct_minimal

example : graph.LoopFreePath (fun _ => 4) 0 :=
  LTS.shortest_loopFreePath LTS.finiteRun_zero (fun _ n _ _ _ => Nat.zero_le n)

private def initial : Set ℕ := {0, 4}

private theorem good_three : graph.TrInv (fun s => s ≠ 3) := by
  intro s a t hst _
  rcases hst with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> decide

-- State 3 does not belong to the initial set and is never reached from it.
private theorem three_unreachable {s : ℕ} (hinit : s ∈ initial) : ¬graph.CanReach s 3 := by
  have hstart : s ≠ 3 := by
    simp [initial] at hinit
    rcases hinit with h | h <;> omega
  rintro ⟨labels, htrace⟩
  exact LTS.mtrInv_of_trInv good_three _ labels _ htrace hstart rfl

example : graph.IsPSafe initial ({3}ᶜ : Set ℕ) := by
  apply LTS.isPSafe_iff_forall_finiteRun.mpr
  intro ss n hinit hrun
  change ss n ≠ 3
  intro hend
  exact three_unreachable hinit (hend ▸ LTS.finiteRun_canReach hrun)

-- The terminal state 2 *is* reachable from 0 and violates the property excluding 2 and 3.
private theorem two_reachable : graph.CanReach 0 2 := by
  have h01 : graph.Tr 0 () 1 := by simp [graph]
  have h12 : graph.Tr 1 () 2 := by simp [graph]
  exact ⟨[(), ()], .stepL h01 (.stepL h12 .refl)⟩

example : graph.IsTerminal 2 ∧ ¬graph.IsPSafe initial ({2, 3}ᶜ : Set ℕ) := by
  refine ⟨?_, ?_⟩
  · intro a t h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro hs
    obtain ⟨ss, n, hstart, hend, hrun⟩ := LTS.exists_finiteRun_of_canReach two_reachable
    have hbad := (LTS.isPSafe_iff_forall_finiteRun.mp hs) ss n (by simp [initial, hstart]) hrun
    simp [hend] at hbad

-- Safety includes the isolated initial state 4 even though it lies on no nonempty path.
example : ¬graph.IsPSafe initial ({4}ᶜ : Set ℕ) := by
  intro hs
  have hbad := (LTS.isPSafe_iff_forall_finiteRun.mp hs) (fun _ => 4) 0
    (by simp [initial]) LTS.finiteRun_zero
  simp at hbad

end CSLibExtTest.Foundations.Semantics.LTS.LoopFreePaths
