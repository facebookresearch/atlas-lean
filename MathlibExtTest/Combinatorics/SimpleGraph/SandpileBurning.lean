/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SandpileBurning
import Mathlib.Data.Fin.VecNotation

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph Sandpile Burning Finset

-- Edge IDs 0=01, 1=02, 2=12. The two coordinates in cfg are the heights of 1 and 2.
private def graph {V E : Type*} (a b : E → V) (ne : ∀ e, a e ≠ b e) :
    EdgeIndexedMultigraph V E where
  ends e := s(a e, b e)
  loopless e _ h := by rcases Sym2.eq_iff.mp h with ⟨x, y⟩ | ⟨x, y⟩ <;> exact ne e (x.trans y.symm)
private def a : Fin 3 → Fin 3 := ![0, 0, 1]
private def b : Fin 3 → Fin 3 := ![1, 2, 2]
private abbrev triangle := graph a b (by decide +kernel)
private abbrev ord (_ : Fin 3) : LinearOrder (Fin 3) := inferInstance
private def cfg (i j : ℤ) (v : NonSink (0 : Fin 3)) : ℤ := if v.val = 1 then i else j

example : toTree? triangle 0 ord (cfg 1 1) = some {0, 1} := by decide +kernel
example : toTree? triangle 0 ord (cfg 1 0) = some {0, 2} := by decide +kernel
example : toTree? triangle 0 ord (cfg 0 1) = some {1, 2} := by decide +kernel
example : toTree? triangle 0 ord (cfg 0 0) = none := by decide +kernel
example : Nat.card {c : NonSink (0 : Fin 3) → ℤ // IsRecurrent triangle 0 c} = 3 := by
  rw [card_recurrent]; decide +kernel
example : fromTree? triangle 0 ord {0, 2} = some (cfg 1 0) := by
  exact (round_trip triangle 0 ord (cfg 1 0) {0, 2}).mp (by decide +kernel)
example : ∀ v : NonSink (0 : Fin 3), decode triangle 0 ord {0, 2} v = cfg 1 0 v := by
  decide +kernel
example : times triangle 0 (cfg 1 0) 2 = 2 ∧ depth triangle 0 {0, 2} 2 = 2 := by decide +kernel
-- A height at the degree threshold is unstable even if the burn exhausts the graph.
example : remaining triangle 0 (cfg 2 1) 3 = ∅ ∧ checkConfig triangle 0 (cfg 2 1) = false := by
  decide +kernel
example : fromTree? triangle 0 ord {0} = none ∧ fromTree? triangle 0 ord univ = none := by
  rw [fromTree?, fromTree?]; decide +kernel

-- Two different edges with exactly the same endpoint pair. Changing only the
-- order at the non-sink swaps the outputs, and the inverse recovers the new rank.
private abbrev banana := graph (fun _ : Fin 2 => false) (fun _ => true) (fun _ => by decide)
private abbrev natural (_ : Bool) : LinearOrder (Fin 2) := inferInstance
private abbrev flipped (v : Bool) : LinearOrder (Fin 2) :=
  if v then inferInstanceAs (LinearOrder (Fin 2)ᵒᵈ) else inferInstance
example : toTree? banana false natural (fun _ => 0) = some {0} ∧
    toTree? banana false natural (fun _ => 1) = some {1} := by decide +kernel
example : toTree? banana false flipped (fun _ => 0) = some {1} ∧
    toTree? banana false flipped (fun _ => 1) = some {0} := by decide +kernel
example : ∀ v : NonSink false, decode banana false natural {1} v = 1 ∧
    decode banana false flipped {1} v = 0 := by decide +kernel
example : checkTree banana false univ = false := by decide +kernel
example : Nat.card {c : NonSink false → ℤ // IsRecurrent banana false c} = 2 := by
  rw [card_recurrent]; decide +kernel

-- At depth 2 the child has one edge to a *later* level, two candidate edges
-- to depth 1 and a shortcut to the sink. Its height is lower bound 1 plus rank 1;
-- the shortcut is earlier than the parent layer and must not participate in that rank.
private def ltEnd : Fin 5 → Fin 4 := ![0, 1, 1, 2, 0]
private def rtEnd : Fin 5 → Fin 4 := ![1, 2, 2, 3, 2]
private abbrev layered := graph ltEnd rtEnd (by decide +kernel)
private abbrev localOrder (_ : Fin 4) : LinearOrder (Fin 5) := inferInstance
private def pile (v : NonSink (0 : Fin 4)) : ℤ := if v.val = 3 then 0 else 2
example : toTree? layered 0 localOrder pile = some {0, 2, 3} := by decide +kernel
example : candidates layered (times layered 0 pile) 1 2 = {1, 2} ∧
    (into layered 2 (high (times layered 0 pile) 2)).card = 1 := by decide +kernel
example : ∀ v : NonSink (0 : Fin 4), decode layered 0 localOrder {0, 2, 3} v = pile v := by
  decide +kernel
example : depth layered 0 {0, 2, 3} 3 = 3 := by decide +kernel

-- Correct cardinality alone does not establish a tree on three vertices: both
-- parallel copies on 0--1 leave vertex 2 isolated.
private abbrev disconnected := graph (fun _ : Fin 2 => (0 : Fin 3)) (fun _ => 1) (by decide +kernel)
example : checkTree disconnected 0 univ = false := by decide +kernel

-- The stalled triangle returns the two non-sinks as a forbidden subconfiguration.
example : IsForbidden triangle 0 (cfg 0 0) univ := by
  have h := residual_forbidden triangle 0 (cfg 0 0) (by decide +kernel)
  have eq : (univ.filter fun v : NonSink (0 : Fin 3) => v.val ∈
      remaining triangle 0 (cfg 0 0) (Fintype.card (Fin 3))) = univ := by decide +kernel
  rwa [eq] at h

-- A sink with no other vertices has one tree and one (empty) configuration.
private abbrev single := graph (fun _ : Fin 0 => ()) (fun _ => ()) (fun e => e.elim0)
example : Nat.card {c : NonSink () → ℤ // IsRecurrent single () c} = 1 := by
  rw [card_recurrent]; decide +kernel
