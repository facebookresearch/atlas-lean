/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.EndpointMapMultigraph.TutteGroupFlows

open EndpointMapMultigraph.ModularFlow Finset Polynomial

-- Three parallel edges 0 → 1, a loop at 1, and an isolated vertex 2.
private abbrev t (e : Fin 4) : Fin 3 := if e = 3 then 1 else 0
private abbrev h (_ : Fin 4) : Fin 3 := 1
private def r (S : Finset (Fin 4)) : ℕ := (S.erase 3).card - 1 + if 3 ∈ S then 1 else 0
private theorem rankOK : rankCheck t h r = true := by decide +kernel
example : rankCheck t h (fun _ => 0) = false := by decide +kernel
example : count (ZMod 4) t h = 18 ∧ count (ZMod 2 × ZMod 2) t h = 18 ∧
    count (ZMod 3) t h = 4 ∧ count (ZMod 2) t h = 0 := by decide +kernel
example : (polynomial t h).coeff 0 = -2 ∧ (polynomial t h).coeff 1 = 5 ∧
    (polynomial t h).coeff 2 = -4 ∧ (polynomial t h).coeff 3 = 1 := by
  simp only [coefficient t h rankOK]; decide +kernel
example (k : ℕ) (hk : 3 < k) : (polynomial t h).coeff k = 0 := by
  rw [coefficient t h rankOK]; apply sum_eq_zero; intro S _
  have bound : ∀ T : Finset (Fin 4), r T ≤ 3 := by decide +kernel
  simp [show k ≠ r S by have := bound S; omega]

-- Reversing a single nonloop preserves the entire polynomial, not just the count at four.
private abbrev t' (e : Fin 4) := if e = 1 then h e else t e
private abbrev h' (e : Fin 4) := if e = 1 then t e else h e
example : polynomial t h = polynomial t' h' := by apply reorient; decide +revert +kernel

-- The nonloop 1 → 2 is a bridge, even though a loop and a parallel pair are present.
private abbrev tb (e : Fin 4) : Fin 3 := if e.val < 2 then 0 else 1
private abbrev hb (e : Fin 4) : Fin 3 := if e = 2 then 2 else 1
example : count (ZMod 4) tb hb = 0 := by decide +kernel
-- With all nonloop labels zero the loop remains free, independently of isolated vertices.
example : rankOn t h {3} = 1 := by rw [← (rankCheck_spec _ _ _).mp rankOK]; decide +kernel
example : count (ZMod 1) (fun e : Fin 0 => Fin.elim0 e : Fin 0 → Fin 0)
    (fun e : Fin 0 => Fin.elim0 e) = 1 := by decide +kernel

-- Deleting the bridge isolates vertex 2, so this is the zero polynomial for every order.
example : polynomial tb hb = 0 := by
  apply (zero_iff_bridge tb hb).mpr; refine ⟨2, ?_⟩
  apply SimpleGraph.not_reachable_of_neighborSet_right_eq_empty (by decide)
  apply Set.eq_empty_of_forall_notMem; intro v
  rw [SimpleGraph.mem_neighborSet, EndpointMapMultigraph.underlyingGraph_adj]
  decide +revert +kernel

-- Reuse the original loopless orientation type on three parallel edges.
private def dipole : SimpleGraph.EdgeIndexedMultigraph (Fin 2) (Fin 3) :=
  ⟨fun _ => s(0, 1), by decide +revert +kernel⟩
private def orient : dipole.EdgeOrientation := ⟨fun _ => 0, fun _ => 1, fun _ => rfl⟩
example : Nat.card {f : Fin 3 → ZMod 4 // orient.IsNowhereZeroFlow f} = 6 := by
  have a := orientation_count (A := ZMod 4) orient
  rw [← count_spec] at a
  have six : count (ZMod 4) orient.tail orient.head = 6 := by decide +kernel
  rw [six] at a; exact_mod_cast a.symm
