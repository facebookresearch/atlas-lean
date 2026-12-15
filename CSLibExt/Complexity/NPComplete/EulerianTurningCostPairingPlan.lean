/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostApexPairing

/-!
# An endpoint pairing that joins all of the body paths

The paths outside the apex determine a complete pairing of the apex input wires. Transport
that pairing to the ordinary adjacent pairs. The shifted adjacent pairs then give a second
pairing whose union with the first is connected. Transport it back to prescribe the apex
routing. The proof uses matching choices, not a search for an Eulerian circuit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph

/-- For any complete pairing on a nonempty even number of endpoints, there is a second complete
pairing so that the graph of the two pairings is connected. This is the alternating-order form
of joining all the body paths into one circuit. -/
theorem exists_joining_pairing {n : ℕ} (hn : 0 < n) (body : Equiv.Perm (Fin (2 * n)))
    (hi : Function.Involutive body) (hne : ∀ i, body i ≠ i) :
    ∃ join : Equiv.Perm (Fin (2 * n)), ∃ hj : Function.Involutive join,
      ∃ hjne : ∀ i, join i ≠ i, (twoPairGraph body join hi hj hne hjne).Connected := by
  let standard : Equiv.Perm (Fin (2 * n)) :=
    ⟨apexMate false, apexMate false, apexMate_involutive n false, apexMate_involutive n false⟩
  let shifted : Equiv.Perm (Fin (2 * n)) :=
    ⟨apexMate true, apexMate true, apexMate_involutive n true, apexMate_involutive n true⟩
  obtain ⟨moves, -, hroute⟩ := exists_pairing_route_switchSchedule body standard hi
    (apexMate_involutive n false) hne (apexMate_ne_self false)
  let σ : Equiv.Perm (Fin (2 * n)) := (moves.map fun p => Equiv.swap p.1 p.2).prod
  have hbody (i : Fin (2 * n)) : σ (body i) = apexMate false (σ i) := hroute i
  let join := σ.trans (shifted.trans σ.symm)
  have hjoin (i : Fin (2 * n)) : σ (join i) = apexMate true (σ i) :=
    σ.apply_symm_apply (shifted (σ i))
  have hji : Function.Involutive join := by
    intro i
    apply σ.injective
    rw [hjoin, hjoin, apexMate_involutive n true]
  have hjne (i : Fin (2 * n)) : join i ≠ i := by
    intro h
    exact apexMate_ne_self true (σ i) ((hjoin i).symm.trans (congrArg σ h))
  refine ⟨join, hji, hjne, ?_⟩
  let standardGraph := twoPairGraph (apexMate (n := n) false) (apexMate true)
    (apexMate_involutive n false) (apexMate_involutive n true)
    (apexMate_ne_self false) (apexMate_ne_self true)
  let joinedGraph := twoPairGraph body join hi hji hne hjne
  let back : standardGraph →g joinedGraph := ⟨σ.symm, by
    intro i j h
    change body (σ.symm i) = σ.symm j ∨ join (σ.symm i) = σ.symm j
    change apexMate false i = j ∨ apexMate true i = j at h
    rcases h with h | h
    · left
      apply σ.injective
      rw [hbody, σ.apply_symm_apply, σ.apply_symm_apply]
      exact h
    · right
      apply σ.injective
      rw [hjoin, σ.apply_symm_apply, σ.apply_symm_apply]
      exact h⟩
  have hc : standardGraph.Connected := apexMate_twoPairGraph_connected hn
  obtain ⟨root, hp⟩ := (connected_iff_exists_forall_reachable standardGraph).mp hc
  refine (connected_iff_exists_forall_reachable joinedGraph).mpr ⟨σ.symm root, fun i => ?_⟩
  have hreach := (hp (σ i)).map back
  change joinedGraph.Reachable (σ.symm root) (σ.symm (σ i)) at hreach
  rwa [σ.symm_apply_apply] at hreach

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
