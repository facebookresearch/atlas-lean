/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CellularAutomaton
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace Cslib.CellularAutomatonWanted

open Cslib.Computability Cslib.Computability.CellularAutomaton

/-- **Topology of cellular automata.** For a finite discrete state set $S$ in dimension $d$,
the configuration space $S^{\mathbb Z^d}$ with the product topology is compact. The global
transition map of every cellular automaton on this space is continuous and commutes with each
coordinate shift.

Source: J. Kari, [*Cellular
Automata*](https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2026/02/fullnotes.pdf),
Spring 2026, §1.7, Proposition 3, and §5.2, Corollaries 75–76, for translation equivariance,
compactness of the configuration space, and continuity of the global transition map. Kari
assumes positive dimension (§1.3); the Lean theorem also covers dimension zero. -/
theorem cellularAutomaton_topology_wanted {d : ℕ} {S : Type*}
    [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (A : CellularAutomaton d S) :
    CompactSpace (Configuration d S) ∧
      Continuous A.globalTrans ∧
      (∀ i : Fin d,
        A.globalTrans ∘ (CellularAutomaton.shift d S i).globalTrans =
          (CellularAutomaton.shift d S i).globalTrans ∘ A.globalTrans) := by
  refine ⟨inferInstance, continuous_pi fun x => ?_, fun i => ?_⟩
  · exact (continuous_of_discreteTopology (f := A.localRule)).comp
      (continuous_pi fun j => continuous_apply (x + A.offsets j))
  · funext c x
    change A.localRule (fun j => c (x + A.offsets j + Pi.single i 1)) =
      A.localRule (fun j => c (x + Pi.single i 1 + A.offsets j))
    simp only [add_right_comm]

end Cslib.CellularAutomatonWanted
