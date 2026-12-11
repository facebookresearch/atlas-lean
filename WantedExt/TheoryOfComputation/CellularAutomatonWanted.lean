/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Topology of cellular automata on ℤ^d
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.CellularAutomaton
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order

@[expose] public section

namespace Cslib.CellularAutomatonWanted

open Cslib.Computability Cslib.Computability.CellularAutomaton

/-!
# Topology of cellular automata on `ℤ^d`

For the cellular automata of `CSLibExt.Computability.Machines.CellularAutomaton`, the
configuration space `S^(ℤ^d)` with the product of the discrete topologies on a finite state
set `S` is compact, and every global transition function is continuous and commutes with the
shifts.
-/

/-- **Topology of cellular automata.** For a finite state set `S`, the
configuration space `S^(ℤ^d)`, with the product of the discrete topologies, is
compact; every global transition function is continuous and commutes with the
shifts.

Source: J. Kari, "Theory of cellular automata: a survey", _Theoretical
Computer Science_ 334(1–3):3–33, 2005, Sections 2.1, 2.3, 2.4, 2.7 and 3. -/
public theorem_wanted cellularAutomaton_topology_wanted {d : ℕ} {S : Type*}
    [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (A : CellularAutomaton d S) :
    CompactSpace (Configuration d S) ∧
      Continuous A.globalTrans ∧
      (∀ i : Fin d,
        A.globalTrans ∘ (CellularAutomaton.shift d S i).globalTrans =
          (CellularAutomaton.shift d S i).globalTrans ∘ A.globalTrans)

end Cslib.CellularAutomatonWanted
