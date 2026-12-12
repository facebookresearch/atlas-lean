/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.CellularAutomatonTopology

open Cslib.Computability Cslib.Computability.CellularAutomaton Cslib.CellularAutomatonWanted

-- A zero-dimensional lattice has one site and no coordinate shifts.
example (A : CellularAutomaton 0 Bool) : Continuous A.globalTrans :=
  (cellularAutomaton_topology_wanted A).2.1

-- In two dimensions a shift in one coordinate commutes with a shift in the other.
example :
    (shift 2 Bool 0).globalTrans ∘ (shift 2 Bool 1).globalTrans =
      (shift 2 Bool 1).globalTrans ∘ (shift 2 Bool 0).globalTrans :=
  (cellularAutomaton_topology_wanted (shift 2 Bool 0)).2.2 1
