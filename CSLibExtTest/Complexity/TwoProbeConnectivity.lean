/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.TwoProbeConnectivity

open Cslib.Algorithms.Lean.CellProbe Finset
open scoped BigOperators

-- One vertex needs a zero-bit label. Repeated probes are still counted in the static model.
open scoped Classical in
example : Nonempty (staticCellProbeStructure (SimpleGraph (Fin 1)) (Fin 1 × Fin 1) Bool
    (fun p => decide (p.1.Reachable p.2.1 p.2.2)) 1 0 2) := by
  simpa using connectivity_two_probes 1
