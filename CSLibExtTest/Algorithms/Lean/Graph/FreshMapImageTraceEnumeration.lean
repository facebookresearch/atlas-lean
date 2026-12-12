/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.FreshMapImageTraceEnumeration
public meta import CSLibExt.Algorithms.Lean.Graph.FreshMapImageTraceEnumeration

open MapTrace
#guard fiber ({0,1} : Finset (Fin 3)) {0,2} == 6
#guard fiber ({0,1} : Finset (Fin 3)) {1} == 3
#guard fiber (∅ : Finset (Fin 3)) ∅ == 27
private def W (i : Nat) : Finset (Fin 3) := if i=0 then {0,1} else if i=1 then {0,2} else {1}
#guard (Finset.univ.filter (fun g : Fin 2 → Fin 3 → Fin 3 =>
  ∀ i : Fin 2,(W i).image (g i)=W (i.val+1))).card == 18
