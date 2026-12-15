/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.NPHardInBPP
import CSLibExt.Complexity.KeyTheorems.PHCollapse

open Cslib.Complexity Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- A reduction can shorten arbitrarily long inputs: the target is always queried at length zero.
example {K : DecisionProblem} (hK : K ∈ BPP) : (fun _ : List Bool => K []) ∈ BPP :=
  PolyManyOneRed.mem_bpp ⟨fun _ => [], polyConst [], fun _ => rfl⟩ hK

-- NP-hardness suffices; membership of K in NP is not needed.
example {L K : DecisionProblem} (hL : L ∈ NP) (hK : NPHard K) (hb : K ∈ BPP) : L ∈ BPP :=
  hK.np_subset_bpp hb hL
