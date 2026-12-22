/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ThirdTipPruningChargeKernel
public meta import CSLibExt.Computability.Languages.ThirdTipPruningChargeKernel

import Mathlib.Tactic
open ThirdTip Finset
private def leftT : ThirdTip.Tree (Fin 4) := .fork (.tip 0) (.tip 1)
private def rightT : ThirdTip.Tree (Fin 4) := .fork (.tip 2) (.tip 3)
private def delta (i : Fin 4) : ℚ := if i.val<2 then -1 else 1
-- Opposite shifts really are invisible on a balanced four-tip tree.
example : ∀ i ∈ tips (.fork leftT rightT),∀ j ∈ tips (.fork leftT rightT),i≠j →
    (∑ k ∈ joinTips i j (.fork leftT rightT),delta k)=delta i+delta j := by
  have h : named (.fork leftT rightT) := by norm_num [leftT,rightT,named,tips,Finset.disjoint_left]
  apply (kernel leftT rightT delta h).2
  refine ⟨-1,1,?_,?_,?_,?_,?_⟩ <;> norm_num [leftT,rightT,tips,delta]
