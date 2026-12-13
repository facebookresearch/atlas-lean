/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.FixedPanelSignProductPedestal
public meta import CSLibExt.Algorithms.Lean.Probability.FixedPanelSignProductPedestal

import Mathlib.Tactic
open PanelBase Finset
example : signal 2 4 (fun i : Fin 4 => (1:ℚ)/(i.val+1)) {1,3} = 5/2 := by
  norm_num [signal]
example : ∃ (F V : ℚ), F≠0 ∧ 0<V ∧ V<1 ∧ ∀ S : Finset (Fin 4), S.card=2 →
    signal 0 1 (fun i => if i=0 then 3/4 else 1/4) S=
      signal F 2 (fun i => if i=0 then V else 1/4) S :=
  exception 0 1 (1/4) (3/4) 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
