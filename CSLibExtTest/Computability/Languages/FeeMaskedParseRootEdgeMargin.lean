/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.FeeMaskedParseRootEdgeMargin
public meta import CSLibExt.Computability.Languages.FeeMaskedParseRootEdgeMargin

import Mathlib.Tactic
open RootFee
example : bill (fun i : Fin 3 => decide (i=0)) (fun _ => (2:ℚ)) 0 1=5 := by norm_num [bill]
private def a (i : Fin 5) := decide (i.val<2)
private def b (i : Fin 5) := decide (2 ≤ i.val ∧ i.val < 4)
example (e : ℚ) : (∃ f g : Fin 5 → ℚ, ∀ i j, i≠j → |bill a f i j-bill b g i j|≤e) ↔ 2/3≤e := by
  simpa using margin a b (by decide) 0 2 4 (by decide) (by decide) (by decide) (by decide)
    true true (by decide) (by decide) e
