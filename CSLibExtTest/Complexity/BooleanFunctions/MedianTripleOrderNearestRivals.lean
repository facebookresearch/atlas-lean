/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.MedianTripleOrderNearestRivals
public meta import CSLibExt.Complexity.BooleanFunctions.MedianTripleOrderNearestRivals

open MedianAudit
example : middle (Equiv.refl (Fin 5)) 0 1 2 ∧ ¬middle (Equiv.swap (0:Fin 5) 1) 0 1 2 := by
  unfold middle; decide
