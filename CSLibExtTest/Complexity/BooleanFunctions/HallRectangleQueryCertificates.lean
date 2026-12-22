/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.HallRectangleQueryCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.HallRectangleQueryCertificates

open HallQueries Finset
private def Z : Finset (Fin 3 × Fin 3) := ({0,1} : Finset (Fin 3)) ×ˢ {1,2}
#guard Z.card == 4
example : ¬Matches Zᶜ := by unfold Matches; decide
example : Matches (Z.erase (0,1))ᶜ := by unfold Matches; decide
example : Matches (Z.erase (1,2))ᶜ := by unfold Matches; decide
