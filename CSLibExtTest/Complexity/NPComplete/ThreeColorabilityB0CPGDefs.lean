/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityB0CPGDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityB0CPG

/-- A grid point is embedded coordinatewise. -/
example : gridPoint (1, 2) = ((1 : ℝ), (2 : ℝ)) := by
  simp [gridPoint]

/-- The empty graph on no vertices has the empty representation. -/
example : IsB0CPG (⊥ : SimpleGraph (Fin 0)) :=
  ⟨Fin.elim0, Fin.elim0, fun v => v.elim0, fun u => u.elim0, fun u => u.elim0⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityB0CPG
