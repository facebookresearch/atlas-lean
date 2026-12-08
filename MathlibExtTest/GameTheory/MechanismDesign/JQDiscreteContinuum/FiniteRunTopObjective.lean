/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunObjective
import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunTopObjective

/-! # Tests for ordered hybrid pass monotonicity and finite-run objective bounds

Verifies standard axioms on the main ordered-pass and finite-run objective theorems across
`OrderedHybridObjective`, `OrderedPassQuantiles`, `FiniteRunObjective`, `TopOrderedObjective`,
and `FiniteRunTopObjective`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunTopObjective

#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.nextStateT_objective
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.subroutine_terminal_objectiveT

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunTopObjective
