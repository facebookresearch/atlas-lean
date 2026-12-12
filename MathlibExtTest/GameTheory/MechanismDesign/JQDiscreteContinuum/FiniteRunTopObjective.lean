/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunObjective
import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunTopObjective

/-! # Axiom checks for ordered hybrid pass monotonicity and finite-run objective bounds

Guards with `#guard_msgs` that the main theorems across `OrderedHybridObjective`,
`OrderedPassQuantiles`, `FiniteRunObjective`, `TopOrderedObjective`, and `FiniteRunTopObjective`
depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunTopObjective

open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.orderedHybridObjective_le_after_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orderedHybridObjective_le_after_pass

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.orderedPass_quantile_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orderedPass_quantile_inputs

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.subroutine_terminal_objective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subroutine_terminal_objective

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.orderedHybridObjective_le_after_top_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orderedHybridObjective_le_after_top_pass

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.nextStateT_objective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nextStateT_objective

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.subroutine_terminal_objectiveT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subroutine_terminal_objectiveT

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunTopObjective
