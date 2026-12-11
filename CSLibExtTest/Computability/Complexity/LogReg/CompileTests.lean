/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Compile

/-! Checks for the machine combinators and the compiler of core programs. -/

namespace Cslib.Complexity.LogReg

#print axioms TM.Runs.seq
#print axioms TM.Runs.ite_true
#print axioms TM.Runs.while_true
#print axioms TM.runs_extendTapes
#print axioms Core.Exec.runs

end Cslib.Complexity.LogReg
