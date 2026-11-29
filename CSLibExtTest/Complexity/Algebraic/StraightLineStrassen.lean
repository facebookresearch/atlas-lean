/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StraightLineStrassen

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic

@[expose] public section

namespace StraightLineProgram

#check @strassenProgram
#check @length_strassenProgram
#check @mulCount_strassenProgram
#check @addSubCount_strassenProgram
#check @run_strassenProgram
#check @time_run_strassenProgram
#check @size_toCircuit_strassenProgram
#check @evaluate_toCircuit_strassenProgram
#check @isMatrixMultiplication_toCircuit_strassenProgram
#check @fromBlocks_run_strassenProgram

end StraightLineProgram

end

end Cslib.Complexity.Algebraic
