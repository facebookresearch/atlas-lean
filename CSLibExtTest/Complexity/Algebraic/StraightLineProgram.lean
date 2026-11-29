/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StraightLineProgram

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic

@[expose] public section

namespace StraightLineProgram

#check @length_eq_mulCount_add_addSubCount
#check @time_run
#check @size_contextCircuit
#check @evaluate_contextCircuit
#check @size_toCircuit
#check @evaluate_toCircuit
#check @size_toCircuit_eq_time_run

end StraightLineProgram

end

end Cslib.Complexity.Algebraic
