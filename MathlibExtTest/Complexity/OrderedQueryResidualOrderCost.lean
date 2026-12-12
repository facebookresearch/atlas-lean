/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OrderedQueryResidualOrderCost
public meta import MathlibExt.Complexity.OrderedQueryResidualOrderCost

open ResidualOrder
private def f (x : Bool → Bool) := x false && x true
#guard width f ∅ == 1
#guard width f {false} == 2
#guard best f 2 ∅ Finset.univ == 5
private def mux (x : Fin 3 → Bool) := if x 0 then x 1 else x 2
#guard cost mux ∅ [0,1,2] == 8
#guard cost mux ∅ [1,2,0] == 9
#guard best mux 3 ∅ Finset.univ == 8
