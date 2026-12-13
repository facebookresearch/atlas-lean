/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TieCensoredRecheckLottery
import Mathlib.Tactic

-- Reader pools with yes:no ticket counts 4:1 and 1:1, or 8:1 and 2:1.
-- In the first pool only half of the negative ties are logged; in the
-- second only half of the positive ties are logged. The retained tables
-- are proportional, but the two repeat errors pull in opposite directions.
private def kept (r s : ℚ) (negative positive : ℚ) :=
  (negative,s,r,r*s*positive)
private def repeatBias (r s : ℚ) (z : ℚ) :=
  2*(z*r/(1+r)+(1-z)/(1+s))-1

example :
    let L := kept 4 1 (1/2) 1; let U := kept 8 2 1 (1/2)
    let z := (15/77:ℚ)
    (2*L.1,2*L.2.1,2*L.2.2.1,2*L.2.2.2)=U ∧
      0<repeatBias 4 1 z ∧ repeatBias 4 1 z= -repeatBias 8 2 z ∧
        repeatBias 4 1 z < |repeatBias 8 2 0| ∧ repeatBias 4 1 z < |repeatBias 4 1 (1/2)| := by
  norm_num [kept,repeatBias]
