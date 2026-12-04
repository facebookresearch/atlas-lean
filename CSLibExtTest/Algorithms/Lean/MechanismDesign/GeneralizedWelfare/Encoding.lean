/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

/-! # Tests for the self-delimiting codes -/

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

/-- `-3 / 2` as `((0, 11), 01)` little-endian. -/
def q : BQ := (([], [true, true]), [false, true])

#guard encBits [true, false] == [false, true, false, false, true, true]
#guard (decBitsT (encBits [true, false] ++ [true])).ret == some ([true, false], [true])
#guard (decBitsT (encBits [true, false] ++ [true])).time == 3
#guard (decBitsT [true, false, true]).ret == none
#guard (decQT (encQ q ++ [false])).ret == some (q, [false])
-- a zero denominator is rejected
#guard (decQT (encQ (([true], []), [false, false]))).ret == none
#guard (decQT (encQ (([true], []), []))).ret == none
#guard (decQsT 2 (encQs [q, q])).ret == some ([q, q], [])
-- fewer entries than declared
#guard (decQsT 3 (encQs [q, q])).ret == none
#guard (decRowsT 2 1 (encRows [[q], [q]])).ret == some ([[q], [q]], [])
#guard (decUnaryT (encUnary 3 ++ [true])).ret == some (3, [true])
#guard (encQ q).length == 2 * bitsQ q + 4

example (rest : List Bool) : (decQT (encQ q ++ rest)).ret = some (q, rest) :=
  decQT_enc q (by unfold Pos; decide) rest

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
