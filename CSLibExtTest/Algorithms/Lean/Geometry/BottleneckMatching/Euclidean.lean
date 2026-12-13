/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Euclidean
meta import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Euclidean
import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Linarith

/-! An essential diagonal, a crossing relaxation, and the distinction from minimum total length. -/

namespace Cslib.Algorithms.Lean.BottleneckMatching.TestsEuclidean

private def check : IO Unit := do
  let q : Array (ℚ × ℚ) := #[(-11,13),(3,15),(12,-4),(-15,-11)]
  unless polygon q == some (592,[(0,3),(1,2)]) && (polygon q.reverse).map Prod.fst == some 592 do
    throw (IO.userError "minimax is not minimum total length")
  let h : Array (ℚ × ℚ) := #[(2,9),(3,5),(20,3),(39,39),(39,40),(33,40)]
  unless polygon h == some (1538,[(0,1),(2,5),(3,4)]) do throw (IO.userError "essential diagonal")
  let p : Array (ℚ × ℚ) := #[(23,4),(40,37),(40,38),(38,40),(15,40),(7,38)]
  unless (polygon p).map Prod.fst == some 1378 && max (squared p 0 4)
      (max (squared p 1 2) (squared p 3 5)) == 1360 do throw (IO.userError "crossing relaxation")
  unless polygon #[] == some (0,[]) && polygon #[(0,0),(1/2,1/3)] == some (13/36,[(0,1)]) &&
      (polygon #[(0,0),(1,0),(1,1)]).isNone && (polygon #[(0,0),(0,0)]).isNone &&
      (polygon #[(0,0),(1,0),(2,0),(0,1)]).isNone &&
      (polygon #[(0,0),(1,1),(1,0),(0,1)]).isNone do throw (IO.userError "boundary validation")
#eval check

example : Real.sqrt 200 + Real.sqrt 778 < Real.sqrt 592 + Real.sqrt 442 := by
  have a : Real.sqrt 200 < 15 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 778 < 28 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have c : 24 < Real.sqrt 592 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have d : 21 < Real.sqrt 442 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end Cslib.Algorithms.Lean.BottleneckMatching.TestsEuclidean
