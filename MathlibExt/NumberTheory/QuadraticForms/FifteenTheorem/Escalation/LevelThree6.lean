/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Compute
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.Tree

/-!
# The fifteen theorem: escalation certificate, escalator 6 of dimension three

Each certificate entry is a natural number encoding an integer matrix `U` (hexadecimal
digits, offset by `8`) and the index of the next escalator, above those digits; see
`decodeCols` and `decodeIdx`. The entries list, in box order, the columns whose extended Gram
matrix takes no negative value at `witR`. Generated data, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Certificate of escalator 6 of dimension 3. -/
def cert3_6 : List ℕ :=
  [0x367888878888788887, 0x359888887887888887, 0x339788878888788887, 0x289788887887888887,
    0x359888878888788887, 0x349888878888788887, 0x329788878888788887, 0x279788878888788887,
    0x339878878888788887, 0x329878887887888887, 0x299778878888788887, 0x18878977896788887,
    0x289878878888788887, 0x279878878888788887, 0x18788977897688887, 0x319887878888788887,
    0x309887887887888887, 0x2E9787878888788887, 0x2B8878898896878887, 0x309887878888788887,
    0x2F9887878888788887, 0x2D9787878888788887, 0x2A8898898896778887, 0x2E9877878888788887,
    0x2D9877887887888887, 0x2C8788887897778887, 0x2B8788889898678887, 0x2A8898898897678887,
    0x299886878888788887, 0x289886887887888887, 0x78788887888879786, 0x289886878888788887,
    0x279886878888788887, 0x18788888797869776, 0x78788887888879876, 0x18878888798769776]

theorem checkEsc_3_6 :
    checkEsc 3 (escalators3.getD 6 []) (truants3.getD 6 0) (boxLower3.getD 6 [])
      (boxBounds3.getD 6 []) cert3_6 escalators4 = true := by
  decide +kernel

end MathlibExt.NumberTheory.FifteenTheorem
