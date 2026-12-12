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
# The fifteen theorem: escalation certificate, escalator 3 of dimension three

Each certificate entry is a natural number encoding an integer matrix `U` (hexadecimal
digits, offset by `8`) and the index of the next escalator, above those digits; see
`decodeCols` and `decodeIdx`. The entries list, in box order, the columns whose extended Gram
matrix takes no negative value at `witR`. Generated data, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Certificate of escalator 3 of dimension 3. -/
def cert3_3 : List ℕ :=
  [0x67888878888788887, 0x59788878888788887, 0x29688878888788887, 0x59878878888788887,
    0x49778878888788887, 0x19678878888788887, 0x29868878888788887, 0x19768878888788887,
    0x59887878888788887, 0x49787878888788887, 0x19687878888788887, 0x49877878888788887,
    0x39777878888788887, 0x8788887888879677, 0x19867878888788887, 0x8788887888879767,
    0x29886878888788887, 0x19786878888788887, 0x19876878888788887, 0x8788887888879776]

theorem checkEsc_3_3 :
    checkEsc 3 (escalators3.getD 3 []) (truants3.getD 3 0) (boxLower3.getD 3 [])
      (boxBounds3.getD 3 []) cert3_3 escalators4 = true := by
  decide +kernel

end MathlibExt.NumberTheory.FifteenTheorem
