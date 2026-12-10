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
# The fifteen theorem: escalation certificate, escalator 2 of dimension three

Each certificate entry is a natural number encoding an integer matrix `U` (hexadecimal
digits, offset by `8`) and the index of the next escalator, above those digits; see
`decodeCols` and `decodeIdx`. The entries list, in box order, the columns whose extended Gram
matrix takes no negative value at `witR`. Generated data, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Part 0 of `cert3_2`. -/
def cert3_2_0 : List ℕ :=
  [0x9F7888878888788887, 0x9E9888878888788887, 0x977988878888788887, 0x929788878888788887,
    0x8D9788878888788887, 0x287988887896888887, 0x9D9888878888788887, 0x9C9888878888788887,
    0x947998878888788887, 0x9B9788878888788887, 0x899788878888788887, 0x8679987A8896788887,
    0x9A9878878888788887, 0x969878878888788887, 0x917998878888788887, 0x999778878888788887,
    0x4C8788977888788887, 0x8B9878878888788887, 0x8A9878878888788887, 0x8979A8878888788887,
    0x888788977888788887, 0x97789768A5588887, 0x298788887898688887, 0x288788887898688887,
    0x78878986897688887, 0x989887878888788887, 0x979887878888788887, 0x967989878888788887,
    0x8F9787878888788887, 0x4D9787878888788887, 0x78878978788879687, 0x959887878888788887,
    0x949887878888788887, 0x937999878888788887, 0x8B9787878888788887, 0x399787878888788887,
    0x888796879677A576, 0x929877878888788887, 0x919877878888788887, 0x8E7999878888788887,
    0x4E9777878888788887, 0x288788887897778887, 0x909877878888788887, 0x899877878888788887,
    0x3979A9878888788887, 0x878788889897678887, 0xA8788887888879867, 0x78878976788879867,
    0x8F9886878888788887, 0x8E9886878888788887, 0x8D798A878888788887, 0x8C8788978688788887,
    0x78878968688879786, 0x8B9886878888788887, 0x8A9886878888788887, 0x89799A878888788887,
    0x888788978688788887, 0x888797869776A574, 0x4E9876878888788887, 0x4D9876878888788887,
    0x4C8988977688788887, 0xA8788887888879776, 0x878788889898668887, 0x868788889898668887]

/-- Part 1 of `cert3_2`. -/
def cert3_2_1 : List ℕ :=
  [0x888797769766A754, 0xA8788887888879885, 0x78878978588879885, 0x28788888798859875,
    0x888798859875A772]

/-- Certificate of escalator 2 of dimension 3. -/
def cert3_2 : List ℕ :=
  cert3_2_0
    ++ cert3_2_1

theorem checkEsc_3_2 :
    checkEsc 3 (escalators3.getD 2 []) (truants3.getD 2 0) (boxLower3.getD 2 [])
      (boxBounds3.getD 2 []) cert3_2 escalators4 = true := by
  decide +kernel

end MathlibExt.NumberTheory.FifteenTheorem
