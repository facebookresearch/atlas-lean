/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModSix
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Tests of the congruences modulo six for three-regular cubic partitions

Both progressions are instantiated at the inert prime five, with positive exponent and index.

## References

* Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
  Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 7, eq. (46)
  and the unnumbered congruence after it.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModSix

example : regularCubicOverlinedCount 3 233 ≡
    2 * coeff 1 (qEulerProduct 1 * qEulerProduct 3) [ZMOD 6] := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (regularCubicOverlinedCount_three_prime_mod_six 5 (by decide) (by norm_num) 1).1 1
  convert h using 1

example : regularCubicOverlinedCount 3 6833 ≡ 0 [ZMOD 6] := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (regularCubicOverlinedCount_three_prime_mod_six 5 (by decide) (by norm_num) 1).2
    1 1 (by decide) (by decide)
  convert h using 1

end RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModSix
end MathlibExtTest.Combinatorics.Enumerative.Partition
