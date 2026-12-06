/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.InclExclLikeSumBounds
public import MathlibExt.NumberTheory.InclExclLikeSumRelations
public import MathlibExt.NumberTheory.TverbergSumPeriodic
public import MathlibExt.Algebra.Order.Floor.HalfShift
public import MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds
public import MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumCeilBounds
public import MathlibExt.NumberTheory.CeilingHermiteIdentityInclExclLikeSumFloorExtrema

/-!
# Inclusion-exclusion-like sums with floor, ceiling and nearest-integer functions (statements)

Mathlib proves Hermite's identity for the floor function as `Int.sum_floor_add_div`
(`∑_{0 ≤ i < n} ⌊x + i/n⌋ = ⌊n x⌋`). The ceiling analogue uses the shifted range `1 ≤ k ≤ n`.
This file states the sharp bounds of Onphaeng, Khemaratchatakumthorn and Pongsriiam for the sums
`g^(F)`, `f^(F)` and the partial sums `S^(F)`, `T^(F)` of Jacobsthal and Tverberg type,
where `F` is one of `⌊·⌋` (`j = 1`), `⌈·⌉` (`j = 2`),
`r⁺(x) = ⌊x + 1/2⌋` (`j = 3`, Mathlib's `round`, see `round_eq`) and
`r⁻(x) = ⌈x - 1/2⌉` (`j = 4`). The sharp bounds for `f^(r⁺)`, `tverbergSum_round_bounds`, are
proved in `MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds`, and the extrema
of `g^(⌊·⌋)`, `inclExclLikeSum_floor_extrema`, are proved in
`MathlibExt.NumberTheory.CeilingHermiteIdentityInclExclLikeSumFloorExtrema`.

Conventions: the multiset `C = {a_1, …, a_ℓ}` is a tuple `a : Fin ℓ → ℤ`; the modulus `m` is a
natural number, and at `m = 0` Lean's `x / 0 = 0` makes every term `F 0 = 0`, so statements whose
value is then trivially correct carry no positivity hypothesis on `m`. The partial sums are written
inline: `S^(F)(C, m, K) = ∑ k ∈ Finset.range (K + 1), tverbergSum F a m k` and
`T^(F)(C, m, K) = ∑ k ∈ Finset.Icc 1 K, tverbergSum F a m k`. `⌊m/2⌋` is the natural-number
quotient `m / 2`.
-/

namespace MetaMathlibExt

@[expose] public section


end

end MetaMathlibExt
