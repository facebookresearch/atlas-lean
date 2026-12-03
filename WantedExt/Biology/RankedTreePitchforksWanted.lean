/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreePitchforks
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The joint cherry–pitchfork recurrence

For `m` internal ranks there are `m + 1` leaves. With `P_m` the unweighted shape enumerator,
Disanto and Wiehe's fixed-size exponential term is `Y_m(x,v,z) = z^m P_m(x,v) / m!`.
Proposition 3 integrates in `z` with zero constant term. Removing the common factor
`z^(m+1)/(m+1)!` gives the two-variable polynomial recurrence below: the terms `xY_m` and
`xz ∂Y_m/∂z` contribute `x P_m` and `mx P_m`, respectively.

Source: Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under
the coalescent model*, §3.2, [arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3), pp. 14–15.
-/

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

namespace WantedExt.Biology.RankedTreePitchforksWanted

/-- **Pitchfork recursion** (Proposition 3), in the unweighted numerator basis. The initial
polynomial is `P_1 = x`; here `x` marks cherries and `v` marks pitchforks. -/
public theorem_wanted jointPolynomial_succ (m : ℕ) (hm : 0 < m) :
    let x : MvPolynomial Bool ℚ := MvPolynomial.X false
    let v : MvPolynomial Bool ℚ := MvPolynomial.X true
    let P := jointPolynomial m
    jointPolynomial (m + 1) = (v + x) * (1 - v) * MvPolynomial.pderiv true P +
      (m + 1 : ℕ) • (x * P) + x * (v - 2 * x) * MvPolynomial.pderiv false P

/-- **Joint law** (Proposition 4(ii)). Each shape in the coefficient has `k` cherries and
therefore the same mass `2^(m-k)/m!`. Equivalently extract the coefficient of `x^k v^j` in
`Y_m(x/2,v,2)`. The conditional law given `k` cherries divides this joint probability by the
cherry mass, only when the latter is positive. This is a fixed-size recursion, not an
all-sizes closed form. -/
public theorem_wanted randomJoining_joint_eq_coeff (m k j : ℕ) (hm : 0 < m) :
    ((randomJoining (m + 1)) {h : RankedHistory (m + 1) |
      h.cherries = k ∧ h.pitchforks = j}).toReal =
        (((jointPolynomial m).coeff (markDegrees k j) : ℚ) : ℝ) *
          (2 : ℝ) ^ (m - k) / m.factorial

end WantedExt.Biology.RankedTreePitchforksWanted
