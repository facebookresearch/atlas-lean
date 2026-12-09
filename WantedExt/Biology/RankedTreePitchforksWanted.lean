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

/-- **Joint cherry–pitchfork recurrence** (Disanto and Wiehe, Proposition 3). For $m\ge 1$,
let $P_m(x,v)$ count unordered ranked shapes on $m+1$ leaves, once per shape, with $x$ marking
cherries and $v$ pitchforks. In the rational polynomial ring in $x$ and $v$, the recurrence is

$$
P_{m+1}=(v+x)(1-v)\,\partial_v P_m+(m+1)xP_m+x(v-2x)\,\partial_x P_m.
$$

The initial polynomial is $P_1=x$. The index $m$ counts internal ranks, not leaves. -/
public theorem_wanted jointPolynomial_succ (m : ℕ) (hm : 0 < m) :
    let x : MvPolynomial Bool ℚ := MvPolynomial.X false
    let v : MvPolynomial Bool ℚ := MvPolynomial.X true
    let P := jointPolynomial m
    jointPolynomial (m + 1) = (v + x) * (1 - v) * MvPolynomial.pderiv true P +
      (m + 1 : ℕ) • (x * P) + x * (v - 2 * x) * MvPolynomial.pderiv false P

/-- **Joint cherry–pitchfork probability** (Disanto and Wiehe, Proposition 4(ii)). For $m\ge 1$
and $k,j\ge 0$, let $a_{k,j}$ be the coefficient of $x^kv^j$ in the unweighted shape polynomial
$P_m(x,v)$. Under random joining on $m+1$ leaves, for cherry count $C$ and pitchfork count $R$,

$$
\Pr(C=k,\ R=j)=a_{k,j}\,\frac{2^{m-k}}{m!}.
$$

The coefficient counts shapes and the factor is the mass of each shape with $k$ cherries.
Unattainable pairs have coefficient zero (in particular, for $k>m$, where natural subtraction
in the exponent is truncated). Equivalently, with the source's fixed-size term
$Y_m(x,v,z)=z^mP_m(x,v)/m!$, this is the coefficient of $x^kv^j$ in $Y_m(x/2,v,2)$. -/
public theorem_wanted randomJoining_joint_eq_coeff (m k j : ℕ) (hm : 0 < m) :
    ((randomJoining (m + 1)) {h : RankedHistory (m + 1) |
      h.cherries = k ∧ h.pitchforks = j}).toReal =
        (((jointPolynomial m).coeff (markDegrees k j) : ℚ) : ℝ) *
          (2 : ℝ) ^ (m - k) / m.factorial

end WantedExt.Biology.RankedTreePitchforksWanted
