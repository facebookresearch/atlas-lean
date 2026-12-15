/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.SemialgebraicInstance
public import MathlibExt.GameTheory.FairDivision.NashSocialWelfareApproximationRatio

/-!
# A polynomial-time 1.45-approximation to maximum Nash social welfare (wanted)

For additive valuations, maximum Nash social welfare has a polynomial-time algorithm of
approximation factor $1.45$ in the sense of `nashSocialWelfareApproximationRatio`. That predicate
takes real item values, which a Turing machine cannot read, so the statement asks for a
polynomial-time function of rational item values that agrees, on every nonnegative rational
profile, with a map of factor $1.45$ from real profiles to allocations.

The source (arXiv:1707.04731v2, §7) obtains the factor $1.45$ from the bound
$e^{1/e} \approx 1.4447$ plus a small loss from rounding the item values; only the factor $1.45$ is
stated here.

## References

* [S. Barman, S. K. Krishnamurthy, R. Vaish, *Finding Fair and Efficient Allocations*
  (arXiv:1707.04731v2)][barman2018finding]
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- **A polynomial-time $1.45$-approximation to maximum Nash social welfare.** Some function $A$
from lists of lists of rational numbers to lists of natural numbers is computable in polynomial
time and has the following property. For every number $n \ge 1$ of agents $0, \dots, n - 1$ and
every number $m \ge 0$ of goods $0, \dots, m - 1$, there is a map $\mathcal{A}$, sending each
profile $v = (v_i(g))$ of real item values to an allocation $\mathcal{A}(v)$ that gives each good
$g$ to the agent $\mathcal{A}(v)(g)$, such that:
1. $\mathcal{A}$ has approximation factor $1.45$ for maximum Nash social welfare with additive
   valuations (`nashSocialWelfareApproximationRatio`): $1 \le 1.45$, and for every profile $v$
   with $v_i(g) \ge 0$ for all $i$ and $g$ and every allocation $Y$,
   $\mathrm{NSW}_v(Y) \le 1.45 \cdot \mathrm{NSW}_v(\mathcal{A}(v))$, where
   $\mathrm{NSW}_v(X) = \bigl(\prod_{i} \sum_{g : X(g) = i} v_i(g)\bigr)^{1/n}$;
2. $A$ computes $\mathcal{A}$ on nonnegative rational item values: for every profile $v$ of
   rational item values $v_i(g) \ge 0$, $A$ sends the list of the rows
   $(v_i(0), \dots, v_i(m - 1))$ for $i = 0, \dots, n - 1$ to the list
   $(\mathcal{A}(v)(0), \dots, \mathcal{A}(v)(m - 1))$, where $\mathcal{A}$ is applied to $v$
   with its values read as real numbers.

Item values may be $0$, and $m = 0$ is allowed. At every other real profile $\mathcal{A}$ is
constrained only by 1, and on every other input $A$ is constrained only by its running time.

Polynomial time is `MetaMathlibExt.ComplexityTheory.IsPolyTime`: a multi-stack Turing machine
turns the bitstring encoding of each input into that of its image within a number of steps
polynomial in the length of the input's encoding. In the library's canonical encodings a list is
the concatenation of self-delimiting blocks of its entries, a natural number is written in binary,
and a rational number is given by the sign and binary magnitude of its numerator and by its
denominator in binary, in lowest terms.

The source's model (§2.1) takes the item values to be nonnegative integers; the source does not
state the case of other rational item values.

Source: [S. Barman, S. K. Krishnamurthy, R. Vaish, *Finding Fair and Efficient Allocations*
(arXiv:1707.04731v2, Theorem 3)][barman2018finding]. -/
public theorem_wanted exists_isPolyTime_nashSocialWelfare_approximation_one_point_four_five :
    ∃ A : List (List ℚ) → List ℕ, IsPolyTime A ∧
      ∀ (n : ℕ) [NeZero n] (m : ℕ), ∃ alg : (Fin n → Fin m → ℝ) → Fin m → Fin n,
        (nashSocialWelfareApproximationRatio (Fin n) (Fin m)).1.1 alg 1.45 ∧
        ∀ v : Fin n → Fin m → ℚ, (∀ i g, 0 ≤ v i g) →
          A (List.ofFn fun i => List.ofFn (v i)) =
            List.ofFn fun g => (alg (fun i j => (v i j : ℝ)) g : ℕ)

end MathlibExt.GameTheory.FairDivision.Indivisible
